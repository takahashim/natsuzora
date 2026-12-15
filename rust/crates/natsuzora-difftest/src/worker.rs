//! Client for persistent JSONL workers (`spec/difftest.md`): the Ruby
//! worker (`ruby/exe/natsuzora-difftest-worker`) and, when
//! `NATSUZORA_DIFFTEST_LEAN_CMD` is set, the Lean worker
//! (`spec/formal.md`). Both speak the same protocol.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Mutex, OnceLock};

use serde::Deserialize;

use crate::case::{Outcome, TestCase};

pub struct ExternalWorker {
    label: &'static str,
    // Held so the process is killed when the worker is dropped.
    _child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
}

#[derive(Deserialize)]
struct WorkerResponse {
    id: u64,
    #[serde(default)]
    ok: bool,
    #[serde(default)]
    unsupported: bool,
    output: Option<String>,
    error: Option<String>,
}

pub(crate) fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .expect("crate must live under <repo>/rust/crates/")
}

/// Builds the worker invocation: the `NATSUZORA_DIFFTEST_RUBY_CMD`
/// environment variable (whitespace-separated, run from the repository
/// root) when set, otherwise `bundle exec` inside the `ruby/`
/// directory.
fn worker_command() -> Command {
    let root: PathBuf = repo_root().to_path_buf();
    let mut cmd = match std::env::var("NATSUZORA_DIFFTEST_RUBY_CMD") {
        Ok(cmdline) => {
            let mut parts = cmdline.split_whitespace();
            let program = parts.next().expect("empty NATSUZORA_DIFFTEST_RUBY_CMD");
            let mut cmd = Command::new(program);
            cmd.args(parts).current_dir(&root);
            cmd
        }
        Err(_) => {
            let mut cmd = Command::new("bundle");
            cmd.args(["exec", "ruby", "-Ilib", "exe/natsuzora-difftest-worker"])
                .current_dir(root.join("ruby"));
            cmd
        }
    };
    cmd.stdin(Stdio::piped()).stdout(Stdio::piped());
    cmd
}

impl ExternalWorker {
    /// Spawns a worker from a prepared command (stdin/stdout piped).
    pub fn spawn(label: &'static str, mut cmd: Command) -> Self {
        cmd.stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut child = cmd
            .spawn()
            .unwrap_or_else(|e| panic!("failed to spawn {label} difftest worker: {e}"));
        let stdin = child.stdin.take().expect("worker stdin");
        let stdout = BufReader::new(child.stdout.take().expect("worker stdout"));
        ExternalWorker {
            label,
            _child: child,
            stdin,
            stdout,
            next_id: 0,
        }
    }

    /// Spawns the Ruby worker (see [`worker_command`]).
    pub fn spawn_ruby() -> Self {
        Self::spawn("Ruby", worker_command())
    }

    /// Spawns the Lean worker when `NATSUZORA_DIFFTEST_LEAN_CMD` is set
    /// (whitespace-separated, run from the repository root).
    pub fn spawn_lean() -> Option<Self> {
        let cmdline = std::env::var("NATSUZORA_DIFFTEST_LEAN_CMD").ok()?;
        let mut parts = cmdline.split_whitespace();
        let program = parts.next()?;
        let mut cmd = Command::new(program);
        cmd.args(parts).current_dir(repo_root());
        Some(Self::spawn("Lean", cmd))
    }

    /// Sends one raw request (the `id` is assigned here) and reads one raw
    /// response line. Any I/O failure or protocol violation is a harness
    /// error and panics. Used by the Contract difftest, whose protocol
    /// differs from the render protocol (`spec/contract-difftest.md`).
    pub fn exchange(&mut self, mut request: serde_json::Value) -> serde_json::Value {
        let label = self.label;
        self.next_id += 1;
        request["id"] = serde_json::json!(self.next_id);
        writeln!(self.stdin, "{request}")
            .unwrap_or_else(|e| panic!("failed to write to {label} worker: {e}"));
        let mut line = String::new();
        self.stdout
            .read_line(&mut line)
            .unwrap_or_else(|e| panic!("failed to read from {label} worker: {e}"));
        assert!(!line.is_empty(), "{label} worker exited unexpectedly");
        let response: serde_json::Value = serde_json::from_str(&line)
            .unwrap_or_else(|e| panic!("invalid JSON from {label} worker: {e}: {line}"));
        assert_eq!(
            response["id"],
            serde_json::json!(self.next_id),
            "{label} worker response id mismatch"
        );
        response
    }

    /// Sends one case and reads one response. Any I/O failure or
    /// protocol violation is a harness error and panics.
    pub fn run(&mut self, case: &TestCase) -> Outcome {
        let label = self.label;
        self.next_id += 1;
        let mut request = serde_json::json!({
            "id": self.next_id,
            "template": case.template,
            "data": case.data,
            "partials": case.partials,
        });
        if let Some(hex) = &case.template_hex {
            request["template_hex"] = serde_json::json!(hex);
        }
        if !case.partials_hex.is_empty() {
            request["partials_hex"] = serde_json::json!(case.partials_hex);
        }
        if let Some(forbid) = &case.forbid {
            request["forbid"] = forbid.clone();
        }
        if let Some(allow) = &case.allow {
            request["allow"] = allow.clone();
        }
        writeln!(self.stdin, "{request}")
            .unwrap_or_else(|e| panic!("failed to write to {label} worker: {e}"));

        let mut line = String::new();
        self.stdout
            .read_line(&mut line)
            .unwrap_or_else(|e| panic!("failed to read from {label} worker: {e}"));
        assert!(!line.is_empty(), "{label} worker exited unexpectedly");

        let response: WorkerResponse = serde_json::from_str(&line)
            .unwrap_or_else(|e| panic!("invalid JSON from {label} worker: {e}: {line}"));
        assert_eq!(
            response.id, self.next_id,
            "{label} worker response id mismatch"
        );

        if response.unsupported {
            Outcome::Unsupported
        } else if response.ok {
            Outcome::Output(response.output.expect("ok response without output"))
        } else {
            Outcome::Error(response.error.expect("error response without error type"))
        }
    }
}

/// Runs a case against the shared, lazily spawned Ruby worker.
pub fn run_ruby(case: &TestCase) -> Outcome {
    static WORKER: OnceLock<Mutex<ExternalWorker>> = OnceLock::new();
    WORKER
        .get_or_init(|| Mutex::new(ExternalWorker::spawn_ruby()))
        .lock()
        .expect("Ruby worker mutex poisoned")
        .run(case)
}

/// Runs a case against the shared Lean worker; `None` when
/// `NATSUZORA_DIFFTEST_LEAN_CMD` is not set.
pub fn run_lean(case: &TestCase) -> Option<Outcome> {
    static WORKER: OnceLock<Option<Mutex<ExternalWorker>>> = OnceLock::new();
    let worker = WORKER
        .get_or_init(|| ExternalWorker::spawn_lean().map(Mutex::new))
        .as_ref()?;
    Some(worker.lock().expect("Lean worker mutex poisoned").run(case))
}
