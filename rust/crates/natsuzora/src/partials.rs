//! Partials: reading, parsing and keeping the templates that `include` names.

use crate::ast::{IncludeLoader, LoaderError, Template};
use crate::error::{NatsuzoraError, Result};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, PoisonError, RwLock};

struct IncludePathResolver {
    include_root: PathBuf,
}

impl IncludePathResolver {
    fn new(include_root: impl AsRef<Path>) -> Result<Self> {
        let include_root =
            include_root
                .as_ref()
                .canonicalize()
                .map_err(|e| NatsuzoraError::IncludeError {
                    message: format!("Invalid include root: {e}"),
                })?;
        Ok(Self { include_root })
    }

    fn resolve_template_path(&self, name: &str) -> PathBuf {
        let mut segments: Vec<String> = name
            .split('/')
            .filter(|segment| !segment.is_empty())
            .map(|segment| segment.to_string())
            .collect();

        if let Some(last) = segments.last_mut() {
            *last = format!("_{last}");
        }

        let mut path = self.include_root.clone();
        for segment in &segments {
            path.push(segment);
        }
        path.set_extension("ntzr");
        path
    }

    fn ensure_within_root(&self, path: &Path) -> Result<()> {
        let candidate = self.canonicalize_candidate(path)?;
        if self.within_root(&candidate) {
            return Ok(());
        }

        Err(NatsuzoraError::IncludeError {
            message: format!("Path traversal detected: {}", path.display()),
        })
    }

    fn canonicalize_candidate(&self, path: &Path) -> Result<PathBuf> {
        if path.exists() {
            return path
                .canonicalize()
                .map_err(|e| NatsuzoraError::IncludeError {
                    message: format!("Failed to resolve include path: {e}"),
                });
        }

        let (existing_parent, missing_segments) = split_existing_parent(path);
        let mut resolved =
            existing_parent
                .canonicalize()
                .map_err(|e| NatsuzoraError::IncludeError {
                    message: format!("Failed to resolve include path: {e}"),
                })?;
        for segment in missing_segments {
            resolved.push(segment);
        }
        Ok(resolved)
    }

    fn within_root(&self, path: &Path) -> bool {
        path == self.include_root || path.starts_with(&self.include_root)
    }
}

fn split_existing_parent(path: &Path) -> (PathBuf, Vec<String>) {
    let mut cursor = path.to_path_buf();
    let mut missing_segments = Vec::new();

    while !cursor.exists() {
        let Some(name) = cursor.file_name().and_then(|s| s.to_str()) else {
            break;
        };
        missing_segments.push(name.to_string());

        let Some(parent) = cursor.parent() else {
            break;
        };

        if parent == cursor {
            break;
        }
        cursor = parent.to_path_buf();
    }

    missing_segments.reverse();
    (cursor, missing_segments)
}

/// A partial the verified core parsed, and the names its `include` tags give.
pub(crate) struct CoreLoaded {
    pub(crate) tree: crate::core_tree::CoreNodes,
    pub(crate) includes: Vec<String>,
    /// The text it was parsed from, to see whether the file has changed since.
    pub(crate) source: String,
}

/// What `Partials::core_entry` finds.
pub(crate) enum CoreEntry {
    /// Read, parsed and kept.
    Loaded(Arc<CoreLoaded>),
    /// Read, but the core does not parse it. Not kept: it is read again.
    Unparsable,
    /// Not there (or not readable). Not kept.
    Missing,
}

/// A partial a template reaches: its name, and its parsed body (`None` if
/// the core does not parse it).
pub(crate) type Reached = (String, Option<Arc<CoreLoaded>>);

/// What a partial's file holds, for the verified core.
pub(crate) enum PartialText {
    Missing,
    Text(String),
}

/// The partials under an include root, shared by the templates that use
/// them (spec 4.6). A render reads and parses the partials its template can
/// reach (every `include`, in a branch that may not be taken too, and those
/// of the partials it reaches) before it evaluates anything, and keeps them:
/// later renders, of any template sharing this handle, reuse them. A partial
/// that is missing or does not parse is not kept, so each render looks for it
/// again. Edits to a
/// partial on disk after it is kept are not seen; make a new `Partials` to
/// see them.
///
/// Cloning is cheap and shares the cache. `Partials` is `Send + Sync`, so
/// templates using it can render in parallel.
#[derive(Clone)]
pub struct Partials {
    inner: Arc<Inner>,
}

struct Inner {
    path_resolver: IncludePathResolver,
    cache: RwLock<HashMap<String, Arc<Template>>>,
    /// The partials the verified core parsed, kept like `cache` is.
    core_cache: RwLock<HashMap<String, Arc<CoreLoaded>>>,
}

impl Partials {
    /// The partials under `include_root`, which must exist.
    pub fn new(include_root: impl AsRef<Path>) -> Result<Self> {
        Ok(Self {
            inner: Arc::new(Inner {
                path_resolver: IncludePathResolver::new(include_root)?,
                cache: RwLock::new(HashMap::new()),
                core_cache: RwLock::new(HashMap::new()),
            }),
        })
    }

    /// The parsed partial `name` (e.g. `/components/card`).
    pub(crate) fn get(&self, name: &str) -> Result<Arc<Template>> {
        validate_include_name(name)?;

        let cache = &self.inner.cache;
        if let Some(template) = cache
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(name)
        {
            return Ok(Arc::clone(template));
        }

        // Parsed outside the lock; two threads may both parse a partial
        // the first time, and the first to finish is kept.
        let template = Arc::new(self.load_and_parse(name)?);
        let mut cache = cache.write().unwrap_or_else(PoisonError::into_inner);
        Ok(Arc::clone(
            cache.entry(name.to_string()).or_insert(template),
        ))
    }

    /// The text of the partial `name`, as the verified core reads partials
    /// (spec 2.0, 4.6): `Missing` if the name is not valid, the file is not
    /// there or cannot be read, or the path leaves the include root; bytes
    /// that are not valid UTF-8 read as `{[`, which does not parse.
    pub(crate) fn read_text(&self, name: &str) -> PartialText {
        if validate_include_name(name).is_err() {
            return PartialText::Missing;
        }
        let path = self.path(name);
        if self.inner.path_resolver.ensure_within_root(&path).is_err() || !path.is_file() {
            return PartialText::Missing;
        }
        match fs::read(&path) {
            Ok(bytes) => PartialText::Text(
                String::from_utf8(bytes).unwrap_or_else(|_| "{[".to_string()),
            ),
            Err(_) => PartialText::Missing,
        }
    }

    /// The partial `name` for the verified core: kept after it is first read
    /// and parsed; one that is missing or does not parse is not kept, so it
    /// is looked for again next time.
    pub(crate) fn core_entry(&self, name: &str) -> CoreEntry {
        if let Some(loaded) = self
            .inner
            .core_cache
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(name)
        {
            return CoreEntry::Loaded(Arc::clone(loaded));
        }
        let PartialText::Text(text) = self.read_text(name) else {
            return CoreEntry::Missing;
        };
        let Some(tree) = crate::core_tree::parse(&text) else {
            return CoreEntry::Unparsable;
        };
        let loaded = Arc::new(CoreLoaded {
            includes: crate::core_tree::include_names(&tree),
            tree,
            source: text,
        });
        // Two threads may both parse a partial the first time; the first to
        // finish is kept.
        let mut cache = self
            .inner
            .core_cache
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        CoreEntry::Loaded(Arc::clone(
            cache.entry(name.to_string()).or_insert(loaded),
        ))
    }

    /// The partials a template can reach, by the names its `include` tags and
    /// theirs give: each one the core parses, and each one it does not
    /// (`None`; the core reports a parse error if it is evaluated). One that
    /// is not there is left out, and the core reports an include error if it
    /// is evaluated.
    pub(crate) fn reachable(&self, includes: &[String]) -> Vec<Reached> {
        let mut found: Vec<Reached> = Vec::new();
        // Every name looked up, including those that are not there: a missing
        // partial named by several `include` tags is looked for once.
        let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut queue: Vec<String> = includes.to_vec();
        let mut next = 0;
        while next < queue.len() {
            let name = queue[next].clone();
            next += 1;
            if !seen.insert(name.clone()) {
                continue;
            }
            match self.core_entry(&name) {
                CoreEntry::Loaded(loaded) => {
                    queue.extend(loaded.includes.iter().cloned());
                    found.push((name, Some(loaded)));
                }
                CoreEntry::Unparsable => found.push((name, None)),
                CoreEntry::Missing => {}
            }
        }
        found
    }

    /// The include stack as a trace for error messages.
    pub(crate) fn trace(&self, include_stack: &[String]) -> String {
        let mut parts: Vec<String> = include_stack
            .iter()
            .map(|name| format!("{name} ({})", self.path(name).display()))
            .collect();
        parts.push("current include".to_string());
        parts.join(" > ")
    }

    /// The AST of the partial `name`, for locating an error in it (read and
    /// parsed if it is not kept yet).
    pub(crate) fn ast_of(&self, name: &str) -> Option<Arc<Template>> {
        self.get(name).ok()
    }

    /// Whether the partial `name` still reads as it did when the verified core
    /// parsed it (a partial that was not read, or does not parse, counts as
    /// unchanged: there is nothing to compare).
    pub(crate) fn unchanged_since_read(&self, name: &str, loaded: &CoreLoaded) -> bool {
        matches!(self.read_text(name), PartialText::Text(now) if now == loaded.source)
    }

    /// `name (path)`, for the trace of an error in that partial.
    pub(crate) fn describe(&self, name: &str) -> String {
        format!("{name} ({})", self.path(name).display())
    }

    fn path(&self, name: &str) -> PathBuf {
        self.inner.path_resolver.resolve_template_path(name)
    }

    fn load_and_parse(&self, name: &str) -> Result<Template> {
        let path = self.path(name);
        self.inner.path_resolver.ensure_within_root(&path)?;

        if !path.is_file() {
            return Err(NatsuzoraError::IncludeError {
                message: format!("Include file not found: {} ({})", name, path.display()),
            });
        }

        let bytes = fs::read(&path)?;
        // Invalid UTF-8 is a parse error of the partial (spec 2.0), like a syntax error in it.
        let source = crate::error::decode_utf8(&bytes).map_err(|e| NatsuzoraError::WithIncludeTrace {
            trace: format!("{name} ({})", path.display()),
            source: Box::new(e),
        })?;
        // A syntax error inside a partial stays a parse error (spec 6);
        // the include context is carried by the trace wrapper.
        crate::ast::parse(source).map_err(|e| NatsuzoraError::WithIncludeTrace {
            trace: format!("{name} ({})", path.display()),
            source: Box::new(NatsuzoraError::ParseError(e)),
        })
    }
}

impl IncludeLoader for Partials {
    fn load(&mut self, name: &str) -> std::result::Result<Template, LoaderError> {
        self.get(name)
            .map(|template| Template::clone(&template))
            .map_err(|e| Box::new(e) as LoaderError)
    }
}

/// Validate include name at runtime
fn validate_include_name(name: &str) -> Result<()> {
    if !name.starts_with('/') {
        return Err(NatsuzoraError::IncludeError {
            message: format!("Include name must start with '/': {name}"),
        });
    }

    if name.contains("..") || name.contains("//") || name.contains('\\') || name.contains(':') {
        return Err(NatsuzoraError::IncludeError {
            message: format!("Invalid include name (path traversal): {name}"),
        });
    }

    for segment in name.split('/').filter(|s| !s.is_empty()) {
        if !is_valid_segment(segment) {
            return Err(NatsuzoraError::IncludeError {
                message: format!("Invalid include segment '{segment}' in '{name}'"),
            });
        }
    }

    Ok(())
}

fn is_valid_segment(segment: &str) -> bool {
    let mut chars = segment.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_validate_name_valid() {
        assert!(validate_include_name("/components/card").is_ok());
        assert!(validate_include_name("/a/b/c").is_ok());
        assert!(validate_include_name("/shared/layout/header").is_ok());
    }

    #[test]
    fn test_validate_name_invalid() {
        assert!(validate_include_name("no-slash").is_err());
        assert!(validate_include_name("/with/../traversal").is_err());
        assert!(validate_include_name("/with//double").is_err());
        assert!(validate_include_name("/with-dash").is_err());
    }

    #[test]
    fn test_partials_are_send_and_sync() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<Partials>();
    }
}
