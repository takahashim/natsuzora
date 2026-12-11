import Lake
open Lake DSL

/-! Lean の各プロセスのメモリを 3 GB に、スレッドを 1 本に絞る。
上限を超えたときは、マシンを巻き込まずに、そのプロセスだけが失敗する。
証明の検査そのものは軽い（全体で約 11 秒、プロセス 1 つが約 700 MB）ので、
通常はこの上限に当たらない。同時に走る Lean を 1 つに保つ `check.sh` と合わせて使う。 -/

package natsuzora_formal

lean_lib Natsuzora where
  moreLeanArgs := #["-M", "3072", "-j", "1"]

@[default_target]
lean_exe worker where
  root := `Worker.Main
  moreLeanArgs := #["-M", "3072", "-j", "1"]

lean_exe contract_worker where
  root := `Worker.ContractMain
  moreLeanArgs := #["-M", "3072", "-j", "1"]

lean_exe enum where
  root := `Enum.Main
  moreLeanArgs := #["-M", "3072", "-j", "1"]

lean_exe front where
  root := `Front.Main
  moreLeanArgs := #["-M", "3072", "-j", "1"]

lean_exe bnfdoc where
  root := `BnfDoc.Main
  moreLeanArgs := #["-M", "3072", "-j", "1"]
