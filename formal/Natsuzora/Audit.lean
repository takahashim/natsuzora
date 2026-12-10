import Natsuzora.RenderBytes
import Natsuzora.LexProofs
import Natsuzora.ParseTag
import Natsuzora.ParseBlocks
import Natsuzora.TrimSpec

/-! 主要な定理が、Lean 標準の公理（`propext`、`Classical.choice`、`Quot.sound`）以外に
依存しないことの検査。`check.sh` が出力を調べ、`sorryAx`（未証明）や `Lean.ofReduceBool`
（`native_decide`、コンパイラの信頼）が現れれば失敗させる。 -/

open Natsuzora

#print axioms render_iff_I
#print axioms renderSpecI_iff
#print axioms eval_iff
#print axioms xssI_safe
#print axioms provenanceI
#print axioms provenanceI_safe
#print axioms renderSpecI_deterministic
#print axioms tokenize_iff
#print axioms parseTag_iff
#print axioms applyTrim_eq_trimSpec
#print axioms resolve_iff
#print axioms args_iff
#print axioms stringifyWith_iff
#print axioms escape_iff
#print axioms decInt_toString
#print axioms splitTrim_iff
#print axioms literal_render
#print axioms decodeUtf8_iff
#print axioms decodeUtf8_none_iff
#print axioms renderBytes_invalid
#print axioms renderBytes_valid
#print axioms renderBytes_literal
#print axioms include_invalid_partial
