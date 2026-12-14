import Natsuzora.RenderBytes
import Natsuzora.LexProofs
import Natsuzora.ParseTag
import Natsuzora.ParseBlocks
import Natsuzora.TrimSpec
import Natsuzora.Theorems
import Natsuzora.Contract.LexProofs
import Natsuzora.Contract.ValidateProofs
import Natsuzora.Contract.RefsProofs
import Natsuzora.Contract.Theorems
import Natsuzora.ContractBnfProofs
import Natsuzora.ContractCleanProofs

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
#print axioms render_correct
#print axioms bnf_language_eq
#print axioms render_bytes_correct
#print axioms tokenize_correct
#print axioms trim_correct
#print axioms parse_correct
#print axioms render_deterministic
#print axioms render_total
#print axioms render_xss_safe
#print axioms render_context_data_independent
#print axioms render_data_positions
#print axioms url_scheme_sound
#print axioms url_scheme_not_script
#print axioms policy_tighter
#print axioms policy_tighter_of_lists
#print axioms render_output_safe
#print axioms policy_floor_raw_text
#print axioms policy_floor_scheme
#print axioms policy_floor_url
#print axioms render_provenance
#print axioms render_provenance_safe
#print axioms literal_output
#print axioms Natsuzora.Contract.lex_iff
#print axioms Natsuzora.Contract.validate_correct
#print axioms Natsuzora.Contract.validateDoc_valid
#print axioms Natsuzora.Contract.parse_iff
#print axioms Natsuzora.Contract.contract_parse_correct
#print axioms Natsuzora.Contract.refsCheck_iff
#print axioms Natsuzora.Contract.validateDoc_correct
#print axioms Natsuzora.Contract.contract_grammar_iff
#print axioms Natsuzora.Contract.docP_in_grammar
#print axioms Natsuzora.Contract.docP_iff_clean
#print axioms Natsuzora.Contract.grammar_converse
