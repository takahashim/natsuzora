import Natsuzora.Contract.LexProofs
import Natsuzora.Contract.ParseProofs
import Natsuzora.Contract.ValidateProofs
import Natsuzora.Contract.Run

/-! Natsuzora Contract の主な定理（`spec/contract-formal.md`）。

本体の主張はここに集める。証明を読みたくない人は、対応する `Spec/Contract*.lean` の定義と
あわせて、ここから読めばよい。 -/

namespace Natsuzora.Contract

/-- スキーマ（文字の列）のパースは、仕様と一致する：字句規則でトークンに分かれ、文法が文書にする。 -/
theorem contract_parse_correct (cs : List Char) (d : Doc) :
    parseChars cs = some d ↔ ∃ ts, Lexes cs ts ∧ DocP ts d := by
  unfold parseChars
  constructor
  · intro h
    cases hl : lex cs with
    | none => rw [hl] at h; cases h
    | some ts =>
      rw [hl] at h
      exact ⟨ts, (lex_iff cs ts).mp hl, (parse_iff ts d).mp h⟩
  · rintro ⟨ts, hl, hd⟩
    rw [(lex_iff cs ts).mpr hl]
    exact (parse_iff ts d).mpr hd

end Natsuzora.Contract
