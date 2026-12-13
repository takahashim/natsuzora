import Natsuzora.Spec.Types
import Natsuzora.Spec.Chars
import Natsuzora.Spec.Utf8
import Natsuzora.Spec.Lex
import Natsuzora.Spec.Trim
import Natsuzora.Spec.Grammar
import Natsuzora.Spec.Prim
import Natsuzora.Spec.Html
import Natsuzora.Spec.Eval
import Natsuzora.Spec.Render
import Natsuzora.Spec.Bnf
import Natsuzora.Spec.ContractBnf
import Natsuzora.Spec.ContractSyntax
import Natsuzora.Spec.ContractRelaxed
import Natsuzora.Spec.ContractTypes
import Natsuzora.Spec.ContractLex
import Natsuzora.Spec.ContractParse
import Natsuzora.Spec.ContractValidate
import Natsuzora.Error
import Natsuzora.Value
import Natsuzora.Lexer
import Natsuzora.Parser
import Natsuzora.Eval
import Natsuzora.Proofs
import Natsuzora.Grammar
import Natsuzora.ParseTag
import Natsuzora.ParseBlocks
import Natsuzora.LexGrammar
import Natsuzora.LexProofs
import Natsuzora.TrimProofs
import Natsuzora.EndToEnd
import Natsuzora.RenderExamples
import Natsuzora.RenderInclude
import Natsuzora.RenderGolden
import Natsuzora.RenderParsed
import Natsuzora.Shared
import Natsuzora.Semantics
import Natsuzora.SemanticsProofs
import Natsuzora.SemanticsProperties
import Natsuzora.TrimSpec
import Natsuzora.PrimSpec
import Natsuzora.Independent
import Natsuzora.Literal
import Natsuzora.Decode
import Natsuzora.Run
import Natsuzora.Utf8
import Natsuzora.RenderBytes
import Natsuzora.SpecLemmas
import Natsuzora.SpecAccepts
import Natsuzora.SpecRender
import Natsuzora.Theorems
import Natsuzora.BnfLang
import Natsuzora.BnfDocProofs
import Natsuzora.BnfForward
import Natsuzora.Contract.Ast
import Natsuzora.Contract.Lex
import Natsuzora.Contract.Parse
import Natsuzora.Contract.Validate
import Natsuzora.Contract.Run
import Natsuzora.Contract.LexProofs
import Natsuzora.Contract.ValidateProofs
import Natsuzora.Contract.ParseProofs
import Natsuzora.Contract.Theorems
import Natsuzora.Contract.RefsProofs
import Natsuzora.ContractBnfProofs
import Natsuzora.ContractCleanProofs

/-! Natsuzora 形式仕様の入口。モジュールを読み込む順に並べてある（import はファイルの先頭に置く決まりのため、この説明は末尾にある）。

層は 3 つある。
- `Natsuzora.Spec.*`：規範となる定義だけ（定理はない。`check_spec.rb` が閉じていることを検査する）。
- 実装（`Lexer`、`Parser`、`Eval` など）：そのまま実行できる全域関数で書く。
- 証明（`*Proofs.lean`、`*Spec.lean`、`_iff` の定理）：実装と `Spec/` の一致を示す。

主張だけの入口は `Natsuzora/Theorems.lean` と `Natsuzora/Contract/Theorems.lean`。
読み方、用語、ファイルの早見表は `README.md`、意味論の説明は `spec/formal.md` と `spec/contract-formal.md`。 -/
