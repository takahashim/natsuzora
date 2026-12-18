import Natsuzora.Shared.Basic
import Natsuzora.Shared.BlockErrors
import Natsuzora.Shared.Comment
import Natsuzora.Shared.Context
import Natsuzora.Shared.DelimiterEscape
import Natsuzora.Shared.EachBlock
import Natsuzora.Shared.EdgeCases
import Natsuzora.Shared.Errors
import Natsuzora.Shared.IfBlock
import Natsuzora.Shared.InvalidUtf8
import Natsuzora.Shared.Include
import Natsuzora.Shared.Stringify
import Natsuzora.Shared.Truthiness
import Natsuzora.Shared.UnlessBlock
import Natsuzora.Shared.Unsecure
import Natsuzora.Shared.WhitespaceControl

/-! 共有テスト（`tests/*.json`）の全件を、`render` の定理として示す。

各ファイルは、`gen_golden.rb --shared` が書き出す（手で直さない）。 -/
