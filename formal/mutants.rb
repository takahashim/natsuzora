# frozen_string_literal: true

# 変異検査（mutation.rb）の変異の一覧。
#
# 各変異は、規則 ID（`spec.md`、`bnf.md` の `<!-- rule: ID -->`）の規則を、実装の定義 1 か所の書き換えで破る。
# `from` は、そのファイルに 1 回だけ現れる文字列。変異したワーカーが、共有テストと `spec.md` の例のどれかで
# 結果を変えれば、検出（killed）である。`survives:` を持つ変異は、観測できる結果が変わらない（等価）か、
# 結果を変えるには状態が要るもので、理由を書く。

M = []

def mut(rule, file, from, to, note, survives: nil)
  M << { rule: rule, file: file, from: from, to: to, note: note, survives: survives }
end

# --- 字句と空白制御 ---
mut 'lex.text-verbatim', 'Natsuzora/Eval.lean', '| .text s => pure s', '| .text s => pure s.toUpper', 'テキストを変える'
mut 'lex.delimiter-escape', 'Natsuzora/Lexer.lean',
    "'{' :: '[' :: '{' :: ']' :: '}' :: rest => lex n rest ('[' :: '{' :: acc) out",
    "'{' :: '[' :: '{' :: ']' :: '}' :: rest => lex n rest ('{' :: acc) out", '`{[{]}` が `{` だけになる'
mut 'lex.tag-end', 'Natsuzora/Lexer.lean',
    "| ']' :: '}' :: rest, acc => some (acc.reverse, rest)",
    "| ']' :: '}' :: rest, acc => if rest.head? == some '}' then scanTag rest ('}' :: ']' :: acc) else some (acc.reverse, rest)",
    '`]}}` で、最初の `]}` で終わらない'
mut 'lex.unclosed-tag', 'Natsuzora/Lexer.lean',
    "match scanTag rest [] with\n      | none => .error .parse",
    "match scanTag rest [] with\n      | none => .ok (flush acc out).reverse", '閉じていないタグを黙って受け入れる'
mut 'trim.dash-flag', 'Natsuzora/Lexer.lean', "| '-' :: r => (true, r)", "| '-' :: r => (true, body)",
    '左 trim の `-` が内側に残る'
mut 'lex.comment-skipped', 'Natsuzora/Lexer.lean', "let isComment := inner.head? == some '%'", 'let isComment := false',
    'コメントが項目になる'
mut 'trim.left', 'Natsuzora/Lexer.lean', 'if l then modifyLastText trimTrailing st.out else st.out', 'st.out',
    '左 trim をしない'
mut 'trim.left', 'Natsuzora/Lexer.lean', 'if tail.all isHSpace then', 'if tail.any isHSpace then',
    '最後の行に空白があれば削る'
mut 'trim.right', 'Natsuzora/Lexer.lean', "let s' := if st.strip then trimLeading s else s", "let s' := s",
    '右 trim をしない'
mut 'trim.right', 'Natsuzora/Lexer.lean', "| '\\r' :: '\\n' :: r => r", "| '\\r' :: '\\n' :: r => '\\n' :: r",
    '`\\r\\n` の改行を 1 文字しか削らない'
mut 'trim.right-empty', 'Natsuzora/Lexer.lean',
    "{ out := if s'.isEmpty then st.out else .text s' :: st.out, strip := false }",
    "{ out := .text s' :: st.out, strip := false }", '空になったテキストも項目にする'
mut 'trim.left-empty', 'Natsuzora/Lexer.lean', '| .text s :: rest => .text (f s) :: rest',
    '| .text s :: rest => if s.isEmpty then .text s :: modifyLastText f rest else .text (f s) :: rest',
    '空のテキストを飛ばして、さらに手前に左 trim する'
mut 'trim.left', 'Natsuzora/Spec/Chars.lean', "def isHSpace (c : Char) : Bool := c == ' ' || c == '\\t'",
    "def isHSpace (c : Char) : Bool := c == ' '", 'タブを水平空白に数えない'

# --- 入力の文字コード ---
mut 'utf8.invalid', 'Natsuzora/Decode.lean', 'else if 0xC2 ≤ b1 ∧ b1 ≤ 0xDF then', 'else if 0xC0 ≤ b1 ∧ b1 ≤ 0xDF then',
    '過長表現（2 バイト）を受け入れる'
mut 'utf8.invalid', 'Natsuzora/Decode.lean', '(b1 = 0xED ∧ 0x80 ≤ b2 ∧ b2 ≤ 0x9F) ∨', '(b1 = 0xED ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF) ∨',
    'サロゲートを受け入れる'
mut 'utf8.check-first', 'Natsuzora/Run.lean', '| none => .error .parse',
    '| none => if data.validRoot then .error .parse else .error .type', '無効な UTF-8 より先に入力データを検査する'
mut 'utf8.bom', 'Natsuzora/Run.lean', '| some cs => render (String.ofList cs) data',
    '| some cs => render (String.ofList (cs.dropWhile (· == Char.ofNat 0xFEFF))) data', 'BOM を取り除く'
mut 'utf8.literal-any-text', 'Natsuzora/Lexer.lean', '| c :: rest => lex n rest (c :: acc) out',
    "| c :: rest => lex n rest (if c == ']' then acc else c :: acc) out", 'テキストの `]` を落とす'

# --- 構文 ---
mut 'syntax.no-space-after-open', 'Natsuzora/Parser.lean', "def parseTag (inner : List Char) : Option Tag :=\n  match inner with",
    "def parseTag (inner : List Char) : Option Tag :=\n  match wsOpt inner with", '`{[` とタグ種別文字の間の空白を許す'
mut 'syntax.ident', 'Natsuzora/Parser.lean', 'if isAlpha c && !reserved.contains', "if (isAlpha c || c == '_') && !reserved.contains",
    '`_` で始まる識別子を許す'
mut 'syntax.reserved', 'Natsuzora/Parser.lean', 'if isAlpha c && !reserved.contains (String.ofList w) then some (String.ofList w) else none',
    'if isAlpha c then some (String.ofList w) else none', '予約語を識別子にする'
mut 'syntax.path', 'Natsuzora/Parser.lean', '((splitOnChar \'.\' run).mapM ident)',
    '(((splitOnChar \'.\' run).filter (fun s => !s.isEmpty)).mapM ident)', '先頭や連続の `.` を許す'
mut 'syntax.modifier', 'Natsuzora/Parser.lean', "| '!' :: t => (.required, t)", "| '!' :: t => (.nullable, t)",
    '`!` を `?` として扱う'
mut 'syntax.modifier', 'Natsuzora/Parser.lean', 'if (wsOpt r).isEmpty then some (.var p m) else none', 'some (.var p m)',
    'パスのあとの余計な文字を許す'
mut 'syntax.if-else', 'Natsuzora/Parser.lean', '| { kind := .ifK p, cur, thenPart := none } :: fs =>', '| { kind := .ifK p, cur, .. } :: fs =>',
    '`else` を 2 つ許す'
mut 'syntax.block-match', 'Natsuzora/Parser.lean', 'if st.stack.isEmpty then some st.top.reverse else none', 'some st.top.reverse',
    '閉じていないブロックを許す'
mut 'syntax.each-as', 'Natsuzora/Parser.lean', 'if as_ = "as".toList then do', 'if true then do', '`as` を確かめない'

# --- 変数展開と文字列化 ---
mut 'var.unresolved', 'Natsuzora/Eval.lean', "    | some v => walk v rest\n    | none => throw .undefinedVariable",
    "    | some v => walk v rest\n    | none => throw .type", '未定義参照を型エラーにする'
mut 'var.modifier-table', 'Natsuzora/Eval.lean', '| .nullable, .null => pure ""', '| .nullable, .null => throw .type',
    '`?` で null を許さない'
mut 'var.modifier-table', 'Natsuzora/Eval.lean', '| .required, .str "" => throw .type', '| .required, .str "" => pure ""',
    '`!` で空文字列を許す'
mut 'stringify.integer', 'Natsuzora/Value.lean', '| .int i => pure (toString i)', '| .int i => pure (toString i.natAbs)',
    '負の整数の符号を落とす'
mut 'stringify.unprintable', 'Natsuzora/Value.lean', "| .int i => pure (toString i)\n  | _ => throw .type",
    "| .int i => pure (toString i)\n  | .bool b => pure (toString b)\n  | _ => throw .type", '真偽値を文字列化する'
mut 'escape.html', 'Natsuzora/Eval.lean', %q(| '\'' => "&#39;"), %q(| '\'' => "'"), '`\'` をエスケープしない'
mut 'escape.html', 'Natsuzora/Eval.lean', %q(| '&' => "&amp;"), %q(| '&' => "&"), '`&` をエスケープしない'
mut 'unsecure.raw', 'Natsuzora/Eval.lean', '| .unsecure p => do (← env.resolve p).stringify',
    '| .unsecure p => do escape <$> (← env.resolve p).stringify', '`unsecure` もエスケープする'
mut 'unsecure.no-raw-data', 'Natsuzora/Eval.lean', '| .var p m => do ctxCheck st (escape (← stringifyWith m (← env.resolve p)))',
    '| .var p m => do ctxCheck st (← stringifyWith m (← env.resolve p))', '変数展開をエスケープしない'

# --- 真偽判定と制御構文 ---
mut 'truthy.table', 'Natsuzora/Value.lean', '| .str s => !s.isEmpty', '| .str s => !s.isEmpty && s != "0"', '文字列 "0" を偽にする'
mut 'truthy.table', 'Natsuzora/Value.lean', '| .int i => i != 0', '| .int i => true', '整数 0 を真にする'
mut 'if.branch', 'Natsuzora/Eval.lean', '| some b => renderNodes inc env st b', '| some b => pure ""', 'else 節を評価しない'
mut 'unless.body', 'Natsuzora/Eval.lean', 'if (← env.resolve p).truthy then pure "" else renderNodes inc env st body',
    'if (← env.resolve p).truthy then renderNodes inc env st body else pure ""', 'unless の向きを逆にする'
mut 'each.array-only', 'Natsuzora/Eval.lean', "env name st items\n      | _ => throw .type", "env name st items\n      | _ => pure \"\"",
    '配列でない値を黙って空にする'
mut 'each.order', 'Natsuzora/Eval.lean', "env name st items\n", "env name st items.reverse\n", '反復の順を逆にする'
mut 'each.shadowing', 'Natsuzora/Eval.lean', 'if env.binds name then throw .shadowing', 'if false then throw .shadowing',
    'シャドーイングを検査しない'
mut 'each.shadowing', 'Natsuzora/Eval.lean', '(assoc name env.root).isSome || env.scopes.any', 'false || env.scopes.any',
    'ルートのキーとの衝突を検査しない'
mut 'scope.lookup-order', 'Natsuzora/Eval.lean', 'match env.scopes.findSome? (assoc name) with',
    'match env.scopes.reverse.findSome? (assoc name) with', '外側のスコープを先に探す'
mut 'scope.walk', 'Natsuzora/Eval.lean', '| _, _ :: _ => throw .type', '| _, _ :: _ => throw .undefinedVariable',
    'オブジェクトでない値の中を未定義参照にする'
mut 'data.root-valid', 'Natsuzora/Value.lean', '| .float => false', '| .float => true', '浮動小数点数を許す'
mut 'data.root-valid', 'Natsuzora/Eval.lean', 'if !data.validRoot then .error .type', 'if false then .error .type',
    '入力データを検査しない'
mut 'data.types', 'Natsuzora/Value.lean', '-intMax ≤ i && i ≤ intMax', '-intMax ≤ i', '上限を超える整数を許す'
mut 'data.whole-float', 'Worker/Main.lean', 'if n.mantissa % scale == 0 then .int (n.mantissa / scale) else .float', '.float',
    '`3.0` を整数として扱わない'

# --- include ---
mut 'include.dup-args', 'Natsuzora/Parser.lean', 'if !(args.map Prod.fst).Nodup then none else', '',
    '引数名の重複を許す'
mut 'include.name', 'Natsuzora/Parser.lean', '| [] :: segs =>', '| _ :: segs =>', '`/` で始まらない名前を許す'
mut 'include.name-segment', 'Natsuzora/Parser.lean', '!segs.all (fun s => (nameSeg s).isSome)', '!segs.all (fun s => (ident s).isSome)',
    '名前の区間に予約語を使えない'
mut 'include.arg-name', 'Natsuzora/Parser.lean', 'let key ← ident k', 'let key ← nameSeg k', '引数名に予約語を使える'
mut 'include.cycle', 'Natsuzora/Eval.lean', 'if stack.contains name then throw .include', 'if false then throw .include',
    '循環を検出しない', survives: '循環は、燃料（パーシャルの数 + 1）が尽きたときも IncludeError になり、結果が変わらない（等価）'
mut 'include.missing', 'Natsuzora/Eval.lean', 'let some src := partials.lookup name | throw .include',
    'let some src := partials.lookup name | pure ""', 'パーシャルがなくても空にする'
mut 'include.syntax-at-eval', 'Natsuzora/Eval.lean', 'let some body := parse items | throw .parse', 'let some body := parse items | pure ""',
    'パーシャルの構文エラーを黙って空にする'
mut 'include.lazy', 'Natsuzora/Eval.lean', 'else match renderLevel partials (partials.length + 1) [] { root := kvs } .data nodes with',
    'else if partials.any (fun p => match tokenize p.2 with | .error _ => true | .ok t => (parse (applyTrim t)).isNone) then .error .parse else match renderLevel partials (partials.length + 1) [] { root := kvs } .data nodes with',
    '評価しない分岐のパーシャルまで、先に解析する'
mut 'include.invalid-utf8-partial', 'Natsuzora/Run.lean', '| none => "{["', '| none => ""', '無効な UTF-8 のパーシャルを空にする'
mut 'include.eval-order', 'Natsuzora/Eval.lean',
    "  if stack.contains name then throw .include\n  let some src := partials.lookup name | throw .include",
    "  let bound0 ← args.mapM fun (k, p) => do pure (k, ← env.resolve p)\n  if stack.contains name then throw .include\n  let some src := partials.lookup name | throw .include",
    '引数の評価を、パーシャルの読み込みより先にする'
mut 'include.args-order', 'Natsuzora/Eval.lean', 'let bound ← args.mapM fun (k, p) => do pure (k, ← env.resolve p)',
    'let bound ← args.reverse.mapM fun (k, p) => do pure (k, ← env.resolve p)', '引数を右から評価する'
mut 'include.scope', 'Natsuzora/Eval.lean', 'recur (name :: stack) { env with scopes := bound :: env.scopes } st body',
    'recur (name :: stack) { env with scopes := [bound] } st body', '呼び出し元のスコープを隠す'
mut 'include.arg-shadow', 'Natsuzora/Eval.lean', 'let bound ← args.mapM fun (k, p) => do pure (k, ← env.resolve p)',
    'let bound ← args.mapM fun (k, p) => do pure (k, ← (if env.binds k then throw .shadowing else env.resolve p))',
    '引数名の重なりをシャドーイングにする'
mut 'include.each-shadow', 'Natsuzora/Eval.lean', 'env.scopes.any fun sc => (assoc name sc).isSome',
    '(env.scopes.take 1).any fun sc => (assoc name sc).isSome', '内側 1 つのスコープだけと重なりを検査する'

# --- エラーの順序 ---
mut 'error.order', 'Natsuzora/Eval.lean',
    "  match tokenize source with\n  | .error e => .error e\n  | .ok toks =>\n    match parse (applyTrim toks) with\n    | none => .error .parse\n    | some nodes =>",
    "  if !data.validRoot then .error .type else\n  match tokenize source with\n  | .error e => .error e\n  | .ok toks =>\n    match parse (applyTrim toks) with\n    | none => .error .parse\n    | some nodes =>",
    '入力データの検査を、構文解析より先にする'
mut 'error.node-order', 'Natsuzora/Eval.lean', "      let a ← renderNode inc env st n\n      let b ← renderNodes inc env (htmlFeed st a) ns",
    "      let b ← renderNodes inc env st ns\n      let a ← renderNode inc env st n", '節点の列の後ろを先に評価する'

# --- 出力の文脈 ---
mut 'context.track', 'Natsuzora/Eval.lean', 'let b ← renderNodes inc env (htmlFeed st a) ns', 'let b ← renderNodes inc env st ns',
    '節点の出力を読まずに、次の節点を同じ文脈で評価する'
mut 'context.track', 'Natsuzora/Eval.lean', 'let b ← eachLoop f env name (htmlFeed st a) its', 'let b ← eachLoop f env name st its',
    '反復の出力を読まずに、次の反復を同じ文脈で評価する'
mut 'context.track', 'Natsuzora/Eval.lean', 'recur (name :: stack) { env with scopes := bound :: env.scopes } st body',
    'recur (name :: stack) { env with scopes := bound :: env.scopes } .data body', 'パーシャルをテキストの文脈から評価する'
mut 'context.states', 'Natsuzora/Spec/Html.lean', "  | .data, c => if c == '<' then .tagOpen else .data", "  | .data, _ => .data",
    'テキストの `<` でタグを始めない'
mut 'context.states', 'Natsuzora/Spec/Html.lean', "  | .bogus, c => if c == '>' then .data else .bogus", "  | .bogus, _ => .bogus",
    '`<!DOCTYPE` などが閉じない'
mut 'context.states', 'Natsuzora/Spec/Html.lean', "  | 4 => if c == '>' then .data else if c == '!' then .comment 5",
    "  | 4 => if c == '>' then .comment 2 else if c == '!' then .comment 5", 'コメントが `-->` で閉じない'
mut 'context.raw-text', 'Natsuzora/Spec/Html.lean', '["script", "style", "textarea",', '["style", "textarea",',
    '`script` の中身をタグとして読む'
mut 'context.raw-text', 'Natsuzora/Spec/Html.lean', "if lowerAscii c == pat.getD k ' '", "if c == pat.getD k ' '",
    '生テキストの終了タグの大文字と小文字を区別する'
mut 'context.url-prefix', 'Natsuzora/Spec/Html.lean', 'else if pre.length < 11 then pre ++ [lowerAscii c]', 'else if pre.length < 11 then pre ++ [c]',
    '値の接頭辞を小文字にしない'
mut 'context.url-prefix', 'Natsuzora/Spec/Html.lean', "  if c == '\\t' || c == '\\n' || c == '\\r' then pre", "  if c == '\\n' || c == '\\r' then pre",
    '値の中のタブを捨てない'
mut 'context.var', 'Natsuzora/Eval.lean', '| .var p m => do ctxCheck st (escape', '| .var p m => do pure (escape',
    '変数展開を検査しない'
mut 'context.var', 'Natsuzora/Spec/Html.lean', '  | .data | .bogus | .comment _ | .raw _ _ => true', '  | .data | .bogus | .raw _ _ => true',
    'コメントの中の変数展開を拒む'
mut 'context.forbidden-attr', 'Natsuzora/Spec/Html.lean', "(n.take 2 == ['o', 'n']) ||", "false ||",
    'イベントハンドラの属性を許す'
mut 'context.forbidden-attr', 'Natsuzora/Spec/Html.lean', '["srcdoc", "to", "from", "values", "by"]', '["to", "from", "values", "by"]',
    '`srcdoc` を許す'
mut 'context.url', 'Natsuzora/Spec/Html.lean', '["javascript:", "vbscript:", "data:"]', '["vbscript:", "data:"]',
    '`javascript:` を危険なスキームとしない'
mut 'context.url', 'Natsuzora/Spec/Html.lean', '(!urlAttr n || dangerousUrl pre || !dangerousUrl', '(!urlAttr n || !dangerousUrl',
    'テンプレートに書いたスキームも、展開のあとで拒む'
mut 'context.url', 'Natsuzora/Spec/Html.lean', '"formaction", "href",', '"formaction",', '`href` を URL の属性としない'
mut 'context.in-tag', 'Natsuzora/Spec/Html.lean', "      (!urlAttr n || dangerousUrl pre || !dangerousUrl (t.toList.foldl urlPush pre))\n  | _ => false",
    "      (!urlAttr n || dangerousUrl pre || !dangerousUrl (t.toList.foldl urlPush pre))\n  | _ => true", 'タグの中の、引用符の外の変数展開を許す'
mut 'context.unsecure', 'Natsuzora/Eval.lean', '| .unsecure p => do (← env.resolve p).stringify', '| .unsecure p => do ctxCheck st (← (← env.resolve p).stringify)',
    '`unsecure` の出力も検査する'

# 実装の変異で破れない規則（理由つき）
NO_MUTANT = {
  'include.args-private' => '引数の束縛は、関数の引数として渡す新しいスコープにだけあり、ほかの include から見える状態が実装に存在しない（変異では破れない）',
  'syntax.block-match' => nil
}.compact.freeze
