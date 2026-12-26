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
mut 'unsecure.no-raw-data', 'Natsuzora/Eval.lean', 'if varAllowed P st && varOk st s then pure (escape s) else throw .context',
    'if varAllowed P st && varOk st s then pure s else throw .context', '変数展開をエスケープしない'

# --- 真偽判定と制御構文 ---
mut 'truthy.table', 'Natsuzora/Value.lean', '| .str s => !s.isEmpty', '| .str s => !s.isEmpty && s != "0"', '文字列 "0" を偽にする'
mut 'truthy.table', 'Natsuzora/Value.lean', '| .int i => i != 0', '| .int i => true', '整数 0 を真にする'
mut 'if.branch', 'Natsuzora/Eval.lean', '| some b => renderNodes P inc env st b', '| some b => pure ""', 'else 節を評価しない'
mut 'unless.body', 'Natsuzora/Eval.lean', 'if (← env.resolve p).truthy then pure "" else renderNodes P inc env st body',
    'if (← env.resolve p).truthy then renderNodes P inc env st body else pure ""', 'unless の向きを逆にする'
mut 'each.array-only', 'Natsuzora/Eval.lean', "env name items\n      | _ => throw .type", "env name items\n      | _ => pure \"\"",
    '配列でない値を黙って空にする'
mut 'each.order', 'Natsuzora/Eval.lean', "env name items\n", "env name items.reverse\n", '反復の順を逆にする'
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
mut 'include.lazy', 'Natsuzora/Eval.lean', 'else match renderLevel P partials (partials.length + 1) [] { root := kvs } .data nodes with',
    'else if partials.any (fun p => match tokenize p.2 with | .error _ => true | .ok t => (parse (applyTrim t)).isNone) then .error .parse else match renderLevel P partials (partials.length + 1) [] { root := kvs } .data nodes with',
    '評価しない分岐のパーシャルまで、先に解析する'
mut 'include.invalid-utf8-partial', 'Natsuzora/Run.lean', '| none => "{["', '| none => ""', '無効な UTF-8 のパーシャルを空にする'
mut 'include.eval-order', 'Natsuzora/Eval.lean',
    "  if stack.contains name then throw .include\n  let some src := partials.lookup name | throw .include",
    "  let bound0 ← args.mapM fun (k, p) => do pure (k, ← env.resolve p)\n  if stack.contains name then throw .include\n  let some src := partials.lookup name | throw .include",
    '引数の評価を、パーシャルの読み込みより先にする'
mut 'include.args-order', 'Natsuzora/Eval.lean', 'let bound ← args.mapM fun (k, p) => do pure (k, ← env.resolve p)',
    'let bound ← args.reverse.mapM fun (k, p) => do pure (k, ← env.resolve p)', '引数を右から評価する'
mut 'include.scope', 'Natsuzora/Eval.lean', 'recur (name :: stack) { env with scopes := bound :: env.scopes } body',
    'recur (name :: stack) { env with scopes := [bound] } body', '呼び出し元のスコープを隠す'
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
mut 'error.node-order', 'Natsuzora/Eval.lean', "      let a ← renderNode P inc env st n\n      let b ← renderNodes P inc env (afterNode P st n) ns",
    "      let b ← renderNodes P inc env (afterNode P st n) ns\n      let a ← renderNode P inc env st n", '節点の列の後ろを先に評価する'

# --- 出力の文脈 ---
mut 'context.track', 'Natsuzora/Eval.lean', "let b ← renderNodes P inc env (afterNode P st n) ns",
    "let b ← renderNodes P inc env st ns", '次の節点を、前の節点を読む前の文脈で評価する'
mut 'context.track', 'Natsuzora/Spec/Html.lean', "  | st, .text s => htmlFeed P st s",
    "  | st, .text _ => some st", 'テキストを読まない'
mut 'context.branch', 'Natsuzora/Spec/Html.lean', "      | none => some st\n      joinHtml a b",
    "      | none => some a\n      joinHtml a b", '`else` のない `if` で、then の終わりだけを見る'
mut 'context.branch', 'Natsuzora/Spec/Html.lean', "  | st, .unlessN _ body => do joinHtml (← analyzeNodes P st body) st",
    "  | st, .unlessN _ body => analyzeNodes P st body", '`unless` の終わりを合わせない'
mut 'context.each', 'Natsuzora/Spec/Html.lean', "      if s2 == s1 then some s1 else none",
    "      some s1", '`each` の本体が S1 に戻らなくてもよい',
    survives: '`joinHtml` が成り立つのは、同じ状態か、同じ URL の値の中の位置どうしで、合流の結果は S1 そのものか、データのあと（それ以上動かない）になる。S1 から本体を読んで合流できれば、S2 は S1 に等しい（等価）'
mut 'context.each', 'Natsuzora/Eval.lean', "renderNodes P inc e (eachEntry P st body) body",
    "renderNodes P inc e st body", '`each` の本体を S1 でなく前の状態で評価する'
mut 'context.static', 'Natsuzora/Eval.lean', "if (analyzeNodes P .data nodes).isNone then .error .context else",
    "if false then .error .context else", '評価の前に文脈を解析しない'
mut 'context.states', 'Natsuzora/Spec/Html.lean', "  | .data, c => some (if c == '<' then .tagOpen else .data)",
    "  | .data, _ => some .data", 'テキストの `<` でタグを始めない'
mut 'context.states', 'Natsuzora/Spec/Html.lean', "  | .bogus, c => some (if c == '>' then .data else .bogus)",
    "  | .bogus, _ => some .bogus", '`<!DOCTYPE` などが閉じない'
mut 'context.states', 'Natsuzora/Spec/Html.lean', "  | 4 => if c == '>' then .data else if c == '!' then .comment 5",
    "  | 4 => if c == '>' then .comment 2 else if c == '!' then .comment 5", 'コメントが `-->` で閉じない'
mut 'context.raw-text', 'Natsuzora/Spec/Html.lean', "[\"script\", \"style\", \"textarea\",",
    "[\"style\", \"textarea\",", '`script` の中身をタグとして読む'
mut 'context.raw-text', 'Natsuzora/Spec/Html.lean', '"noembed", "noframes"].map',
    '"noembed", "noframes", "noscript"].map', '`noscript` の中身を生テキストとして読む'
mut 'context.raw-text', 'Natsuzora/Spec/Html.lean', "if lowerAscii c == pat.getD k ' '",
    "if c == pat.getD k ' '", '生テキストの終了タグの大文字と小文字を区別する'
mut 'context.join', 'Natsuzora/Spec/Html.lean', "        some (.tag e i (.quoted n q k .afterData))",
    "        some a", 'URL の値の中の違う位置を、片方の位置に合わせる'
mut 'context.url-prefix', 'Natsuzora/Spec/Html.lean', "      else if c == '&' then none\n      else some (.head (p ++ [lowerAscii c]))",
    "      else some (.head (p ++ [lowerAscii c]))", '値の先頭の `&` を許す'
mut 'context.url-prefix', 'Natsuzora/Spec/Html.lean', "      else if c == ':' || c == '&' then none\n      else some .afterData",
    "      else if c == '&' then none\n      else some .afterData", 'データのあとの `:` を許す'
mut 'context.url-prefix', 'Natsuzora/Spec/Html.lean', "  | .tag e i (.quoted n q .url (.head _)) => .tag e i (.quoted n q .url .afterData)",
    "  | .tag e i (.quoted n q .url (.head p)) => .tag e i (.quoted n q .url (.head p))", '変数展開のあとも、接頭辞を持つ値の先頭のままにする'
mut 'context.url', 'Natsuzora/Spec/Html.lean', "    | some _ => schemeOk (t.takeWhile fun c => !isUrlStop c)\n    | none => false",
    "    | some _ => schemeOk (t.takeWhile fun c => !isUrlStop c)\n    | none => true", 'データのあとの `:` を許す'
mut 'context.url', 'Natsuzora/Spec/Html.lean', "  let v := lowerName (s.toList.filter fun c => !isTabOrNewline c)",
    "  let v := lowerName s.toList", '値のタブと改行を除かない'
mut 'context.var', 'Natsuzora/Eval.lean', "| .var p m => do ctxCheck P st (← stringifyWith m (← env.resolve p))",
    "| .var p m => do pure (escape (← stringifyWith m (← env.resolve p)))", '変数展開を検査しない'
mut 'context.var', 'Natsuzora/Spec/Html.lean', "  | .raw name k => k == 0 && name != \"script\".toList && name != \"style\".toList",
    "  | .raw name k => k == 0 && name != \"style\".toList", '`script` の中身に変数展開を許す'
mut 'context.var', 'Natsuzora/Spec/Html.lean', "  | .raw name k => k == 0 && name != \"script\".toList",
    "  | .raw name k => name != \"script\".toList", '生テキストの終了タグの途中に変数展開を許す'
mut 'context.in-tag', 'Natsuzora/Spec/Html.lean', "  | .tag _ _ (.quoted _ _ _ _) => true\n  | _ => false",
    "  | .tag _ _ (.quoted _ _ _ _) => true\n  | _ => true", 'タグの中の、引用符の外の変数展開を許す'
mut 'context.unsecure', 'Natsuzora/Spec/Html.lean', "  | st, .unsecure _ => if st == .data then some .data else none",
    "  | st, .unsecure _ => some st", '属性の中の `unsecure` を許す'
mut 'context.include', 'Natsuzora/Eval.lean', "  if !partialOk P body then throw .context",
    "  if false then throw .context", 'タグで終わるパーシャルを許す'
mut 'context.include', 'Natsuzora/Spec/Html.lean', "  | st, .includeN _ _ => if st == .data then some .data else none",
    "  | st, .includeN _ _ => some st", '属性の中の `include` を許す'
mut 'context.url', 'Natsuzora/Spec/Html.lean', "[\"http\", \"https\", \"mailto\", \"tel\"]",
    "[\"http\", \"https\", \"mailto\", \"tel\", \"data\"]", '`data` のスキームを許す'
mut 'context.css', 'Natsuzora/Spec/Html.lean', "  isAlpha c || ('0' ≤ c && c ≤ '9') || \" #%.,-_\".toList.contains c",
    "  isAlpha c || ('0' ≤ c && c ≤ '9') || \" #%.,-_:;\".toList.contains c", '`style` の値で、宣言を作る文字を許す'
mut 'context.css', 'Natsuzora/Spec/Html.lean', "  else if n == \"style\".toList || compareName n == \"style\".toList then .css",
    "  else if false then .css", '`style` の値を検査しない'
mut 'context.attr-kind', 'Natsuzora/Spec/Html.lean', "  \"on\".toList.isPrefixOf n || \"on\".toList.isPrefixOf m ||",
    "  false ||", 'イベントハンドラを JS の属性としない'
mut 'context.attr-kind', 'Natsuzora/Spec/Html.lean', "(fun xa => xa.1 == e && (xa.2 == n || xa.2 == m))",
    "(fun xa => xa.2 == n && xa.1 == e)", '要素の属性を、比べる名前で比べない'
mut 'context.policy', 'Natsuzora/Spec/Html.lean', "    inNames P.forbiddenAttrs n || inNames P.forbiddenAttrs m ||",
    "    inNames P.forbiddenAttrs n ||", '追加で禁止する属性を、比べる名前で比べない'
mut 'context.policy', 'Natsuzora/Spec/Html.lean', "  varPos st && !jsBlocked st && !extraForbidden P st",
    "  varPos st && !jsBlocked st", '追加で禁止した属性に、変数展開を許す'
mut 'context.allow-data', 'Natsuzora/Spec/Html.lean', "  varPos st && !jsBlocked st && !extraForbidden P st",
    "  varPos st && !extraForbidden P st", 'JS の属性に、変数展開を許す'
mut 'context.allow-data', 'Natsuzora/Spec/Html.lean', "  \"data-\".toList.isPrefixOf n && inNames P.allowedData n",
    "  inNames P.allowedData n", '`data-` で始まらない名前も、許す'
mut 'context.allow-data', 'Natsuzora/Spec/Html.lean', "  \"data-\".toList.isPrefixOf n && inNames P.allowedData n",
    "  \"data-\".toList.isPrefixOf n", '`data-` の属性を、すべて許す'
mut 'context.allow-data', 'Natsuzora/Spec/Html.lean', "  if jsAttr e n && !dataAllowed P n then .js\n",
    "  if jsAttr e n && !dataAllowed P n then .js\n  else if jsAttr e n then .plain\n",
    '指定で許した `data-` 属性を、URL の属性の名前に当たっても、普通の属性にする'
mut 'context.attr-kind', 'Natsuzora/Spec/Html.lean', "  if \"data-\".toList.isPrefixOf n then n.drop 5",
    "  if false then n.drop 5", '`data-` を除いて比べない'
mut 'context.attr-kind', 'Natsuzora/Spec/Html.lean', "  \"xmlns:\".toList.isPrefixOf n\n",
    "  false\n", '`xmlns:` を URL の属性としない'
mut 'context.attr-kind', 'Natsuzora/Spec/Html.lean', "([\"src\", \"uri\", \"url\"].map String.toList).any (fun a => hasInfix a m) ||",
    "false ||", '属性名の一部から URL と推測しない'

# 実装の変異で破れない規則（理由つき）
NO_MUTANT = {
  'include.args-private' => '引数の束縛は、関数の引数として渡す新しいスコープにだけあり、ほかの include から見える状態が実装に存在しない（変異では破れない）',
  'syntax.block-match' => nil
}.compact.freeze
