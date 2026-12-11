# frozen_string_literal: true

# Contract の変異検査（mutation_contract.rb）の変異の一覧。
#
# 各変異は、Lean の実装（字句、構文、検証、世代の表）の 1 か所を書き換える。`from` は、そのファイルに 1 回だけ現れる文字列。
# 変異したワーカーが、共有テスト（`tests/contract/*.json`）のどれかで結果を変えれば、検出（killed）である。
# `survives:` を持つ変異は、観測できる結果が変わらない（等価）もので、理由を書く。

MC = []

def mut(group, file, from, to, note, survives: nil)
  MC << { rule: group, file: file, from: from, to: to, note: note, survives: survives }
end

LEX = 'Natsuzora/Contract/Lex.lean'
PARSE = 'Natsuzora/Contract/Parse.lean'
VALIDATE = 'Natsuzora/Contract/Validate.lean'
SPEC_VALIDATE = 'Natsuzora/Spec/ContractValidate.lean'
SPEC_PARSE = 'Natsuzora/Spec/ContractParse.lean'

# --- 字句 ---
mut 'lex', LEX, "if c == ' ' || c == '\\t' || c == '\\r' then", "if c == ' ' || c == '\\t' then", 'CR を読み飛ばさない'
mut 'lex', LEX, "(Tok.comment :: ·) <$> lexGo n (cs.dropWhile (· != '\\n'))", "(Tok.comment :: ·) <$> lexGo n cs",
    'コメントが `#` 1 文字だけ'
mut 'lex', LEX, 'if cs.head? == some \'>\' then', 'if false then', '`->` が `-` と `>` になる'
mut 'lex', LEX, "('0' ≤ c && c ≤ '9') || c == '_'", "('0' ≤ c && c ≤ '9')", '識別子にアンダースコアを使えない'
mut 'lex', LEX, "('0' ≤ c && c ≤ '9')", "('1' ≤ c && c ≤ '9')", '識別子に 0 を使えない'
mut 'lex', LEX, "def isUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'", "def isUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Y'",
    '型名の先頭に Z を使えない'
mut 'lex', LEX, "def isLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'", "def isLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'y'",
    '識別子の先頭に z を使えない'
mut 'lex', LEX, "else if c == '?' then (Tok.question :: ·) <$> lexGo n cs", "else if c == '?' then (Tok.excl :: ·) <$> lexGo n cs",
    '`?` が `!` になる'
mut 'lex', LEX, "else if c == '*' then (Tok.star :: ·) <$> lexGo n cs", "else if c == '*' then (Tok.plus :: ·) <$> lexGo n cs",
    '`*` が `+` になる'
mut 'lex', LEX, "else if c == '\\n' then (Tok.newline :: ·) <$> lexGo n cs", "else if c == '\\n' then lexGo n cs",
    '改行を読み飛ばす'

# --- 構文：型 ---
mut 'parse.type', PARSE, '| .question :: r => (.nullable, r)', '| .question :: r => (.required, r)', '`?` が `!` になる'
mut 'parse.type', PARSE, '| .excl :: r => (.required, r)', '| .excl :: r => (.nullable, r)', '`!` が `?` になる'
mut 'parse.type', PARSE, '| "bool" => some .bool', '| "bool" => some .scalar', '`bool` が `scalar` になる'
mut 'parse.type', PARSE, '| "scalar" => some .scalar', '| "scalar" => none', '`scalar` を型として使えない'
mut 'parse.type', PARSE, '| "integer" => some .integer', '| "integer" => some .string', '`integer` が `string` になる'
mut 'parse.type', PARSE, '| .typeName s :: r => some ((.ref s, .ref s), r)', '| .typeName s :: r => some ((.ref s, .ref "Other"), r)',
    '型参照の次期世代が別の型になる'
mut 'parse.type', PARSE, 'some ((.arr (.obj c), .arr (.obj x)), r)', 'some ((.arr (.obj c), .arr (.obj c)), r)',
    '配列のブロックの次期世代が、現行と同じになる'
mut 'parse.type', PARSE, '| .typeName s :: r => some ((.arr (.ref s), .arr (.ref s)), r)', '| .typeName s :: r => some ((.ref s, .ref s), r)',
    '型参照の配列が、配列にならない'

# --- 構文：フィールドと差分マーカー ---
mut 'parse.marker', PARSE, '| .plus :: r => (some .added, r)', '| .plus :: r => (some .removed, r)', '`+` が `-` になる'
mut 'parse.marker', PARSE, '| .star :: r => (some .changed, r)', '| .star :: r => (some .added, r)', '`*` が `+` になる'
mut 'parse.marker', PARSE, "            if m == some .changed then\n              match typePair n r1 with",
    "            if true then\n              match typePair n r1 with", '`*` 以外でも `->` を許す'
mut 'parse.marker', PARSE, '| _ => if m == some .changed then none else some ((c, x), r)', '| _ => some ((c, x), r)',
    '`*` に `->` がなくてよい'
mut 'parse.marker', PARSE, "        if m == some .changed then none\n        else\n          match bracedBody n ts with",
    "        if false then none\n        else\n          match bracedBody n ts with", '`*` をブロックに使える'
mut 'parse.marker', PARSE, "| some ((_, x'), r2) => some ((c, x'), r2)", "| some ((_, x'), r2) => some ((c, c), r2)",
    '`*` の右の型が使われない'
mut 'parse.fold', PARSE, "some (if m == some .added then c else .cons n a c, if m == some .removed then x else .cons n b x)",
    "some (.cons n a c, if m == some .removed then x else .cons n b x)", '`+` のフィールドが現行世代に入る'
mut 'parse.fold', PARSE, "some (if m == some .added then c else .cons n a c, if m == some .removed then x else .cons n b x)",
    "some (if m == some .added then c else .cons n a c, .cons n b x)", '`-` のフィールドが次期世代に入る', survives: nil
mut 'parse.fold', PARSE, 'if es.any (·.2.1 == n) then none', 'if false then none', 'ブロックの中のフィールド名の重複を許す'
mut 'parse.fold', PARSE, '.cons n a c, if m == some .removed', '.cons n b c, if m == some .removed', '現行世代が次期の型になる'

# --- 構文：行と文書 ---
mut 'parse.layout', PARSE, 'match lineEnd ts1 with', 'match some ts1 with', '`{` の直後が改行でなくてよい'
mut 'parse.layout', PARSE, "            | none => some ([], ts)\n        | _ => some ([], ts)",
    "            | none => some ([e], r)\n        | _ => some ([], ts)", '行末のないフィールドを、ブロックの中で許す'
mut 'parse.layout', PARSE, "        | .rbrace :: r => some ((.nil, .nil), r)", "        | .rbrace :: r => none", '空のブロックを許さない'
mut 'parse.doc', PARSE, 'if rest == [] || rest == [.comment] then some es', 'if rest == [] then some es',
    'ファイルの最後のコメントを許さない'
mut 'parse.doc', PARSE, 'if (markerOf ts).1 == some .changed then none', 'if false then none', '`*` の型定義を許す'
mut 'parse.doc', PARSE, 'if (markerOf ts).1 == none && x != c then some x else none', 'none',
    '型定義の次期世代の本体を持たない'
mut 'parse.doc', PARSE, 'if (markerOf ts).1 == some .added then x else c', 'c', '`+` の型の本体が、次期世代でない'
mut 'parse.doc', PARSE, 'if nodupNames (types.map (·.1)) && nodupNames (es.map (·.2.1)) then', 'if nodupNames (es.map (·.2.1)) then',
    '型名の重複を許す'
mut 'parse.doc', PARSE, 'if nodupNames (types.map (·.1)) && nodupNames (es.map (·.2.1)) then', 'if nodupNames (types.map (·.1)) then',
    'ルートのフィールド名の重複を許す'
mut 'parse.doc', PARSE, 'defs.contains n', 'true', '未定義の型の参照を許す'
mut 'parse.doc', PARSE, 'd.types.all (fun (_, t) => t.body.refsDefined defs && (t.nxt.all (·.refsDefined defs)))',
    'd.types.all (fun (_, t) => t.body.refsDefined defs)', '次期世代の本体の未定義の型を見ない'
mut 'parse.doc', PARSE, 'd.fields.all fun (_, f) => f.cur.refsDefined defs && (f.nxt.all (·.refsDefined defs))',
    'd.fields.all fun (_, f) => f.cur.refsDefined defs', '次期世代のフィールドの未定義の型を見ない'
mut 'parse.doc', SPEC_PARSE, '| none => ⟨m, c, if x = c then none else some x⟩', '| none => ⟨m, c, none⟩',
    'ブロックの中のマーカーで、フィールドの次期世代の型を持たない'
mut 'parse.doc', SPEC_PARSE, '| some .changed => ⟨m, c, some x⟩', '| some .changed => ⟨m, c, none⟩', '`*` のフィールドの次期世代の型を持たない'

# --- 検証 ---
mut 'validate', VALIDATE, 'i ≤ intMax', 'i ≤ intMax + 1', '整数の上限を 1 超えるまで許す'
mut 'validate', VALIDATE, '-intMax ≤ i', '-intMax - 1 ≤ i', '整数の下限を 1 超えるまで許す'
mut 'validate', VALIDATE, '!(m == .required && v == "")', 'true', '`!` でも空文字列を許す'
mut 'validate', VALIDATE, '| .bool _ => s == .bool', '| .bool _ => s == .bool || s == .scalar', '`scalar` が真偽値を受け入れる'
mut 'validate', VALIDATE, '| .null => if m == .nullable then .ok else .error p', '| .null => if m != .required then .ok else .error p',
    '修飾子なしでも null を許す'
mut 'validate', VALIDATE, 'validateItems rec t p xs 0', 'validateItems rec t p xs 1', '配列の添字が 1 から'
mut 'validate', VALIDATE, "| some k => .error (p ++ \".\" ++ k)", '| some k => .error p', '必須のキーがない誤りの位置に、キーを含めない'
mut 'validate', VALIDATE, '| none => validateProps rec kvs p r', '| none => .error p', 'キーがなくても、そのフィールドを素通りしない', survives: '`missing` が先に検出するので、到達しない'
mut 'validate', VALIDATE, "    | none => validateProps rec kvs p ps\n  | _ => .error p", "    | none => validateProps rec kvs p ps\n  | _ => .ok",
    'オブジェクトの型が、オブジェクトでない値を受け入れる'
mut 'validate', VALIDATE, "    | .arr xs => validateItems rec t p xs 0\n    | _ => .error p", "    | .arr xs => validateItems rec t p xs 0\n    | _ => .ok",
    '配列の型が、配列でない値を受け入れる'
mut 'validate', VALIDATE, "  match refsGo defs (refsFuel defs root) [] root.refs with\n  | .ok s => some s\n  | _ => none",
    '  some []', '使えない型の参照を、検出しない'
mut 'validate', VALIDATE, 'if seen.contains k then refsGo defs f seen rest', 'if false then refsGo defs f seen rest',
    '展開した型を、もう一度展開する（循環で燃料が尽きる）'
mut 'validate', VALIDATE, 'refsGo defs f (k :: seen) (ps.refs ++ rest)', 'refsGo defs f (k :: seen) rest',
    '型定義の中の型参照を辿らない'

# --- 世代の表 ---
mut 'target', SPEC_VALIDATE, '| some .added, .current => false', '| some .added, .current => true', '`+` の型が現行世代で使える'
mut 'target', SPEC_VALIDATE, '| some .removed, .next => false', '| some .removed, .next => true', '`-` の型が次期世代で使える'
mut 'target', SPEC_VALIDATE, '| none, .next, some x => x', '| none, .next, some x => t.body', 'マーカーのない型の次期世代の本体を使わない'
mut 'target', SPEC_VALIDATE, '| none, .next => some (f.nxt.getD f.cur)', '| none, .next => some f.cur',
    'ブロックの中のマーカーによる、フィールドの次期世代の型を使わない'
mut 'target', SPEC_VALIDATE, '| some .added, .current => none', '| some .added, .current => some f.cur', '`+` のフィールドが現行世代にある'
mut 'target', SPEC_VALIDATE, '| some .removed, .next => none', '| some .removed, .next => some f.cur', '`-` のフィールドが次期世代にある'
mut 'target', SPEC_VALIDATE, '| some .changed, .next => f.nxt', '| some .changed, .next => some f.cur', '`*` の次期世代が、左の型のまま'
