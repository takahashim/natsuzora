import Natsuzora.Spec.Types
import Natsuzora.Spec.Chars

/-! 出力の文脈（`spec.md` §4.7）。

テンプレートのテキストを HTML として読み、変数展開を書く位置の状態（文脈）を、評価の前に決める（`analyzeNodes`）。
状態の遷移は、HTML の字句解析（WHATWG HTML の tokenization）を簡単にしたもので、`spec.md` §4.7.2 の表と
1 対 1 に対応する。変数展開は状態を変えないので、文脈はテンプレートのテキストだけで決まる。

評価の時点で値を検査するのは、URL の属性の値の先頭（`urlOk`）と、`style` 属性の値（`cssOk`）だけである（`varOk`）。
属性の分類は固定で（`attrKind`、§4.7.7）、利用者は、変数展開を書けない属性を足すことと、`data-` で始まる属性を JS の属性として
扱わないこと（`allowedData`）だけができる（`Policy`）。 -/

namespace Natsuzora

/-- 属性値を囲む引用符。 -/
inductive Quote where
  | dq
  | sq
  deriving Repr, DecidableEq

/-- 属性の分類（§4.7.7）：JS の属性、URL の属性、`style` の属性、普通の属性。 -/
inductive AttrKind where
  | js
  | url
  | css
  | plain
  deriving Repr, DecidableEq

/-- 値の中の位置（`UrlPos`）を追う分類。 -/
def kindTracks : AttrKind → Bool
  | .url => true
  | _ => false

/-- URL の値の中の位置（§4.7.4）。 -/
inductive UrlPos where
  /-- 値の先頭。`p` はそこまでのテンプレートのテキスト（小文字）。 -/
  | head (p : List Char)
  /-- 値の先頭で、変数展開のあと。 -/
  | afterData
  /-- スキームが決まった。 -/
  | done
  deriving Repr, DecidableEq

/-- タグの中の位置。属性名は小文字にしたもの。 -/
inductive TagPos where
  /-- 要素名の中。 -/
  | name
  /-- 属性の間（WHATWG の属性名の前、自己終了、引用符で囲んだ値のあと）。 -/
  | between
  | attrName (n : List Char)
  | afterAttrName (n : List Char)
  /-- `=` のあと、値の前。 -/
  | beforeValue (n : List Char)
  /-- 引用符で囲んだ値の中。`k` は属性の分類、`u` は URL の値の中の位置（URL の属性のときだけ使う）。 -/
  | quoted (n : List Char) (q : Quote) (k : AttrKind) (u : UrlPos)
  /-- 引用符で囲まない値の中。 -/
  | unquoted
  deriving Repr, DecidableEq

/-- 出力の文脈。 -/
inductive Html where
  /-- テキスト。 -/
  | data
  /-- `<` のあと。 -/
  | tagOpen
  /-- `</` のあと。 -/
  | endTagOpen
  /-- タグの中。`name` は小文字にした要素名、`isEnd` は終了タグか。 -/
  | tag (name : List Char) (isEnd : Bool) (pos : TagPos)
  /-- `<!` のあと（`dash`：`<!-` のあと）。 -/
  | markup (dash : Bool)
  /-- 不正なコメント（`<?`、`<!DOCTYPE` など）。`>` で終わる。 -/
  | bogus
  /-- コメント `<!-- ... -->` の中。`k` は、終わりの検出の段階（§4.7.2 の表）。 -/
  | comment (k : Nat)
  /-- 生テキストの要素（`script` など）の中。`k` は、終了タグ `</name` のうち、読んだ文字の数。 -/
  | raw (name : List Char) (k : Nat)
  /-- `plaintext` の中（終わらない生テキスト）。 -/
  | plaintext
  deriving Repr, DecidableEq

/-- 利用者の指定（§4.7.7）：追加で禁止する属性の名前の一覧と接頭辞の一覧、JS の属性として扱わない `data-` 属性の名前の一覧。
ASCII の大文字を小文字にして比べる。 -/
structure Policy where
  forbiddenAttrs : List (List Char)
  forbiddenPrefixes : List (List Char)
  allowedData : List (List Char)

/-- 追加の禁止も許可もなし。 -/
def defaultPolicy : Policy := ⟨[], [], []⟩

/-- HTML の空白：タブ、LF、FF、CR、空白。 -/
def isHtmlWs (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\x0C' || c == '\r' || c == ' '

/-- ASCII の大文字を小文字にする。 -/
def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- 名前を小文字にする。 -/
def lowerName (n : List Char) : List Char :=
  n.map lowerAscii

/-- `p` が `s` のどこかに現れる。 -/
def hasInfix (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || hasInfix p cs

/-- 比べる名前（§4.7.7 の 1）：`data-` を除くか、最初の `:` より後ろ。 -/
def compareName (n : List Char) : List Char :=
  if "data-".toList.isPrefixOf n then n.drop 5
  else if n.contains ':' then (n.dropWhile (· != ':')).drop 1
  else n

/-- 名前の一覧に、小文字にして `x` と等しいものがある。 -/
def inNames (l : List (List Char)) (x : List Char) : Bool :=
  l.any fun a => lowerName a == x

/-- JS の属性（§4.7.7 の 2）。`e` は要素名、`n` は属性名（どちらも小文字）。 -/
def jsAttr (e n : List Char) : Bool :=
  let m := compareName n
  "on".toList.isPrefixOf n || "on".toList.isPrefixOf m ||
  (["srcdoc", "to", "from", "values", "by"].map String.toList).any (fun a => a == n || a == m) ||
  ([("script", "src"), ("script", "href"), ("base", "href")].map fun (x, a) => (x.toList, a.toList)).any
    (fun xa => xa.1 == e && (xa.2 == n || xa.2 == m))

/-- URL の属性（§4.7.7 の 3）。 -/
def urlAttr (n : List Char) : Bool :=
  let m := compareName n
  (["action", "background", "cite", "classid", "codebase", "data", "dynsrc", "formaction", "href", "icon",
    "longdesc", "lowsrc", "manifest", "poster", "src"].map String.toList).any (fun a => a == n || a == m) ||
  (["src", "uri", "url"].map String.toList).any (fun a => hasInfix a m) ||
  "xmlns:".toList.isPrefixOf n

/-- 利用者が JS の属性として扱わないと指定した `data-` 属性（§4.7.7）：名前が `data-` で始まり、`allowedData` にある。 -/
def dataAllowed (P : Policy) (n : List Char) : Bool :=
  "data-".toList.isPrefixOf n && inNames P.allowedData n

/-- 属性の分類（§4.7.7）。指定で JS の属性として扱わない `data-` 属性は、2 を飛ばして、3 以降の規則で分類する。 -/
def attrKind (P : Policy) (e n : List Char) : AttrKind :=
  if jsAttr e n && !dataAllowed P n then .js
  else if urlAttr n then .url
  else if n == "style".toList || compareName n == "style".toList then .css
  else .plain

/-- 中身を生テキストとして読む要素（終了タグまで、タグを認識しない）。`noscript` は入れない
（スクリプトが無効な読み方では、中身は普通の HTML である。§4.7.7 の設計意図）。 -/
def rawTags : List (List Char) :=
  ["script", "style", "textarea", "title", "xmp", "iframe", "noembed", "noframes"].map
    String.toList

/-- タグを閉じる `>` のあとの状態（§4.7.2 のタグの終わり）。 -/
def closeTag (name : List Char) (isEnd : Bool) : Html :=
  if isEnd then .data
  else if name == "plaintext".toList then .plaintext
  else if rawTags.contains name then .raw name 0
  else .data

/-- 属性の間で、1 文字を読む。 -/
def betweenStep (name : List Char) (isEnd : Bool) (c : Char) : Html :=
  if isHtmlWs c || c == '/' then .tag name isEnd .between
  else if c == '>' then closeTag name isEnd
  else .tag name isEnd (.attrName [lowerAscii c])

/-- URL の区切り：`/`、`\`、`?`、`#`。 -/
def isUrlTerm (c : Char) : Bool :=
  c == '/' || c == '\\' || c == '?' || c == '#'

/-- タブ、LF、CR。 -/
def isTabOrNewline (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r'

/-- URL の値の先頭で、テンプレートのテキストの 1 文字を読む（§4.7.4）。`none` は文脈エラー。 -/
def urlStep (u : UrlPos) (c : Char) : Option UrlPos :=
  if isTabOrNewline c then some u
  else match u with
    | .head p =>
      if p.isEmpty && c.toNat ≤ 0x20 then some (.head p)
      else if isUrlTerm c || c == ':' then some .done
      else if c == '&' then none
      else some (.head (p ++ [lowerAscii c]))
    | .afterData =>
      if isUrlTerm c then some .done
      else if c == ':' || c == '&' then none
      else some .afterData
    | .done => some .done

/-- 閉じる引用符。 -/
def quoteChar : Quote → Char
  | .dq => '"'
  | .sq => '\''

/-- タグの中で、1 文字を読む。`none` は文脈エラー（URL の値の先頭だけで起きる）。 -/
def tagStep (P : Policy) (name : List Char) (isEnd : Bool) : TagPos → Char → Option Html
  | .name, c =>
    if isHtmlWs c || c == '/' then some (.tag name isEnd .between)
    else if c == '>' then some (closeTag name isEnd)
    else some (.tag (name ++ [lowerAscii c]) isEnd .name)
  | .between, c => some (betweenStep name isEnd c)
  | .attrName n, c =>
    if isHtmlWs c then some (.tag name isEnd (.afterAttrName n))
    else if c == '/' then some (.tag name isEnd .between)
    else if c == '>' then some (closeTag name isEnd)
    else if c == '=' then some (.tag name isEnd (.beforeValue n))
    else some (.tag name isEnd (.attrName (n ++ [lowerAscii c])))
  | .afterAttrName n, c =>
    if isHtmlWs c then some (.tag name isEnd (.afterAttrName n))
    else if c == '/' then some (.tag name isEnd .between)
    else if c == '>' then some (closeTag name isEnd)
    else if c == '=' then some (.tag name isEnd (.beforeValue n))
    else some (.tag name isEnd (.attrName [lowerAscii c]))
  | .beforeValue n, c =>
    if isHtmlWs c then some (.tag name isEnd (.beforeValue n))
    else if c == '"' then some (.tag name isEnd (.quoted n .dq (attrKind P name n) (.head [])))
    else if c == '\'' then some (.tag name isEnd (.quoted n .sq (attrKind P name n) (.head [])))
    else if c == '>' then some (closeTag name isEnd)
    else some (.tag name isEnd .unquoted)
  | .quoted n q k u, c =>
    if c == quoteChar q then some (.tag name isEnd .between)
    else if kindTracks k then (urlStep u c).map fun u' => .tag name isEnd (.quoted n q k u')
    else some (.tag name isEnd (.quoted n q k u))
  | .unquoted, c =>
    if isHtmlWs c then some (.tag name isEnd .between)
    else if c == '>' then some (closeTag name isEnd)
    else some (.tag name isEnd .unquoted)

/-- 生テキストの要素の中で、1 文字を読む。`</name` に続けて空白、`/`、`>` が来れば、終了タグ。
大文字と小文字は区別しない。 -/
def rawStep (name : List Char) (k : Nat) (c : Char) : Html :=
  let pat := '<' :: '/' :: name
  let restart : Html := if c == '<' then .raw name 1 else .raw name 0
  if k < pat.length then
    if lowerAscii c == pat.getD k ' ' then .raw name (k + 1) else restart
  else if isHtmlWs c || c == '/' then .tag name true .between
  else if c == '>' then .data
  else restart

/-- コメントの中で、1 文字を読む。`k` は、0：`<!--` の直後、1：`<!---` の直後、2：本文、
3：本文の `-` のあと、4：`--` のあと、5：`--!` のあと。 -/
def commentStep (k : Nat) (c : Char) : Html :=
  match k with
  | 0 => if c == '-' then .comment 1 else if c == '>' then .data else .comment 2
  | 1 => if c == '-' then .comment 4 else if c == '>' then .data else .comment 2
  | 3 => if c == '-' then .comment 4 else .comment 2
  | 4 => if c == '>' then .data else if c == '!' then .comment 5
    else if c == '-' then .comment 4 else .comment 2
  | 5 => if c == '-' then .comment 3 else if c == '>' then .data else .comment 2
  | _ => if c == '-' then .comment 3 else .comment 2

/-- テンプレートのテキストの 1 文字を読んだあとの文脈（§4.7.2）。`none` は文脈エラー。 -/
def htmlStep (P : Policy) : Html → Char → Option Html
  | .data, c => some (if c == '<' then .tagOpen else .data)
  | .tagOpen, c => some <|
    if isAlpha c then .tag [lowerAscii c] false .name
    else if c == '/' then .endTagOpen
    else if c == '!' then .markup false
    else if c == '?' then .bogus
    else if c == '<' then .tagOpen
    else .data
  | .endTagOpen, c => some <|
    if isAlpha c then .tag [lowerAscii c] true .name
    else if c == '>' then .data
    else .bogus
  | .markup false, c => some (if c == '-' then .markup true else if c == '>' then .data else .bogus)
  | .markup true, c => some (if c == '-' then .comment 0 else if c == '>' then .data else .bogus)
  | .bogus, c => some (if c == '>' then .data else .bogus)
  | .comment k, c => some (commentStep k c)
  | .raw name k, c => some (rawStep name k c)
  | .plaintext, _ => some .plaintext
  | .tag name isEnd pos, c => tagStep P name isEnd pos c

/-- テキストを読んだあとの文脈。 -/
def htmlFeed (P : Policy) (st : Html) (s : String) : Option Html :=
  s.toList.foldlM (htmlStep P) st

/-- エスケープしたデータを、状態を変えずに置ける状態か（§4.7.5）。引用符で囲んだ属性値は、分類によらず、値の外へ出ない。 -/
def varPos : Html → Bool
  | .data | .bogus | .plaintext => true
  | .raw name k => k == 0 && name != "script".toList && name != "style".toList
  | .tag _ _ (.quoted _ _ _ _) => true
  | _ => false

/-- 変数展開のあとの状態：URL の値の先頭なら、データのあと。それ以外は変わらない。 -/
def varNext : Html → Html
  | .tag e i (.quoted n q .url (.head _)) => .tag e i (.quoted n q .url .afterData)
  | st => st

/-- 許すスキーム（§4.7.4）。 -/
def schemeOk (sch : List Char) : Bool :=
  (["http", "https", "mailto", "tel"].map String.toList).contains sch

/-- URL の区切りか `:`。 -/
def isUrlStop (c : Char) : Bool :=
  c == ':' || isUrlTerm c

/-- URL の値の先頭に置いた変数展開の、評価の時点の検査（§4.7.4）。`s` は文字列化した値（エスケープする前）。
`pre` は、値の先頭なら接頭辞、データのあとなら `none`。 -/
def urlOk (pre : Option (List Char)) (s : String) : Bool :=
  let v := lowerName (s.toList.filter fun c => !isTabOrNewline c)
  let t := match pre with
    | some [] => v.dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)
    | some p => p ++ v
    | none => v
  match t.find? isUrlStop with
  | some ':' =>
    match pre with
    | some _ => schemeOk (t.takeWhile fun c => !isUrlStop c)
    | none => false
  | _ => true

/-- `style` 属性の値に、データが使える文字（§4.7.5）：ASCII の英字と数字、空白、`#`、`%`、`.`、`,`、`-`、`_`。 -/
def cssChar (c : Char) : Bool :=
  isAlpha c || ('0' ≤ c && c ≤ '9') || " #%.,-_".toList.contains c

/-- `style` 属性の値の中の変数展開の、評価の時点の検査（§4.7.5）。 -/
def cssOk (s : String) : Bool :=
  s.toList.all cssChar

/-- 変数展開の、評価の時点の検査（§4.7.4、§4.7.5）。`s` は文字列化した値（エスケープする前）。 -/
def varOk (st : Html) (s : String) : Bool :=
  match st with
  | .tag _ _ (.quoted _ _ .url (.head p)) => urlOk (some p) s
  | .tag _ _ (.quoted _ _ .url .afterData) => urlOk none s
  | .tag _ _ (.quoted _ _ .css _) => cssOk s
  | _ => true

/-- 利用者が追加で禁止した属性の、引用符で囲んだ値の中か（§4.7.7）。分類は変えない。 -/
def extraForbidden (P : Policy) : Html → Bool
  | .tag _ _ (.quoted n _ _ _) =>
    let m := compareName n
    inNames P.forbiddenAttrs n || inNames P.forbiddenAttrs m ||
      P.forbiddenPrefixes.any (fun a => (lowerName a).isPrefixOf n || (lowerName a).isPrefixOf m)
  | _ => false

/-- JS の属性の値の中（§4.7.5）。指定で許した `data-` 属性は、分類（`attrKind`）の時点で JS の属性でない。 -/
def jsBlocked : Html → Bool
  | .tag _ _ (.quoted _ _ .js _) => true
  | _ => false

/-- 変数展開を書ける（§4.7.5）：書ける位置で、JS の属性（指定で許したものを除く）でも、追加で禁止した属性でもない。 -/
def varAllowed (P : Policy) (st : Html) : Bool :=
  varPos st && !jsBlocked st && !extraForbidden P st

/-- 2 つの状態を合わせる（§4.7.3）。 -/
def joinHtml (a b : Html) : Option Html :=
  if a == b then some a
  else match a, b with
    | .tag e i (.quoted n q k _), .tag e' i' (.quoted n' q' k' _) =>
      if kindTracks k && k == k' && e == e' && i == i' && n == n' && q == q' then
        some (.tag e i (.quoted n q k .afterData))
      else none
    | _, _ => none

mutual
  /-- 節点の列を読んだあとの文脈（§4.7.1）。`none` は文脈エラー。 -/
  def analyzeNodes (P : Policy) : Html → List Node → Option Html
    | st, [] => some st
    | st, n :: ns => do analyzeNodes P (← analyzeNode P st n) ns

  /-- 節点 1 つを読んだあとの文脈（§4.7.1、§4.7.6）。 -/
  def analyzeNode (P : Policy) : Html → Node → Option Html
    | st, .text s => htmlFeed P st s
    | st, .var _ _ => if varAllowed P st then some (varNext st) else none
    | st, .unsecure _ => if st == .data then some .data else none
    | st, .ifN _ t e => do
      let a ← analyzeNodes P st t
      let b ← match e with
        | some b => analyzeNodes P st b
        | none => some st
      joinHtml a b
    | st, .unlessN _ body => do joinHtml (← analyzeNodes P st body) st
    | st, .eachN _ _ body => do
      let s1 ← joinHtml st (← analyzeNodes P st body)
      let s2 ← joinHtml s1 (← analyzeNodes P s1 body)
      if s2 == s1 then some s1 else none
    | st, .includeN _ _ => if st == .data then some .data else none
end

/-- 節点を読んだあとの文脈。評価はこの状態で次の節点に進む（解析に失敗する節点は、評価の前に拒まれる）。 -/
def afterNode (P : Policy) (st : Html) (n : Node) : Html :=
  (analyzeNode P st n).getD st

/-- `each` の本体を評価する文脈（§4.7.1 の S1）。 -/
def eachEntry (P : Policy) (st : Html) (body : List Node) : Html :=
  ((analyzeNodes P st body).bind (joinHtml st)).getD st

/-- パーシャルの本体を、テキストの状態から読み、テキストの状態で終わる（§4.7.6）。 -/
def partialOk (P : Policy) (body : List Node) : Bool :=
  analyzeNodes P .data body == some .data

/-! ### 出力を読む字句解析（データの位置の安全性の主張用）

解析（§4.7.1）は、テンプレートのテキストだけから、変数展開の位置の状態を決める。実際の出力には、エスケープした
データが入る。次の `bStep`、`bFeed` は、出力の文字を 1 つずつ読む字句解析で、`htmlStep` と同じ遷移を持つが、
URL の値の位置（`UrlPos`）を追わず、エラーもない（データの文字は、URL の値の先頭でも読める）。 -/

/-- URL の値の位置を忘れる。 -/
def eraseUrl : Html → Html
  | .tag e i (.quoted n q k u) => if kindTracks k then .tag e i (.quoted n q k .done) else .tag e i (.quoted n q k u)
  | st => st

/-- 出力の 1 文字を読んだあとの状態。URL の値の位置は追わない。 -/
def bStep (P : Policy) (st : Html) (c : Char) : Html :=
  eraseUrl (match st with
    | .tag name isEnd (.quoted _ q _ _) => if c == quoteChar q then .tag name isEnd .between else st
    | _ => (htmlStep P st c).getD st)

/-- 出力の文字列を読んだあとの状態。 -/
def bFeed (P : Policy) (st : Html) (s : String) : Html :=
  s.toList.foldl (bStep P) st

/-! ### ブラウザが URL の値から取り出すスキーム（URL の検査の主張用）

WHATWG URL の基本のパーサの、スキームを取り出す部分だけ：値の先頭の C0 制御文字と空白を除き、タブと改行を除く。
最初の文字が英字で、英数字と `+` `-` `.` が続き、`:` で終われば、そこまでがスキーム（小文字）。そうでなければ、
スキームはない（相対 URL）。 -/

/-- スキームに使える文字。 -/
def isSchemeChar (c : Char) : Bool :=
  isAlpha c || ('0' ≤ c && c ≤ '9') || c == '+' || c == '-' || c == '.'

/-- 先頭の C0 制御文字と空白を除き、タブと改行を除き、小文字にする。 -/
def urlNorm (v : List Char) : List Char :=
  lowerName ((v.dropWhile fun (c : Char) => decide (c.toNat ≤ 0x20)).filter fun c => !isTabOrNewline c)

/-- スキームを走査する。`acc` はここまでのスキーム。 -/
def schemeScan (acc : List Char) : List Char → Option (List Char)
  | [] => none
  | c :: r => if c == ':' then some acc else if isSchemeChar c then schemeScan (acc ++ [c]) r else none

/-- ブラウザが URL の値 `v` から取り出すスキーム（小文字）。スキームがなければ `none`。 -/
def browserScheme (v : List Char) : Option (List Char) :=
  match urlNorm v with
  | c :: r => if isAlpha c then schemeScan [c] r else none
  | [] => none

end Natsuzora
