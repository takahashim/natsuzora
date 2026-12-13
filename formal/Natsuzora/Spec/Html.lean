import Natsuzora.Spec.Chars

/-! 出力の HTML の文脈（`spec.md` §4.7）。

出力を先頭から 1 文字ずつ読み、いまどこにいるか（テキスト、タグの中、引用符で囲んだ属性値の中、
コメント、生テキストの要素の中）を、状態として持つ。状態の遷移は、HTML の字句解析（WHATWG HTML の
tokenization）を簡単にしたもので、`spec.md` §4.7.1 の表と 1 対 1 に対応する。

変数展開（§4.4）は、展開する位置の状態と、エスケープした文字列から、出力してよいかを決める（`varCtxOk`）。 -/

namespace Natsuzora

/-- 属性値を囲む引用符。 -/
inductive Quote where
  | dq
  | sq
  deriving Repr, DecidableEq

/-- タグの中の位置。属性名は小文字にしたもの。 -/
inductive TagPos where
  /-- 要素名の中。 -/
  | name
  /-- 属性名の前。 -/
  | beforeAttr
  | attrName (n : List Char)
  | afterAttrName (n : List Char)
  /-- `=` のあと、値の前。 -/
  | beforeValue (n : List Char)
  /-- 引用符で囲んだ値の中。`pre` は、値の先頭を URL として読んだもの（`urlPush`）。 -/
  | quoted (n : List Char) (q : Quote) (pre : List Char)
  /-- 引用符で囲まない値の中。 -/
  | unquoted
  /-- 引用符で囲んだ値の、閉じる引用符のあと。 -/
  | afterValue
  /-- タグの中の `/` のあと。 -/
  | selfClosing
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
  /-- コメント `<!-- ... -->` の中。`k` は、終わりの検出の段階（§4.7.1 の表）。 -/
  | comment (k : Nat)
  /-- 生テキストの要素（`script` など）の中。`k` は、終了タグ `</name` のうち、読んだ文字の数。 -/
  | raw (name : List Char) (k : Nat)
  deriving Repr, DecidableEq

/-- HTML の空白：タブ、LF、FF、CR、空白。 -/
def isHtmlWs (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\x0C' || c == '\r' || c == ' '

/-- ASCII の大文字を小文字にする。 -/
def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- 中身を生テキストとして読む要素（終了タグまで、タグを認識しない）。 -/
def rawTags : List (List Char) :=
  ["script", "style", "textarea", "title", "xmp", "iframe", "noembed", "noframes", "noscript"].map
    String.toList

/-- タグを閉じる `>` のあとの状態。生テキストの要素の開始タグなら、その中身。 -/
def closeTag (name : List Char) (isEnd : Bool) : Html :=
  if !isEnd && rawTags.contains name then .raw name 0 else .data

/-- 属性名の前（と、それと同じ扱いの位置）で、1 文字を読む。 -/
def beforeAttrStep (name : List Char) (isEnd : Bool) (c : Char) : Html :=
  if isHtmlWs c then .tag name isEnd .beforeAttr
  else if c == '/' then .tag name isEnd .selfClosing
  else if c == '>' then closeTag name isEnd
  else .tag name isEnd (.attrName [lowerAscii c])

/-- URL として読む値の先頭に、1 文字を足す（URL の前処理）。タブ、LF、CR は捨てる。先頭の制御文字と空白
（U+0000〜U+0020）は捨てる。英字は小文字にする。11 文字（`javascript:` の長さ）を超えた分は持たない。 -/
def urlPush (pre : List Char) (c : Char) : List Char :=
  if c == '\t' || c == '\n' || c == '\r' then pre
  else if pre.isEmpty && c.toNat ≤ 0x20 then pre
  else if pre.length < 11 then pre ++ [lowerAscii c]
  else pre

/-- タグの中で、1 文字を読む。 -/
def tagStep (name : List Char) (isEnd : Bool) : TagPos → Char → Html
  | .name, c =>
    if isHtmlWs c then .tag name isEnd .beforeAttr
    else if c == '/' then .tag name isEnd .selfClosing
    else if c == '>' then closeTag name isEnd
    else .tag (name ++ [lowerAscii c]) isEnd .name
  | .beforeAttr, c => beforeAttrStep name isEnd c
  | .attrName n, c =>
    if isHtmlWs c then .tag name isEnd (.afterAttrName n)
    else if c == '/' then .tag name isEnd .selfClosing
    else if c == '>' then closeTag name isEnd
    else if c == '=' then .tag name isEnd (.beforeValue n)
    else .tag name isEnd (.attrName (n ++ [lowerAscii c]))
  | .afterAttrName n, c =>
    if isHtmlWs c then .tag name isEnd (.afterAttrName n)
    else if c == '/' then .tag name isEnd .selfClosing
    else if c == '>' then closeTag name isEnd
    else if c == '=' then .tag name isEnd (.beforeValue n)
    else .tag name isEnd (.attrName [lowerAscii c])
  | .beforeValue n, c =>
    if isHtmlWs c then .tag name isEnd (.beforeValue n)
    else if c == '"' then .tag name isEnd (.quoted n .dq [])
    else if c == '\'' then .tag name isEnd (.quoted n .sq [])
    else if c == '>' then closeTag name isEnd
    else .tag name isEnd .unquoted
  | .quoted n q pre, c =>
    if c == (match q with | .dq => '"' | .sq => '\'') then .tag name isEnd .afterValue
    else .tag name isEnd (.quoted n q (urlPush pre c))
  | .unquoted, c =>
    if isHtmlWs c then .tag name isEnd .beforeAttr
    else if c == '>' then closeTag name isEnd
    else .tag name isEnd .unquoted
  | .afterValue, c => beforeAttrStep name isEnd c
  | .selfClosing, c => beforeAttrStep name isEnd c

/-- 生テキストの要素の中で、1 文字を読む。`</name` に続けて空白、`/`、`>` が来れば、終了タグ。
大文字と小文字は区別しない。 -/
def rawStep (name : List Char) (k : Nat) (c : Char) : Html :=
  let pat := '<' :: '/' :: name
  let restart : Html := if c == '<' then .raw name 1 else .raw name 0
  if k < pat.length then
    if lowerAscii c == pat.getD k ' ' then .raw name (k + 1) else restart
  else if isHtmlWs c then .tag name true .beforeAttr
  else if c == '/' then .tag name true .selfClosing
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

/-- 1 文字を読んだあとの文脈（§4.7.1）。 -/
def htmlStep : Html → Char → Html
  | .data, c => if c == '<' then .tagOpen else .data
  | .tagOpen, c =>
    if isAlpha c then .tag [lowerAscii c] false .name
    else if c == '/' then .endTagOpen
    else if c == '!' then .markup false
    else if c == '?' then .bogus
    else if c == '<' then .tagOpen
    else .data
  | .endTagOpen, c =>
    if isAlpha c then .tag [lowerAscii c] true .name
    else if c == '>' then .data
    else .bogus
  | .markup false, c => if c == '-' then .markup true else if c == '>' then .data else .bogus
  | .markup true, c => if c == '-' then .comment 0 else if c == '>' then .data else .bogus
  | .bogus, c => if c == '>' then .data else .bogus
  | .comment k, c => commentStep k c
  | .raw name k, c => rawStep name k c
  | .tag name isEnd pos, c => tagStep name isEnd pos c

/-- 文字列を読んだあとの文脈。 -/
def htmlFeed (st : Html) (s : String) : Html :=
  s.toList.foldl htmlStep st

/-- 変数展開を書けない属性：イベントハンドラ（`on` で始まる名前）、`srcdoc`、SVG のアニメーションの値。 -/
def forbiddenAttr (n : List Char) : Bool :=
  (n.take 2 == ['o', 'n']) ||
    ["srcdoc", "to", "from", "values", "by"].any fun a => n == a.toList

/-- 値を URL として読む属性。 -/
def urlAttr (n : List Char) : Bool :=
  ["action", "background", "cite", "classid", "codebase", "data", "dynsrc", "formaction", "href",
    "icon", "longdesc", "lowsrc", "manifest", "poster", "src", "xlink:href"].any fun a => n == a.toList

/-- 危険なスキーム：`javascript:`、`vbscript:`、`data:` で始まる。 -/
def dangerousUrl (pre : List Char) : Bool :=
  ["javascript:", "vbscript:", "data:"].any fun a => a.toList.isPrefixOf pre

/-- 変数展開（§4.4）を、文脈 `st` で、エスケープした文字列 `t` として出力してよいか（§4.7.2）。
テキスト、コメント、生テキストの中なら、よい。引用符で囲んだ属性値の中なら、属性が `forbiddenAttr` でなく、
URL の属性なら、展開によって値の先頭が危険なスキームにならないとき、よい。それ以外（タグの中の、引用符で
囲んだ値の外）は、よくない。 -/
def varCtxOk (st : Html) (t : String) : Bool :=
  match st with
  | .data | .bogus | .comment _ | .raw _ _ => true
  | .tag _ _ (.quoted n _ pre) =>
    !forbiddenAttr n &&
      (!urlAttr n || dangerousUrl pre || !dangerousUrl (t.toList.foldl urlPush pre))
  | _ => false

end Natsuzora
