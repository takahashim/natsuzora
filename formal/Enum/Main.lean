import Lean.Data.Json

/-! 全列挙のケースを JSONL で書き出す（`spec/formal.md`）。

- `enum <最大の長さ> <文字の集合>`：文字の集合の文字を並べた、長さ 0 から最大の長さまでの
  すべてのテンプレートを、小さなデータ（`x`、`xs`）で書き出す。字句と trim を突く。
- `enum include <最大の長さ>`：include の断片を並べたテンプレートを、パーシャルの組
  （`/a` と `/b` の中身を、なし、または下の本体のどれか）と小さなデータのすべてに対して書き出す。
  循環、欠けたパーシャル、引数、スコープを突く。
- `enum frag <最大の長さ>`：下の断片を並べた、長さ 0 から最大の長さまでのすべての
  テンプレートを、すべてのデータに対して書き出す。構文と評価を突く。 -/

open Lean

/-- 断片：タグ、trim つきのタグ、テキスト、コメント、エスケープ、構文の誤り。 -/
def fragments : List String :=
  [ "a", " ", "\n", "{[{]}", "{[% c ]}"
  , "{[ x ]}", "{[x?]}", "{[ x!]}", "{[-x-]}", "{[ o.k ]}", "{[ v ]}"
  , "{[!unsecure s]}"
  , "{[#if x]}", "{[#else]}", "{[/if]}"
  , "{[#unless x]}", "{[/unless]}"
  , "{[#each xs as v]}", "{[/each]}"
  , "{[#each xs as x]}", "{[ if ]}", "{[ y ]}", "{[#if]}" ]

/-- 入力データ。型の違い、null、空、未定義、反復変数との衝突を含む。 -/
def datas : List String :=
  [ "{\"x\":\"<a&>\",\"s\":\"<b>\",\"xs\":[\"p\",\"q\"],\"o\":{\"k\":\"K\"}}"
  , "{\"x\":null,\"s\":\"\",\"xs\":[],\"o\":{}}"
  , "{\"x\":0,\"s\":5,\"xs\":[1],\"o\":{\"k\":true}}"
  , "{\"x\":true,\"s\":[1],\"xs\":\"str\",\"o\":\"str\"}"
  , "{\"x\":\"\",\"s\":\"s\",\"xs\":[[1]],\"v\":1}"
  , "{}" ]

def emitCase (out : IO.FS.Stream) (template : String) (data : Json) (partials : List (String × String) := []) : IO Unit :=
  out.putStrLn (Json.mkObj [("template", template), ("data", data),
    ("partials", Json.mkObj (partials.map fun (k, v) => (k, (v : Json))))]).compress

/-- include を含む断片。`/c` は、どの組にも現れない名前。 -/
def includeFragments : List String :=
  [ "x", "{[!include /a ]}", "{[!include /b ]}", "{[!include /c ]}"
  , "{[!include /a v=x ]}", "{[!include /b v=xs ]}", "{[!include /a v=nothing ]}"
  , "{[#each xs as v]}", "{[/each]}", "{[ v ]}", "{[#if x]}", "{[/if]}" ]

/-- パーシャルの本体。`none` に当たる「なし」は、別に数える。 -/
def includeBodies : List String :=
  [ "", "p", "{[ x ]}", "{[ v ]}", "{[!include /a ]}", "{[!include /b ]}"
  , "{[#each xs as v]}{[/each]}", "{[#if]}" ]

def includeDatas : List String :=
  [ "{\"x\":\"X\",\"xs\":[\"p\",\"q\"]}", "{\"x\":true,\"xs\":\"str\"}" ]

def partialSets : List (List (String × String)) := Id.run do
  let opts : List (Option String) := none :: includeBodies.map some
  let mut out := []
  for a in opts do
    for b in opts do
      out := out ++ [(a.map ("/a", ·)).toList ++ (b.map ("/b", ·)).toList]
  return out

def emitIncludes (out : IO.FS.Stream) (data : List Json) : Nat → String → IO Unit
  | n, acc => do
    for d in data do
      for ps in partialSets do emitCase out acc d ps
    match n with
    | 0 => pure ()
    | m + 1 => for f in includeFragments do emitIncludes out data m (acc ++ f)

def emitChars (out : IO.FS.Stream) (alphabet : List Char) : Nat → List Char → IO Unit
  | n, rev => do
    emitCase out (String.ofList rev.reverse) (Json.mkObj [("x", "X"), ("xs", Json.arr #["p"])])
    match n with
    | 0 => pure ()
    | m + 1 => for c in alphabet do emitChars out alphabet m (c :: rev)

def emitFrags (out : IO.FS.Stream) (data : List Json) : Nat → String → IO Unit
  | n, acc => do
    for d in data do emitCase out acc d
    match n with
    | 0 => pure ()
    | m + 1 => for f in fragments do emitFrags out data m (acc ++ f)

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | ["frag", len] =>
    match len.toNat? with
    | some n =>
      let ds ← datas.mapM fun d => IO.ofExcept (Json.parse d)
      emitFrags out ds n ""
      return 0
    | none => IO.eprintln "最大の長さは自然数で指定する"; return 1
  | ["include", len] =>
    match len.toNat? with
    | some n =>
      let ds ← includeDatas.mapM fun d => IO.ofExcept (Json.parse d)
      emitIncludes out ds n ""
      return 0
    | none => IO.eprintln "最大の長さは自然数で指定する"; return 1
  | [len, alphabet] =>
    match len.toNat? with
    | some n => emitChars out alphabet.toList n []; return 0
    | none => IO.eprintln "最大の長さは自然数で指定する"; return 1
  | _ => IO.eprintln "usage: enum <最大の長さ> <文字の集合> | enum frag <最大の長さ> | enum include <最大の長さ>"; return 1
