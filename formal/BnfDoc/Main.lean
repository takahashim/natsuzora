import Lean.Data.Json
import Natsuzora.Spec.Bnf

/-! `bnf.md` の文法ブロックの書き出し（`gen_bnf.rb` が使う）。

- `bnfdoc show NAME...`：規則を、EBNF で 1 つずつ書く。
- `bnfdoc json`：文法の全体を JSON で書く（`check_bnf.rb` の照合に使う）。 -/

open Lean Natsuzora

def quote (s : String) : String :=
  let body := s.toList.map fun c =>
    match c with
    | '\\' => "\\\\"
    | '"' => "\\\""
    | '\t' => "\\t"
    | '\r' => "\\r"
    | '\n' => "\\n"
    | c => c.toString
  "\"" ++ String.join body ++ "\""

partial def showEx (e : Ex) (prec : Nat) : String :=
  let paren (b : Bool) (s : String) := if b then "(" ++ s ++ ")" else s
  match e with
  | .lit s => quote s
  | .range lo hi => quote lo.toString ++ ".." ++ quote hi.toString
  | .ref n => n
  | .seq es => paren (prec > 1) (" ".intercalate (es.map (showEx · 2)))
  | .alt es => paren (prec > 0) (" | ".intercalate (es.map (showEx · 1)))
  | .opt e => showEx e 3 ++ "?"
  | .star e => showEx e 3 ++ "*"
  | .plus e => showEx e 3 ++ "+"
  | .minus e r => paren (prec > 1) (showEx e 3 ++ " - " ++ r)
  | .notContaining s => "NOT_CONTAINING(" ++ quote s ++ ")"

def showRule (r : Rule) : String :=
  let note := if r.note.isEmpty then "" else s!"  (* {r.note} *)"
  match r.body with
  | .alt es =>
    let one := s!"{r.name} ::= " ++ " | ".intercalate (es.map (showEx · 1))
    if es.length > 4 || one.length > 100 then
      match es.map (showEx · 1) with
      | [] => s!"{r.name} ::= "
      | [h] => s!"{r.name} ::= {h}{note}"
      | h :: t =>
        let lines := s!"{r.name} ::= {h}" :: t.map (fun x => "  | " ++ x)
        "\n".intercalate (lines.dropLast ++ lines.getLast?.toList.map (· ++ note))
    else one ++ note
  | b => s!"{r.name} ::= {showEx b 0}{note}"

partial def exJson : Ex → Json
  | .lit s => Json.mkObj [("t", "lit"), ("s", s)]
  | .range lo hi => Json.mkObj [("t", "range"), ("lo", lo.toString), ("hi", hi.toString)]
  | .ref n => Json.mkObj [("t", "ref"), ("n", n)]
  | .seq es => Json.mkObj [("t", "seq"), ("es", Json.arr (es.map exJson).toArray)]
  | .alt es => Json.mkObj [("t", "alt"), ("es", Json.arr (es.map exJson).toArray)]
  | .opt e => Json.mkObj [("t", "opt"), ("e", exJson e)]
  | .star e => Json.mkObj [("t", "star"), ("e", exJson e)]
  | .plus e => Json.mkObj [("t", "plus"), ("e", exJson e)]
  | .minus e r => Json.mkObj [("t", "minus"), ("e", exJson e), ("rule", r)]
  | .notContaining s => Json.mkObj [("t", "not"), ("s", s)]

def main (args : List String) : IO UInt32 := do
  match args with
  | "json" :: _ =>
    let rules := Bnf.rules.map fun r =>
      Json.mkObj [("name", r.name), ("body", exJson r.body)]
    IO.println (Json.mkObj [("rules", Json.arr rules.toArray)]).compress
    return 0
  | "show" :: names =>
    for n in names do
      match Bnf.rules.find? (·.name == n) with
      | some r => IO.println (showRule r)
      | none =>
        IO.eprintln s!"規則がない: {n}"
        return 1
    return 0
  | _ =>
    IO.eprintln "usage: bnfdoc (json | show NAME...)"
    return 2
