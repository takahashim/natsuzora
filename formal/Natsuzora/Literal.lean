import Natsuzora.Independent

/-! 任意のテキストを、リテラルとして出力できる（`spec.md` §2.8、§2.9 のデリミタエスケープ）。

Lean の `String` は、有効な UTF-8 の文字列（Unicode のスカラー値の列）である。したがって、
次の定理は、有効な UTF-8 の文字列なら、どれでも、テンプレートの文字列に直す方法（`literalSource`）があり、
そのテンプレートを描画すると、元の文字列がそのまま出力されることを言う。

直し方は、`{[` を、デリミタエスケープ `{[{]}` に置き換えるだけである。ほかの文字は、空白も、改行も、
`]}` も、`{` や `[` の単独も、そのまま書ける。結果は、入力データが規則に合うなら（`RootOk`）、
データの内容にも、パーシャルの一覧にもよらない。 -/

namespace Natsuzora

/-- 文字列を、リテラルとして出力するテンプレートに直す：`{[` を `{[{]}` にする。 -/
def literalSource (s : String) : String := String.ofList (encText s.toList)

theorem literal_loads (s : String) :
    Loads (literalSource s) (if s = "" then [] else [Node.text s]) := by
  by_cases h : s = ""
  · subst h
    refine ⟨[], [], trivial, ?_, ⟨[], [], RightScan.nil false, LeftScan.nil false, rfl⟩, ?_⟩
    · simp [literalSource, unlex, encText]
    · exact Derives.nil
  · refine ⟨[Tok.text s], [Item.text s], ?_, ?_, ?_, ?_⟩
    · show s.toList ≠ []
      intro hn; apply h; exact String.toList_eq_nil_iff.mp hn
    · simp [literalSource, unlex, unlexTok]
    · exact ⟨[RTok.text s], [Item.text s], RightScan.text_plain s [] [] (RightScan.nil false),
        LeftScan.text_plain s [] [] h (LeftScan.nil false), rfl⟩
    · simpa [h] using Derives.text s [] [] Derives.nil

theorem literal_eval (ps : List (String × String)) (kvs : List (String × Value)) (s : String) :
    Eval ps [] { root := kvs } .data (.nodes (if s = "" then [] else [Node.text s])) (.ok s) := by
  by_cases h : s = ""
  · subst h; simp; exact Eval.nodes_nil _ _ _
  · simp only [h, ite_false]
    have := Eval.nodes_cons_ok (ps := ps) [] { root := kvs } .data (Node.text s) [] s ""
      (Eval.text _ _ _ s) (Eval.nodes_nil _ _ _)
    simpa using this

/-- 任意の文字列は、リテラルとして出力できる：`literalSource s` を描画すると、`s` が、そのまま出力される。
入力データは、規則に合うルート（連想配列）なら、何でもよい。 -/
theorem literal_render (s : String) (kvs : List (String × Value))
    (hd : RootOk (.obj kvs)) (ps : List (String × String)) :
    render (literalSource s) (.obj kvs) ps = .ok s := by
  have := (render_iff_I (literalSource s) (.obj kvs) ps (.ok s)).mpr
    (RenderSpec.run _ kvs (.ok s) (literal_loads s) rfl hd (literal_eval ps kvs s))
  exact this

/-- 例：`{[` を含む文字列は、`{[{]}` になる。 -/
example : literalSource "a{[b" = "a{[{]}b" := by decide

end Natsuzora
