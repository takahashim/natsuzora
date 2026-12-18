import Natsuzora.EndToEnd

/-! `spec.md` の例を、`render` を計算させずに、証明した定理を組み合わせて示す。

`render` を `rfl` で評価すると、字句解析、構文解析、評価のすべてを Lean に計算させるので重い。
ここでは、次の 3 つを与えるだけにする。

1. トークン列（`WFToksF` と `unlex`）：`tokenize_iff` で `tokenize` が成功する。
2. 項目の列の導出（`Derives`）：`parse_iff` で `parse` が成功する。
3. 節点の評価：`var_escapes` などの規則を順に当てる。 -/

namespace Natsuzora

theorem noClose_of_no_rbracket (b : List Char) (h : ∀ c ∈ b, c ≠ ']') : NoClose b := by
  intro p q hpq
  have : ']' ∈ b := by rw [hpq]; simp
  exact h _ this rfl

/-- トークン列と導出が与えられれば、`render` の結果は、節点の評価の結果になる。 -/
theorem render_ok_of {P : Policy} (src : String) (kvs : List (String × Value)) (ps : List (String × String))
    (toks : List Tok) (nodes : List Node) (out : String)
    (hw : WFToksF toks) (hu : unlex toks = src.toList) (hd : Derives (applyTrim toks) nodes)
    (hk : (analyzeNodes P .data nodes).isNone = false)
    (hv : (Value.obj kvs).validRoot = true)
    (he : renderLevel P ps (ps.length + 1) [] { root := kvs } .data nodes = .ok out) :
    render src (.obj kvs) ps P = .ok out := by
  have ht := (tokenize_iff src toks).mpr ⟨hw, hu⟩
  have hp := parse_of_derives hd
  simp only [render, ht, hp, hk, hv, Bool.not_true, ite_false, Bool.false_eq_true, he]

theorem render_error_of {P : Policy} (src : String) (kvs : List (String × Value)) (ps : List (String × String))
    (toks : List Tok) (nodes : List Node) (err : Error)
    (hw : WFToksF toks) (hu : unlex toks = src.toList) (hd : Derives (applyTrim toks) nodes)
    (hk : (analyzeNodes P .data nodes).isNone = false)
    (hv : (Value.obj kvs).validRoot = true)
    (he : renderLevel P ps (ps.length + 1) [] { root := kvs } .data nodes = .error err) :
    render src (.obj kvs) ps P = .error err := by
  have ht := (tokenize_iff src toks).mpr ⟨hw, hu⟩
  have hp := parse_of_derives hd
  simp only [render, ht, hp, hk, hv, Bool.not_true, ite_false, Bool.false_eq_true, he]

/-- `renderLevel` の 1 段分：節点の列の評価に、`include` の関数を与える。 -/
theorem renderLevel_succ (P : Policy) (ps : List (String × String)) (n : Nat) (env : Env) (st : Html)
    (nodes : List Node) :
    renderLevel P ps (n + 1) [] env st nodes =
      renderNodes P (includeStep P ps (fun sk e ns => renderLevel P ps n sk e .data ns) []) env st nodes := rfl

theorem renderNodes_single (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (n : Node) :
    renderNodes P inc env st [n] = renderNode P inc env st n := by
  simp [renderNodes, bind, Except.bind, pure, Except.pure]
  cases renderNode P inc env st n <;> simp

/-! ### 例 1：`{[ x ]}`（§4.4、HTML エスケープ） -/

example : render "{[ x ]}" (.obj [("x", .str "a<b")]) [] = .ok "a&lt;b" := by
  have hid : IsIdent ['x'] := ⟨⟨'x', [], rfl, by decide, by simp⟩, by decide⟩
  have htag : TagGram [' ', 'x', ' '] (.var ["x"] .none) :=
    TagGram.var [' '] ['x'] [] [' '] ["x"] .none (by simp [IsWsOpt, isWs])
      (PathGram.one ['x'] hid) ModGram.none (by simp [IsWsOpt, isWs])
  apply render_ok_of "{[ x ]}" _ _ [Tok.tag false false [' ', 'x', ' ']]
    [Node.var ["x"] .none]
  · simp only [WFToksF, TokOkF, tagBody]
    refine ⟨noClose_of_no_rbracket _ (by simp), rfl, by simp⟩
  · rfl
  · exact Derives.var _ ["x"] .none [] [] htag Derives.nil
  · rfl
  · rfl
  · rw [renderLevel_succ, renderNodes_single]
    rw [var_escapes (v := .str "a<b") (str := "a<b") rfl rfl]
    rfl

/-! ### 例 2：`{[#if x]}T{[#else]}F{[/if]}`（§3.3、文字列 `"0"` は真） -/

example : render "{[#if x]}T{[#else]}F{[/if]}" (.obj [("x", .str "0")]) [] = .ok "T" := by
  have hid : IsIdent ['x'] := ⟨⟨'x', [], rfl, by decide, by simp⟩, by decide⟩
  have hws : IsWsPlus [' '] := ⟨by simp, by simp [IsWsOpt, isWs]⟩
  have hws0 : IsWsOpt ([] : List Char) := by simp [IsWsOpt]
  have hopen : TagGram ['#', 'i', 'f', ' ', 'x'] (.ifOpen ["x"]) :=
    TagGram.ifOpen [] [' '] ['x'] [] ["x"] hws0 hws (PathGram.one ['x'] hid) hws0
  have helse : TagGram ['#', 'e', 'l', 's', 'e'] .elseTag := TagGram.elseTag [] [] hws0 hws0
  have hclose : TagGram ['/', 'i', 'f'] .ifClose := TagGram.ifClose [] [] hws0 hws0
  apply render_ok_of "{[#if x]}T{[#else]}F{[/if]}" _ _
    [Tok.tag false false ['#', 'i', 'f', ' ', 'x'], Tok.text "T",
     Tok.tag false false ['#', 'e', 'l', 's', 'e'], Tok.text "F",
     Tok.tag false false ['/', 'i', 'f']]
    [Node.ifN ["x"] [Node.text "T"] (some [Node.text "F"])]
  · simp only [WFToksF, TokOkF, tagBody]
    refine ⟨⟨noClose_of_no_rbracket _ (by simp), rfl, by simp⟩, by simp [Tok.isText], ?_⟩
    refine ⟨by simp, by simp [Tok.isText], ?_⟩
    refine ⟨⟨noClose_of_no_rbracket _ (by simp), rfl, by simp⟩, by simp [Tok.isText], ?_⟩
    refine ⟨by simp, by simp [Tok.isText], ?_⟩
    exact ⟨noClose_of_no_rbracket _ (by simp), rfl, by simp⟩
  · rfl
  · have := Derives.ifElse _ _ _ ["x"] [Item.text "T"] [Item.text "F"] [] [Node.text "T"]
      [Node.text "F"] [] hopen (Derives.text "T" [] [] Derives.nil) helse
      (Derives.text "F" [] [] Derives.nil) hclose Derives.nil
    exact this
  · rfl
  · rfl
  · rw [renderLevel_succ, renderNodes_single]
    rw [if_true_branch (p := ["x"]) (v := .str "0") rfl truthy_str_zero]
    simpa using renderNodes_texts defaultPolicy
      (includeStep defaultPolicy [] (fun sk e ns => renderLevel defaultPolicy [] 0 sk e .data ns) [])
      { root := [("x", .str "0")] } .data ["T"]

/-! ### 例 3：`{[#each xs as x]}{[/each]}`（§5.2、反復変数はルートのキーと重ならない） -/

example : render "{[#each xs as x]}{[/each]}" (.obj [("x", .str "X"), ("xs", .arr [.int 1])]) [] =
    .error .shadowing := by
  have hx : IsIdent ['x'] := ⟨⟨'x', [], rfl, by decide, by simp⟩, by decide⟩
  have hxs : IsIdent ['x', 's'] := ⟨⟨'x', ['s'], rfl, by decide, by simp [isIdChar, isAlpha]⟩, by decide⟩
  have hws : IsWsPlus [' '] := ⟨by simp, by simp [IsWsOpt, isWs]⟩
  have hws0 : IsWsOpt ([] : List Char) := by simp [IsWsOpt]
  have hopen : TagGram ('#' :: [] ++ "each".toList ++ [' '] ++ ['x', 's'] ++ [' '] ++ "as".toList ++
      [' '] ++ ['x'] ++ []) (.eachOpen ["xs"] "x") :=
    TagGram.eachOpen [] [' '] ['x', 's'] [' '] [' '] ['x'] [] ["xs"] hws0 hws
      (PathGram.one ['x', 's'] hxs) hws hws hx hws0
  have hclose : TagGram ('/' :: [] ++ "each".toList ++ []) .eachClose :=
    TagGram.eachClose [] [] hws0 hws0
  apply render_error_of "{[#each xs as x]}{[/each]}" _ _
    [Tok.tag false false ('#' :: [] ++ "each".toList ++ [' '] ++ ['x', 's'] ++ [' '] ++ "as".toList ++
      [' '] ++ ['x'] ++ []), Tok.tag false false ('/' :: [] ++ "each".toList ++ [])]
    [Node.eachN ["xs"] "x" []]
  · simp only [WFToksF, TokOkF, tagBody]
    refine ⟨⟨noClose_of_no_rbracket _ (by simp), rfl, by simp⟩, by simp [Tok.isText],
      noClose_of_no_rbracket _ (by simp), rfl, by simp⟩
  · rfl
  · exact Derives.eachBlock _ _ ["xs"] "x" [] [] [] [] hopen Derives.nil hclose Derives.nil
  · rfl
  · decide
  · rw [renderLevel_succ, renderNodes_single]
    exact each_shadowing _ _ _ _ ["xs"] "x" [] (.int 1) [] rfl rfl

/-! ### 例 4：`{[ x ]}` に `null`（§4.4 の修飾子の表、修飾子なしの `null` は型エラー） -/

example : render "{[ x ]}" (.obj [("x", .null)]) [] = .error .type := by
  have hid : IsIdent ['x'] := ⟨⟨'x', [], rfl, by decide, by simp⟩, by decide⟩
  have htag : TagGram [' ', 'x', ' '] (.var ["x"] .none) :=
    TagGram.var [' '] ['x'] [] [' '] ["x"] .none (by simp [IsWsOpt, isWs])
      (PathGram.one ['x'] hid) ModGram.none (by simp [IsWsOpt, isWs])
  apply render_error_of "{[ x ]}" _ _ [Tok.tag false false [' ', 'x', ' ']]
    [Node.var ["x"] .none]
  · simp only [WFToksF, TokOkF, tagBody]
    exact ⟨noClose_of_no_rbracket _ (by simp), rfl, by simp⟩
  · rfl
  · exact Derives.var _ ["x"] .none [] [] htag Derives.nil
  · rfl
  · decide
  · rw [renderLevel_succ, renderNodes_single]
    exact var_stringify_error (v := .null) (e := .type) rfl rfl

/-! ### 3 段に分ける補助

`render ... = r` を `rfl` で一度に計算させると、字句解析、構文解析、評価の計算が 1 つの等式の中で
絡み、ブロックや `each`、`include` を含む例で重くなる。3 段に分けて、それぞれを `rfl` で確かめれば軽い。

1. `frontEnd src = some nodes`：字句解析と構文解析。`nodes` は、`rfl` が計算して埋める。
2. 入力データの検査：`decide`。
3. 節点の評価：`renderLevel ... nodes = r`。 -/

/-- 字句解析と構文解析。 -/
def frontEnd (src : String) : Option (List Node) :=
  match tokenize src with
  | .ok toks => parse (applyTrim toks)
  | .error _ => none

theorem render_ok_of_front {P : Policy} (src : String) (kvs : List (String × Value)) (ps : List (String × String))
    (nodes : List Node) (out : String) (hf : frontEnd src = some nodes)
    (hk : (analyzeNodes P .data nodes).isNone = false)
    (hv : (Value.obj kvs).validRoot = true)
    (he : renderLevel P ps (ps.length + 1) [] { root := kvs } .data nodes = .ok out) :
    render src (.obj kvs) ps P = .ok out := by
  unfold frontEnd at hf
  cases ht : tokenize src with
  | error e => rw [ht] at hf; simp at hf
  | ok toks =>
    rw [ht] at hf
    simp only [render, ht, hf, hk, hv, Bool.not_true, ite_false, Bool.false_eq_true, he]

theorem render_error_of_front {P : Policy} (src : String) (kvs : List (String × Value))
    (ps : List (String × String)) (nodes : List Node) (err : Error)
    (hf : frontEnd src = some nodes) (hk : (analyzeNodes P .data nodes).isNone = false)
    (hv : (Value.obj kvs).validRoot = true)
    (he : renderLevel P ps (ps.length + 1) [] { root := kvs } .data nodes = .error err) :
    render src (.obj kvs) ps P = .error err := by
  unfold frontEnd at hf
  cases ht : tokenize src with
  | error e => rw [ht] at hf; simp at hf
  | ok toks =>
    rw [ht] at hf
    simp only [render, ht, hf, hk, hv, Bool.not_true, ite_false, Bool.false_eq_true, he]

/-- 出力の文脈の解析に失敗すれば、入力データによらず、文脈エラーになる。 -/
theorem render_context_error_of_front {P : Policy} (src : String) (data : Value) (ps : List (String × String))
    (nodes : List Node) (hf : frontEnd src = some nodes)
    (hk : analyzeNodes P .data nodes = none) :
    render src data ps P = .error .context := by
  unfold frontEnd at hf
  cases ht : tokenize src with
  | error e => rw [ht] at hf; simp at hf
  | ok toks =>
    rw [ht] at hf
    exact render_context_before_data src data ps P toks nodes ht hf hk

/-- 入力データが不正なら、構文が正しくても、型エラーになる。 -/
theorem render_type_error_of_front {P : Policy} (src : String) (data : Value) (ps : List (String × String))
    (nodes : List Node) (hf : frontEnd src = some nodes)
    (hk : (analyzeNodes P .data nodes).isSome = true) (hv : data.validRoot = false) :
    render src data ps P = .error .type := by
  unfold frontEnd at hf
  cases ht : tokenize src with
  | error e => rw [ht] at hf; simp at hf
  | ok toks =>
    rw [ht] at hf
    exact render_data_before_eval src data ps P toks nodes ht hf hk hv

/-- 字句解析か構文解析が失敗すれば、入力データによらず、構文エラーになる。 -/
theorem render_parse_error_of_front {P : Policy} (src : String) (data : Value) (ps : List (String × String))
    (hf : frontEnd src = none) : render src data ps P = .error .parse := by
  unfold frontEnd at hf
  cases ht : tokenize src with
  | error e =>
    have := tokenize_error_parse src e ht
    subst this
    simp [render, ht]
  | ok toks =>
    rw [ht] at hf
    exact render_parse_error_first src data ps P toks ht hf

/-- 例の検査で、`decide +kernel` に結果の比較をさせるための、決定可能な等号。 -/
instance {α : Type} [DecidableEq α] : DecidableEq (Except Error α) := fun a b => match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error x, .error y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- `render ... = r` を、3 段に分けて `rfl` と `decide` で示す。文脈の解析と評価は、`decide +kernel`（カーネルで計算する。
公理は増えない）で示す。節点の列 `nodes` は、値として与える
（Lean に計算させると、未評価の式のまま次の段に渡って、重くなる）。`nodes` は、`front` の出力から、
`gen_golden.rb` が書き込む。出力の文脈の解析（`analyzeNodes`）がテキストを 1 文字ずつ読むので、再帰の深さの
上限を上げる。 -/
macro "render_stage " n:term : tactic =>
  `(tactic| set_option maxRecDepth 4000 in first
    | exact render_context_error_of_front _ _ _ $n (by rfl) (by decide +kernel)
    | exact render_type_error_of_front _ _ _ $n (by rfl) (by decide +kernel) (by decide)
    | exact render_ok_of_front _ _ _ $n _ (by rfl) (by decide +kernel) (by decide) (by decide +kernel)
    | exact render_error_of_front _ _ _ $n _ (by rfl) (by decide +kernel) (by decide) (by decide +kernel))

/-- 字句解析か構文解析が失敗する例。 -/
macro "render_stage_fail" : tactic =>
  `(tactic| exact render_parse_error_of_front _ _ _ (by rfl))

end Natsuzora
