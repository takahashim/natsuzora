import Natsuzora.Eval

/-! 証明する性質（`spec/formal.md` の「証明する性質」）。 -/

namespace Natsuzora

/-! ### §3.3 真偽判定 -/

theorem truthy_null : Value.null.truthy = false := rfl
theorem truthy_false : (Value.bool false).truthy = false := rfl
theorem truthy_true : (Value.bool true).truthy = true := rfl
theorem truthy_int_zero : (Value.int 0).truthy = false := rfl
theorem truthy_int_ne (i : Int) (h : i ≠ 0) : (Value.int i).truthy = true := by
  simp [Value.truthy, h]
theorem truthy_str_empty : (Value.str "").truthy = false := by decide
theorem truthy_str_ne (s : String) (h : s ≠ "") : (Value.str s).truthy = true := by
  simp [Value.truthy, h]
/-- 文字列 `"0"` は真である。 -/
theorem truthy_str_zero : (Value.str "0").truthy = true := by decide
theorem truthy_arr_empty : (Value.arr []).truthy = false := rfl
theorem truthy_arr_cons (x : Value) (xs : List Value) : (Value.arr (x :: xs)).truthy = true := rfl
theorem truthy_obj_empty : (Value.obj []).truthy = false := rfl
theorem truthy_obj_cons (kv : String × Value) (kvs : List (String × Value)) :
    (Value.obj (kv :: kvs)).truthy = true := rfl

/-! ### §3.4 文字列化 -/

theorem stringify_str (s : String) : (Value.str s).stringify = .ok s := rfl
theorem stringify_int (i : Int) : (Value.int i).stringify = .ok (toString i) := rfl
theorem stringify_null : Value.null.stringify = .error .type := rfl
theorem stringify_bool (b : Bool) : (Value.bool b).stringify = .error .type := rfl
theorem stringify_arr (xs : List Value) : (Value.arr xs).stringify = .error .type := rfl
theorem stringify_obj (kvs : List (String × Value)) : (Value.obj kvs).stringify = .error .type := rfl

/-! ### §4.4 エスケープ -/

/-- 5 つの文字参照。 -/
def refs : List String := ["&amp;", "&lt;", "&gt;", "&quot;", "&#39;"]

/-- 1 文字のエスケープは、文字参照のどれかか、特別な 5 文字以外の文字そのものである。 -/
theorem escapeChar_cases (c : Char) :
    escapeChar c ∈ refs ∨
      (escapeChar c = String.singleton c ∧ c ≠ '&' ∧ c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'') := by
  unfold escapeChar
  split <;> simp_all [refs]

/-- エスケープの結果は、文字参照と、特別な 5 文字以外の 1 文字の連なりである。
したがって `&` は文字参照の先頭にだけ現れる。 -/
theorem escape_blocks (s : String) :
    ∃ bs : List String, escape s = String.join bs ∧
      ∀ b ∈ bs, b ∈ refs ∨
        ∃ c, b = String.singleton c ∧ c ≠ '&' ∧ c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  refine ⟨s.toList.map escapeChar, rfl, ?_⟩
  intro b hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  rcases escapeChar_cases c with h | ⟨h, hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, h, hc⟩

/-- 結果に `<`、`>`、`"`、`'` は現れない。 -/
theorem escape_no_special (s : String) :
    ∀ c ∈ (escape s).toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  intro c hc
  simp only [escape, String.toList_join, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨_, ⟨d, _, rfl⟩, hd⟩ := hc
  rcases escapeChar_cases d with h | ⟨h, hd'⟩
  · have all : ∀ r ∈ refs, ∀ d ∈ r.toList, d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by decide
    exact all _ h c hd
  · rw [h, String.toList_singleton] at hd
    simp at hd
    subst hd
    simp_all

/-! ### §4.3 trim -/

/-- 左 trim が削るのは、テキストの末尾にあるスペースとタブだけで、残りは先頭から順序を保つ。 -/
theorem trimTrailing_removes_only_hspace (l : List Char) :
    ∃ tl : List Char, l = trimTrailingL l ++ tl ∧ ∀ c ∈ tl, isHSpace c = true := by
  unfold trimTrailingL
  simp only []
  split
  · rename_i h
    refine ⟨(l.reverse.takeWhile fun c => !(c == '\n' || c == '\r')).reverse, ?_, ?_⟩
    · rw [← List.reverse_append, List.takeWhile_append_dropWhile (p := fun c => !(c == '\n' || c == '\r')) (l := l.reverse)]
      simp
    · intro c hc
      exact List.all_eq_true.mp h c (List.mem_reverse.mp hc)
  · exact ⟨[], by simp, by simp⟩

theorem mem_takeWhile_prop {p : Char → Bool} {l : List Char} {c : Char}
    (hc : c ∈ l.takeWhile p) : p c = true := by
  induction l with
  | nil => simp at hc
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hc
    split at hc
    · rename_i h
      rcases List.mem_cons.mp hc with rfl | h2
      · exact h
      · exact ih h2
    · simp at hc

/-- 右 trim が削るのは、テキストの先頭のスペースとタブと、その次の改行 1 つ（`\n`、`\r\n`、`\r`）
だけで、残りは順序を保つ。 -/
theorem trimLeading_removes_only_hspace_and_a_break (l : List Char) :
    ∃ hs nl : List Char, (∀ c ∈ hs, isHSpace c = true) ∧
      (nl = [] ∨ nl = ['\n'] ∨ nl = ['\r', '\n'] ∨ nl = ['\r']) ∧
      l = hs ++ nl ++ trimLeadingL l := by
  have hsplit := List.takeWhile_append_dropWhile (p := isHSpace) (l := l)
  have hall : ∀ c ∈ l.takeWhile isHSpace, isHSpace c = true := fun c hc =>
    mem_takeWhile_prop hc
  unfold trimLeadingL
  split
  · have heq : l.dropWhile isHSpace = [] := by assumption
    rw [heq] at hsplit
    exact ⟨l.takeWhile isHSpace, [], hall, by simp, by simpa using hsplit.symm⟩
  · rename_i r heq
    rw [heq] at hsplit
    exact ⟨l.takeWhile isHSpace, ['\n'], hall, by simp, by simpa using hsplit.symm⟩
  · rename_i r heq
    rw [heq] at hsplit
    exact ⟨l.takeWhile isHSpace, ['\r', '\n'], hall, by simp, by simpa using hsplit.symm⟩
  · rename_i r _ heq
    rw [heq] at hsplit
    exact ⟨l.takeWhile isHSpace, ['\r'], hall, by simp, by simpa using hsplit.symm⟩
  · exact ⟨[], [], by simp, by simp, by simp⟩

/-! ### §4.6.3 include の循環 -/

/-- 呼び出し中の `include` と同じ名前の `include` を評価すると、`IncludeError` になる。 -/
theorem include_cycle (partials : List (String × String)) (n : Nat) (stack : List String)
    (env : Env) (name : String) (args : List (String × Path)) (h : name ∈ stack) :
    renderLevel partials (n + 1) stack env [.includeN name args] = .error .include := by
  simp [renderLevel, renderNodes, renderNode, h, throw, throwThe, MonadExceptOf.throw, bind,
    Except.bind]

/-! ### §4.5.4 コメントと §2.3 デリミタエスケープ -/

theorem scanTag_close (rest acc : List Char) :
    scanTag (']' :: '}' :: rest) acc = some (acc.reverse, rest) := by
  simp [scanTag]

theorem scanTag_step (c : Char) (t acc : List Char)
    (hne : ¬ (c = ']' ∧ ∃ rest, t = '}' :: rest)) :
    scanTag (c :: t) acc = scanTag t (c :: acc) := by
  cases t with
  | nil => simp [scanTag]
  | cons d u =>
    by_cases hc : c = ']'
    · by_cases hd : d = '}'
      · exact absurd ⟨hc, u, by simp [hd]⟩ hne
      · subst hc
        simp [scanTag, hd]
    · simp [scanTag, hc]

/-- タグは最初の `]}` で終わる。`scanTag` が `some (body, rest')` を返すとき、入力は
`b ++ "]}" ++ rest'` の形で、`body` は `b` の前に積んだ文字を足したもの、そして `]}` が
`b` より手前から始まることはない。 -/
theorem scanTag_first_close (cs acc body rest' : List Char)
    (h : scanTag cs acc = some (body, rest')) :
    ∃ b, body = acc.reverse ++ b ∧ cs = b ++ ']' :: '}' :: rest' ∧
      ∀ p q, cs = p ++ ']' :: '}' :: q → b.length ≤ p.length := by
  induction cs generalizing acc with
  | nil => simp [scanTag] at h
  | cons c t ih =>
    by_cases hc : c = ']' ∧ ∃ rest, t = '}' :: rest
    · obtain ⟨rfl, rest, rfl⟩ := hc
      rw [scanTag_close] at h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, by simp, fun p q _ => by simp⟩
    · rw [scanTag_step c t acc hc] at h
      obtain ⟨b, hb, hcs, hmin⟩ := ih (c :: acc) h
      refine ⟨c :: b, by simpa using hb, by simp [hcs], ?_⟩
      intro p q hpq
      cases p with
      | nil =>
        exfalso
        simp at hpq
        obtain ⟨rfl, hq⟩ := hpq
        exact hc ⟨rfl, q, hq⟩
      | cons x p' =>
        simp at hpq
        obtain ⟨rfl, hq⟩ := hpq
        simpa using hmin p' q hq

/-- デリミタエスケープ `{[{]}` は、リテラルの `{[` 1 つになる。タグにも、テキストの区切りにもならない。 -/
theorem lex_delimiter_escape (n : Nat) (rest acc : List Char) (out : List Tok) :
    lex (n + 1) ('{' :: '[' :: '{' :: ']' :: '}' :: rest) acc out =
      lex n rest ('[' :: '{' :: acc) out := by
  simp [lex]

/-- コメント（内側が `%` で始まるタグ）は、出力に何も足さない。左 trim だけが、手前のテキストに効く。 -/
theorem comment_adds_no_item (st : TrimState) (l r : Bool) (c : List Char) :
    (st.step (.tag l r ('%' :: c))).out =
      (if l then modifyLastText trimTrailing st.out else st.out) := by
  simp [TrimState.step]

/-! ### §6 検査の順序 -/

/-- 構文エラーは、入力データより先に報告される。 -/
theorem render_parse_error_first (source : String) (data : Value) (partials : List (String × String))
    (toks : List Tok) (ht : tokenize source = .ok toks) (hp : parse (applyTrim toks) = none) :
    render source data partials = .error .parse := by
  simp [render, ht, hp]

/-- 構文解析が通れば、評価より先に入力データの検査が行われる。
入力データが連想配列でない、または禁じられた値を含むなら、評価の結果によらず型エラーになる。 -/
theorem render_data_before_eval (source : String) (data : Value) (partials : List (String × String))
    (toks : List Tok) (nodes : List Node) (ht : tokenize source = .ok toks)
    (hp : parse (applyTrim toks) = some nodes) (hd : data.validRoot = false) :
    render source data partials = .error .type := by
  cases data <;> simp_all [render, Value.validRoot]

/-! ### §5 名前解決とシャドーイング -/

/-- 存在しないキーをたどると未定義参照になる。 -/
theorem walk_missing (kvs : List (String × Value)) (k : String) (ks : List String)
    (h : assoc k kvs = none) : walk (.obj kvs) (k :: ks) = .error .undefinedVariable := by
  simp [walk, h, throw, throwThe, MonadExceptOf.throw]

/-- 連想配列でない値の中をたどると型エラーになる。 -/
theorem walk_non_object (v : Value) (k : String) (ks : List String)
    (h : ∀ kvs, v ≠ .obj kvs) : walk v (k :: ks) = .error .type := by
  cases v <;> simp_all [walk, throw, throwThe, MonadExceptOf.throw]

/-- 反復変数が見えている名前と重なると、配列が空でなければシャドーイングエラーになる。 -/
theorem each_shadowing (inc : IncludeFn) (env : Env) (p : Path) (name : String)
    (body : List Node) (x : Value) (xs : List Value)
    (hr : env.resolve p = .ok (.arr (x :: xs))) (hb : env.binds name = true) :
    renderNode inc env (.eachN p name body) = .error .shadowing := by
  simp [renderNode, hr, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- 配列が空なら、反復の本体は一度も評価されないので、重なっていてもエラーにならない。
シャドーイングの検査は反復ごとに行われる。 -/
theorem each_empty (inc : IncludeFn) (env : Env) (p : Path) (name : String)
    (body : List Node) (hr : env.resolve p = .ok (.arr [])) :
    renderNode inc env (.eachN p name body) = .ok "" := by
  simp [renderNode, hr, bind, Except.bind, pure, Except.pure]

end Natsuzora
