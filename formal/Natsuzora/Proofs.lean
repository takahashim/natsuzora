import Natsuzora.Eval

/-! 証明する性質（`spec/formal.md` の「証明する性質」）。

実装（`Eval.lean` など）についての小さな性質を、`spec.md` の節ごとに集めたファイル。
真偽判定、文字列化、エスケープ、trim、字句、include の順。後続の証明ファイル
（`LexProofs.lean`、`ParseTag.lean` など）は、ここの補題を使うことがある。

まず定理の主張と、その説明だけを順に読めばよい。`:= by` の証明本体は監査用に置いてある。 -/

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
theorem include_cycle (P : Policy) (partials : List (String × String)) (n : Nat) (stack : List String)
    (env : Env) (st : Html) (name : String) (args : List (String × Path)) (h : name ∈ stack) :
    renderLevel P partials (n + 1) stack env st [.includeN name args] = .error .include := by
  simp [renderLevel, includeStep, renderNodes, renderNode, h, throw, throwThe, MonadExceptOf.throw, bind,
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
    (P : Policy) (toks : List Tok) (ht : tokenize source = .ok toks) (hp : parse (applyTrim toks) = none) :
    render source data partials P = .error .parse := by
  simp [render, ht, hp]

/-- 構文解析が通れば、入力データより先に、出力の文脈が解析される（§4.7.1）。解析に失敗すれば、入力データと
評価によらず文脈エラーになる。 -/
theorem render_context_before_data (source : String) (data : Value) (partials : List (String × String))
    (P : Policy) (toks : List Tok) (nodes : List Node) (ht : tokenize source = .ok toks)
    (hp : parse (applyTrim toks) = some nodes) (hk : analyzeNodes P .data nodes = none) :
    render source data partials P = .error .context := by
  simp [render, ht, hp, hk]

/-- 構文解析と出力の文脈の解析が通れば、評価より先に入力データの検査が行われる。
入力データが連想配列でない、または禁じられた値を含むなら、評価の結果によらず型エラーになる。 -/
theorem render_data_before_eval (source : String) (data : Value) (partials : List (String × String))
    (P : Policy) (toks : List Tok) (nodes : List Node) (ht : tokenize source = .ok toks)
    (hp : parse (applyTrim toks) = some nodes) (hk : (analyzeNodes P .data nodes).isSome)
    (hd : data.validRoot = false) :
    render source data partials P = .error .type := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hk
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
theorem each_shadowing (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (name : String)
    (body : List Node) (x : Value) (xs : List Value)
    (hr : env.resolve p = .ok (.arr (x :: xs))) (hb : env.binds name = true) :
    renderNode P inc env st (.eachN p name body) = .error .shadowing := by
  simp [renderNode, eachLoop, hr, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- 配列が空なら、反復の本体は一度も評価されないので、重なっていてもエラーにならない。
シャドーイングの検査は反復ごとに行われる。 -/
theorem each_empty (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (name : String)
    (body : List Node) (hr : env.resolve p = .ok (.arr [])) :
    renderNode P inc env st (.eachN p name body) = .ok "" := by
  simp [renderNode, eachLoop, hr, bind, Except.bind, pure, Except.pure]

/-! ### §4.4 修飾子の表 -/

theorem modifier_none_null : stringifyWith .none .null = .error .type := rfl
theorem modifier_none_empty : stringifyWith .none (.str "") = .ok "" := rfl
theorem modifier_none_value (i : Int) : stringifyWith .none (.int i) = .ok (toString i) := rfl
theorem modifier_nullable_null : stringifyWith .nullable .null = .ok "" := rfl
theorem modifier_nullable_empty : stringifyWith .nullable (.str "") = .ok "" := rfl
theorem modifier_nullable_value (s : String) : stringifyWith .nullable (.str s) = .ok s := rfl
theorem modifier_required_null : stringifyWith .required .null = .error .type := rfl
theorem modifier_required_empty : stringifyWith .required (.str "") = .error .type := rfl
/-- `!` は空文字列を拒むが、数値 0 は許す。 -/
theorem modifier_required_zero : stringifyWith .required (.int 0) = .ok "0" := rfl
theorem modifier_required_value (s : String) (h : s ≠ "") :
    stringifyWith .required (.str s) = .ok s := by
  unfold stringifyWith
  split <;> simp_all [Value.stringify, pure, Except.pure]

/-! ### §4.5.1 if と unless -/

theorem if_true_branch (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (v : Value) (t : List Node)
    (e : Option (List Node)) (hr : env.resolve p = .ok v) (ht : v.truthy = true) :
    renderNode P inc env st (.ifN p t e) = renderNodes P inc env st t := by
  unfold renderNode
  simp only [hr, bind, Except.bind, ht]
  rfl

theorem if_false_without_else (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (v : Value) (t : List Node)
    (hr : env.resolve p = .ok v) (ht : v.truthy = false) :
    renderNode P inc env st (.ifN p t none) = .ok "" := by
  simp [renderNode, hr, ht, bind, Except.bind, pure, Except.pure]

theorem if_false_with_else (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (v : Value) (t b : List Node)
    (hr : env.resolve p = .ok v) (ht : v.truthy = false) :
    renderNode P inc env st (.ifN p t (some b)) = renderNodes P inc env st b := by
  simp [renderNode, hr, ht, bind, Except.bind]

theorem unless_false_branch (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (v : Value) (body : List Node)
    (hr : env.resolve p = .ok v) (ht : v.truthy = false) :
    renderNode P inc env st (.unlessN p body) = renderNodes P inc env st body := by
  simp [renderNode, hr, ht, bind, Except.bind]

theorem unless_true_branch (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (v : Value) (body : List Node)
    (hr : env.resolve p = .ok v) (ht : v.truthy = true) :
    renderNode P inc env st (.unlessN p body) = .ok "" := by
  simp [renderNode, hr, ht, bind, Except.bind, pure, Except.pure]

/-! ### §4.5.3 unsecure -/

/-- `unsecure` は文字列化の結果をそのまま出し、エスケープしない。 -/
theorem unsecure_not_escaped (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (v : Value)
    (hr : env.resolve p = .ok v) :
    renderNode P inc env st (.unsecure p) = v.stringify := by
  simp [renderNode, hr, bind, Except.bind]

/-! ### §5.1 名前解決の優先順位 -/

/-- 内側のスコープの束縛は、同じ名前のルートのキーより優先される（`include` の引数も同じ）。 -/
theorem lookup_scope_before_root (env : Env) (sc : List (String × Value)) (k : String) (v : Value)
    (h : assoc k sc = some v) :
    ({ env with scopes := sc :: env.scopes } : Env).lookup k = some v := by
  simp [Env.lookup, h]

/-- どのスコープにもなければ、ルートを引く。 -/
theorem lookup_root_fallback (root : List (String × Value)) (k : String) :
    ({ root := root } : Env).lookup k = assoc k root := by
  simp [Env.lookup]

/-! ### §2.2 予約語と識別子 -/

/-- 予約語は識別子にならない。 -/
theorem ident_rejects_reserved : ∀ w ∈ reserved, ident w.toList = none := by decide

/-- `_` で始まる名前は識別子にならない（§5.2）。 -/
theorem ident_rejects_underscore (cs : List Char) : ident ('_' :: cs) = none := by
  simp [ident, isAlpha]

/-- 識別子は英字で始まる。 -/
theorem ident_starts_with_alpha (w : List Char) (s : String) (h : ident w = some s) :
    ∃ c cs, w = c :: cs ∧ isAlpha c = true := by
  cases w with
  | nil => simp [ident] at h
  | cons c cs =>
    by_cases hc : isAlpha c = true
    · exact ⟨c, cs, rfl, hc⟩
    · simp [ident, hc] at h

/-! ### 評価の合成 -/

/-- 節点の列を読んだあとの文脈（評価が後ろの節点に進む状態）。 -/
def afterNodes (P : Policy) (st : Html) (ns : List Node) : Html :=
  ns.foldl (afterNode P) st


/-- 節点の列の評価は、前半と後半の評価の連結である。前半が失敗すれば、後半は評価されない。 -/
theorem renderNodes_append (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (a b : List Node) :
    renderNodes P inc env st (a ++ b) = (do
      let x ← renderNodes P inc env st a
      let y ← renderNodes P inc env (afterNodes P st a) b
      pure (x ++ y)) := by
  induction a generalizing st with
  | nil =>
    cases h : renderNodes P inc env st b <;>
      simp [renderNodes, h, bind, Except.bind, pure, Except.pure, afterNodes]
  | cons n ns ih =>
    simp only [List.cons_append, renderNodes, ih]
    cases h1 : renderNode P inc env st n <;> simp [bind, Except.bind]
    rename_i x
    cases h2 : renderNodes P inc env (afterNode P st n) ns <;> simp []
    rename_i y
    simp only [pure, Except.pure, afterNodes, List.foldl_cons]
    cases h3 : renderNodes P inc env (List.foldl (afterNode P) (afterNode P st n) ns) b <;>
      simp [pure, Except.pure, String.append_assoc]

/-- テキストだけの列は、そのテキストの連結になる。 -/
theorem renderNodes_texts (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (ss : List String) :
    renderNodes P inc env st (ss.map Node.text) = .ok (String.join ss) := by
  induction ss generalizing st with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, renderNodes, renderNode, ih, bind, Except.bind, pure, Except.pure]
    rw [String.join_cons]

/-! ### §4.3 trim が必要な部分をすべて削ること

上の 2 つの定理は「削ってよい文字」の保証で、何も削らない関数でも満たされる。
ここでは、仕様の手順どおりに削るべき入力で、削る範囲が過不足ないことを示す。 -/

theorem takeWhile_dropWhile_append {p : Char → Bool} :
    ∀ (xs ys : List Char), (∀ c ∈ xs, p c = true) → (∀ y ∈ ys.head?, p y = false) →
      (xs ++ ys).takeWhile p = xs ∧ (xs ++ ys).dropWhile p = ys
  | [], ys, _, hy => by
    cases ys with
    | nil => simp
    | cons y ys => simp [hy y (by simp)]
  | x :: xs, ys, hx, hy => by
    have hx' := hx x (by simp)
    have := takeWhile_dropWhile_append xs ys (fun c hc => hx c (by simp [hc])) hy
    simp [hx', this]

/-- 左 trim：最後の改行の後ろ（改行がなければ全体）がスペースとタブだけなら、その部分をすべて削る。 -/
theorem trimTrailing_trims_blank_last_line (pre tl : List Char)
    (hpre : pre = [] ∨ ∃ pre' b, pre = pre' ++ [b] ∧ (b = '\n' ∨ b = '\r'))
    (hbreak : ∀ c ∈ tl, c ≠ '\n' ∧ c ≠ '\r')
    (hblank : ∀ c ∈ tl, isHSpace c = true) :
    trimTrailingL (pre ++ tl) = pre := by
  have key := takeWhile_dropWhile_append
    (p := fun c => !(c == '\n' || c == '\r')) tl.reverse pre.reverse
    (by
      intro c hc
      have := hbreak c (List.mem_reverse.mp hc)
      simp [this.1, this.2])
    (by
      rcases hpre with rfl | ⟨pre', b, rfl, hb⟩
      · simp
      · intro y hy
        simp at hy
        subst hy
        rcases hb with rfl | rfl <;> simp)
  unfold trimTrailingL
  simp only [List.reverse_append]
  rw [key.1, key.2]
  have : tl.reverse.all isHSpace = true := by
    simp only [List.all_eq_true, List.mem_reverse]
    exact hblank
  simp [this]

/-- 左 trim：最後の行に空白以外の文字があれば、何も削らない。 -/
theorem trimTrailing_keeps_nonblank_last_line (pre tl : List Char)
    (hpre : pre = [] ∨ ∃ pre' b, pre = pre' ++ [b] ∧ (b = '\n' ∨ b = '\r'))
    (hbreak : ∀ c ∈ tl, c ≠ '\n' ∧ c ≠ '\r')
    (hnb : ∃ c ∈ tl, isHSpace c = false) :
    trimTrailingL (pre ++ tl) = pre ++ tl := by
  have key := takeWhile_dropWhile_append
    (p := fun c => !(c == '\n' || c == '\r')) tl.reverse pre.reverse
    (by
      intro c hc
      have := hbreak c (List.mem_reverse.mp hc)
      simp [this.1, this.2])
    (by
      rcases hpre with rfl | ⟨pre', b, rfl, hb⟩
      · simp
      · intro y hy
        simp at hy
        subst hy
        rcases hb with rfl | rfl <;> simp)
  unfold trimTrailingL
  simp only [List.reverse_append]
  rw [key.1]
  obtain ⟨c, hc, hf⟩ := hnb
  have : tl.reverse.all isHSpace = false := by
    simp only [List.all_eq_false, List.mem_reverse]
    exact ⟨c, hc, by simp [hf]⟩
  simp [this]

theorem dropWhile_hspace_append (hs rest : List Char) (hh : ∀ c ∈ hs, isHSpace c = true)
    (hr : ∀ y ∈ rest.head?, isHSpace y = false) :
    (hs ++ rest).dropWhile isHSpace = rest :=
  (takeWhile_dropWhile_append (p := isHSpace) hs rest hh hr).2

/-- 右 trim：先頭のスペースとタブに `\n` が続くなら、その `\n` までを削る。 -/
theorem trimLeading_lf (hs r : List Char) (hh : ∀ c ∈ hs, isHSpace c = true) :
    trimLeadingL (hs ++ '\n' :: r) = r := by
  unfold trimLeadingL
  rw [dropWhile_hspace_append hs _ hh (by simp [isHSpace])]
  rfl

/-- 右 trim：`\r\n` は 1 組として削る。 -/
theorem trimLeading_crlf (hs r : List Char) (hh : ∀ c ∈ hs, isHSpace c = true) :
    trimLeadingL (hs ++ '\r' :: '\n' :: r) = r := by
  unfold trimLeadingL
  rw [dropWhile_hspace_append hs _ hh (by simp [isHSpace])]
  rfl

/-- 右 trim：`\r` の次が `\n` でなければ、`\r` だけを削る。 -/
theorem trimLeading_cr (hs r : List Char) (hh : ∀ c ∈ hs, isHSpace c = true)
    (hr : r.head? ≠ some '\n') : trimLeadingL (hs ++ '\r' :: r) = r := by
  unfold trimLeadingL
  rw [dropWhile_hspace_append hs _ hh (by simp [isHSpace])]
  cases r with
  | nil => rfl
  | cons c r' =>
    have : c ≠ '\n' := fun h => hr (by simp [h])
    simp [this]

/-- 右 trim：スペースとタブだけで終わるテキストは、空になる。 -/
theorem trimLeading_blank (hs : List Char) (hh : ∀ c ∈ hs, isHSpace c = true) :
    trimLeadingL hs = [] := by
  unfold trimLeadingL
  have := dropWhile_hspace_append hs [] hh (by simp)
  simp only [List.append_nil] at this
  rw [this]

/-- 右 trim：スペースとタブの後に、改行でない文字があれば、何も削らない。 -/
theorem trimLeading_keeps_nonblank (hs r : List Char) (c : Char)
    (hh : ∀ c ∈ hs, isHSpace c = true) (hc : isHSpace c = false)
    (h1 : c ≠ '\n') (h2 : c ≠ '\r') :
    trimLeadingL (hs ++ c :: r) = hs ++ c :: r := by
  unfold trimLeadingL
  rw [dropWhile_hspace_append hs (c :: r) hh (by simp [hc])]
  simp [h1, h2]

/-! ### §4.3.3 trim の適用範囲 -/

/-- 左 trim は、間にあるタグ（コメントを含む）をまたいで、最後のテキストに効く。 -/
theorem modifyLastText_crosses_tag (f : String → String) (inner : List Char) (rest : List Item) :
    modifyLastText f (.tag inner :: rest) = .tag inner :: modifyLastText f rest := rfl

theorem modifyLastText_text (f : String → String) (s : String) (rest : List Item) :
    modifyLastText f (.text s :: rest) = .text (f s) :: rest := rfl

/-- 右 trim の指定は、タグ（コメントを含む）をまたいで持ち越される。 -/
theorem strip_survives_tag (st : TrimState) (h : st.strip = true) (l r : Bool) (inner : List Char) :
    (st.step (.tag l r inner)).strip = true := by
  simp [TrimState.step, h]

/-- 右 trim の指定のあと、タグだけが続いて次のテキストが現れると、そのテキストは右 trim される。 -/
theorem right_trim_reaches_next_text (st : TrimState) (hs : st.strip = true)
    (tags : List Tok) (ht : ∀ t ∈ tags, ∃ l r i, t = .tag l r i) (s : String) :
    ((tags ++ [Tok.text s]).foldl TrimState.step st).strip = false ∧
    ((tags ++ [Tok.text s]).foldl TrimState.step st).out =
      (let o := (tags.foldl TrimState.step st).out
       if (trimLeading s).isEmpty then o else Item.text (trimLeading s) :: o) := by
  have hstrip : ∀ (ts : List Tok), (∀ t ∈ ts, ∃ l r i, t = .tag l r i) →
      ∀ st' : TrimState, st'.strip = true → (ts.foldl TrimState.step st').strip = true := by
    intro ts
    induction ts with
    | nil => intro _ st' h; exact h
    | cons t ts ih =>
      intro hts st' h
      obtain ⟨l, r, i, rfl⟩ := hts t (by simp)
      exact ih (fun u hu => hts u (by simp [hu])) _ (strip_survives_tag st' h l r i)
  have := hstrip tags ht st hs
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, TrimState.step, this]
  simp

/-! ### §4.4 エスケープの対応 -/

theorem escapeChar_amp : escapeChar '&' = "&amp;" := rfl
theorem escapeChar_lt : escapeChar '<' = "&lt;" := rfl
theorem escapeChar_gt : escapeChar '>' = "&gt;" := rfl
theorem escapeChar_quot : escapeChar '"' = "&quot;" := rfl
theorem escapeChar_apos : escapeChar '\'' = "&#39;" := rfl
theorem escapeChar_other (c : Char) (h1 : c ≠ '&') (h2 : c ≠ '<') (h3 : c ≠ '>') (h4 : c ≠ '"')
    (h5 : c ≠ '\'') : escapeChar c = String.singleton c := by
  unfold escapeChar
  split <;> simp_all

/-- エスケープは文字ごとに行われる。 -/
theorem escape_append (a b : String) : escape (a ++ b) = escape a ++ escape b := by
  simp [escape, String.toList_append, List.map_append, String.join_append]

/-- 5 つの特別な文字は、それぞれ決まった文字参照になる。 -/
theorem escape_specials : escape "&<>\"'" = "&amp;&lt;&gt;&quot;&#39;" := by decide

/-! ### §4.4 変数展開の評価 -/

/-- 名前解決に失敗すれば、修飾子によらずそのエラーになる（修飾子の表の undefined の列）。 -/
theorem var_resolve_error (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (m : Modifier) (e : Error)
    (hr : env.resolve p = .error e) : renderNode P inc env st (.var p m) = .error e := by
  unfold renderNode
  simp only [hr, bind, Except.bind]

/-- 文字列化に成功すれば、その結果にエスケープを適用したものを出力する。 -/
theorem var_escapes (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (m : Modifier) (v : Value) (str : String)
    (hr : env.resolve p = .ok v) (hs : stringifyWith m v = .ok str) :
    renderNode P inc env st (.var p m) = ctxCheck P st str := by
  unfold renderNode
  simp only [hr, hs, bind, Except.bind]

/-- 文字列化に失敗すれば、そのエラーになる。 -/
theorem var_stringify_error (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) (p : Path) (m : Modifier) (v : Value)
    (e : Error) (hr : env.resolve p = .ok v) (hs : stringifyWith m v = .error e) :
    renderNode P inc env st (.var p m) = .error e := by
  unfold renderNode
  simp only [hr, hs, bind, Except.bind, Functor.map, Except.map]

/-! ### §5.1 名前解決：ルートへの到達 -/

/-- スコープが何段あっても、どれにも名前がなければ、ルートを引く。 -/
theorem lookup_root_after_scopes (env : Env) (k : String)
    (h : ∀ sc ∈ env.scopes, assoc k sc = none) : env.lookup k = assoc k env.root := by
  have : env.scopes.findSome? (assoc k) = none := by
    rw [List.findSome?_eq_none_iff]
    intro sc hsc
    exact h sc hsc
  simp [Env.lookup, this]

/-! ### 字句解析の成功と失敗 -/

/-- 入力のどこかに `]}` があれば、`scanTag` は成功する。 -/
theorem scanTag_some_of_occurs (cs acc : List Char) (h : ∃ p q, cs = p ++ ']' :: '}' :: q) :
    ∃ r, scanTag cs acc = some r := by
  induction cs generalizing acc with
  | nil => obtain ⟨p, q, hpq⟩ := h; cases p <;> simp at hpq
  | cons c t ih =>
    by_cases hc : c = ']' ∧ ∃ rest, t = '}' :: rest
    · obtain ⟨rfl, rest, rfl⟩ := hc
      exact ⟨_, scanTag_close rest acc⟩
    · rw [scanTag_step c t acc hc]
      apply ih
      obtain ⟨p, q, hpq⟩ := h
      cases p with
      | nil =>
        simp at hpq
        obtain ⟨rfl, hq⟩ := hpq
        exact absurd ⟨rfl, q, hq⟩ hc
      | cons x p' =>
        simp at hpq
        exact ⟨p', q, hpq.2⟩

/-- `scanTag` が成功するのは、入力のどこかに `]}` があるときに限る。
なければ `none` になり、字句解析は構文エラーを返す（タグの閉じ忘れ、§6）。 -/
theorem scanTag_none_iff (cs acc : List Char) :
    scanTag cs acc = none ↔ ¬ ∃ p q, cs = p ++ ']' :: '}' :: q := by
  constructor
  · intro h hex
    obtain ⟨r, hr⟩ := scanTag_some_of_occurs cs acc hex
    rw [h] at hr
    simp at hr
  · intro h
    cases hs : scanTag cs acc with
    | none => rfl
    | some r =>
      obtain ⟨b, _, hcs, _⟩ := scanTag_first_close cs acc r.1 r.2 (by simpa using hs)
      exact absurd ⟨b, r.2, hcs⟩ h

/-- 成功すると、残りの入力は元より `]}` の 2 文字以上短い。 -/
theorem scanTag_rest_shorter (cs acc body rest' : List Char)
    (h : scanTag cs acc = some (body, rest')) : rest'.length + 2 ≤ cs.length := by
  obtain ⟨b, _, hcs, _⟩ := scanTag_first_close cs acc body rest' h
  rw [hcs]
  simp

/-- 燃料が入力の長さより大きければ、字句解析の結果は燃料によらない。
したがって、公開入口の `入力の長さ + 1` で燃料切れの分岐には到達しない。 -/
theorem lex_fuel_stable : ∀ (n m : Nat) (cs acc : List Char) (out : List Tok),
    cs.length < n → cs.length < m → lex n cs acc out = lex m cs acc out := by
  intro n
  induction n with
  | zero => intro m cs acc out h; omega
  | succ n ih =>
    intro m cs acc out hn hm
    cases m with
    | zero => omega
    | succ m =>
      unfold lex
      split
      · rfl
      · rename_i rest
        exact ih m rest _ out (by simp at hn; omega) (by simp at hm; omega)
      · rename_i rest _
        cases hs : scanTag rest [] with
        | none => simp
        | some r =>
          have := scanTag_rest_shorter rest [] r.1 r.2 (by simpa using hs)
          simp only []
          exact ih m r.2 [] _ (by simp at hn; omega) (by simp at hm; omega)
      · rename_i c rest _ _
        exact ih m rest _ out (by simp at hn; omega) (by simp at hm; omega)

/-! ### §4.6.3 include の燃料の十分性

`renderLevel` は入れ子の深さに燃料を取り、燃料が尽きると `IncludeError` にする。
公開入口は `パーシャルの数 + 1` を与える。燃料が足りなくて、本来は成功する評価が
`IncludeError` になることはない、つまり結果が燃料の量によらないことを示す。 -/

/-- まだ呼び出し中でないパーシャルの名前の数（重複は数え直す）。呼び出しごとに真に減る。 -/
def remaining (partials : List (String × String)) (stack : List String) : Nat :=
  ((partials.map Prod.fst).filter (fun n => !stack.contains n)).length

theorem lookup_mem_names (partials : List (String × String)) (name src : String)
    (h : partials.lookup name = some src) : name ∈ partials.map Prod.fst := by
  induction partials with
  | nil => simp [List.lookup] at h
  | cons kv t ih =>
    obtain ⟨k, v⟩ := kv
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [List.map_cons, List.mem_cons]
      left
      simpa using hk.symm
    · simp only [List.map_cons, List.mem_cons]
      right
      exact ih h

theorem remaining_lt (partials : List (String × String)) (stack : List String) (name : String)
    (hmem : name ∈ partials.map Prod.fst) (hnot : stack.contains name = false) :
    remaining partials (name :: stack) < remaining partials stack := by
  unfold remaining
  have heq : (partials.map Prod.fst).filter (fun n => !(name :: stack).contains n) =
      ((partials.map Prod.fst).filter (fun n => !stack.contains n)).filter (fun n => n != name) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h1 : x = name
    · subst h1; simp
    · by_cases h2 : x ∈ stack <;> simp [h1, h2]
  rw [heq, List.length_filter_lt_length_iff_exists]
  exact ⟨name, List.mem_filter.mpr ⟨hmem, by simpa using hnot⟩, by simp⟩

/-- 燃料が `remaining` より大きければ、評価の結果は燃料によらない。 -/
theorem renderLevel_fuel_stable (P : Policy) (partials : List (String × String)) :
    ∀ (n m : Nat) (stack : List String) (env : Env) (st : Html) (nodes : List Node),
      remaining partials stack < n → remaining partials stack < m →
      renderLevel P partials n stack env st nodes = renderLevel P partials m stack env st nodes := by
  intro n
  induction n with
  | zero => intro m stack env st nodes h; omega
  | succ n ih =>
    intro m stack env st nodes hn hm
    cases m with
    | zero => omega
    | succ m =>
      simp only [renderLevel]
      have hinc : includeStep P partials (fun sk e ns => renderLevel P partials n sk e .data ns) stack =
          includeStep P partials (fun sk e ns => renderLevel P partials m sk e .data ns) stack := by
        funext env' name args
        by_cases hst : stack.contains name = true
        · have hmem : name ∈ stack := by simpa using hst
          simp [includeStep, hmem, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        · have hst' : stack.contains name = false := by simpa using hst
          cases hl : partials.lookup name with
          | none => simp [includeStep, hl]
          | some src =>
            have hlt := remaining_lt partials stack name (lookup_mem_names partials name src hl) hst'
            have hrec : ∀ e b, renderLevel P partials n (name :: stack) e .data b =
                renderLevel P partials m (name :: stack) e .data b :=
              fun e b => ih m (name :: stack) e .data b (by omega) (by omega)
            simp [includeStep, hl, hrec]
      rw [hinc]

/-- 公開入口が与える燃料 `パーシャルの数 + 1` は十分で、これより多くしても結果は変わらない。 -/
theorem renderLevel_entry_fuel_sufficient (P : Policy) (partials : List (String × String)) (m : Nat)
    (hm : partials.length < m) (env : Env) (st : Html) (nodes : List Node) :
    renderLevel P partials (partials.length + 1) [] env st nodes = renderLevel P partials m [] env st nodes := by
  apply renderLevel_fuel_stable
  · unfold remaining
    have := List.length_filter_le (fun n => !([] : List String).contains n) (partials.map Prod.fst)
    simp at this ⊢
    omega
  · unfold remaining
    have := List.length_filter_le (fun n => !([] : List String).contains n) (partials.map Prod.fst)
    simp at this ⊢
    omega

/-! ### §4.2 PATH と include 名の文法との一致 -/

/-- 区間を `c` でつなぐ（`splitOnChar` の逆）。 -/
def joinSep (c : Char) : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: t :: ts => s ++ c :: joinSep c (t :: ts)

theorem splitOnChar_ne_nil (c : Char) (l : List Char) : splitOnChar c l ≠ [] := by
  induction l with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
    unfold splitOnChar
    split
    · simp
    · split <;> simp

theorem splitOnChar_no_sep (c : Char) (s : List Char) (h : c ∉ s) : splitOnChar c s = [s] := by
  induction s with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
    have hx : x ≠ c := fun e => h (by simp [e])
    have := ih (fun hm => h (by simp [hm]))
    simp [splitOnChar, hx, this]

theorem splitOnChar_append_sep (c : Char) (s r : List Char) (h : c ∉ s) :
    splitOnChar c (s ++ c :: r) = s :: splitOnChar c r := by
  induction s with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
    have hx : x ≠ c := fun e => h (by simp [e])
    have := ih (fun hm => h (by simp [hm]))
    simp [splitOnChar, hx, this]

theorem splitOnChar_joinSep (c : Char) :
    ∀ segs : List (List Char), segs ≠ [] → (∀ s ∈ segs, c ∉ s) →
      splitOnChar c (joinSep c segs) = segs
  | [], h, _ => absurd rfl h
  | [s], _, hs => by simpa [joinSep] using splitOnChar_no_sep c s (hs s (by simp))
  | s :: t :: ts, _, hs => by
    have h1 := hs s (by simp)
    have h2 := splitOnChar_joinSep c (t :: ts) (by simp) (fun u hu => hs u (by simp [hu]))
    simp only [joinSep]
    rw [splitOnChar_append_sep c s _ h1, h2]

theorem joinSep_splitOnChar (c : Char) (l : List Char) : joinSep c (splitOnChar c l) = l := by
  induction l with
  | nil => simp [splitOnChar, joinSep]
  | cons x xs ih =>
    unfold splitOnChar
    split
    · rename_i hx
      obtain ⟨a, b, hab⟩ : ∃ a b, splitOnChar c xs = a :: b := by
        cases h : splitOnChar c xs with
        | nil => exact absurd h (splitOnChar_ne_nil c xs)
        | cons a b => exact ⟨a, b, rfl⟩
      rw [hab] at ih ⊢
      simp only [joinSep, ih, List.nil_append]
      simp at hx
      rw [hx]
    · rename_i hx
      cases h : splitOnChar c xs with
      | nil => exact absurd h (splitOnChar_ne_nil c xs)
      | cons h' t =>
        simp only []
        rw [h] at ih
        cases t with
        | nil => simp [joinSep] at ih ⊢; rw [ih]
        | cons u v =>
          simp only [joinSep] at ih ⊢
          rw [← ih]
          simp

theorem dropWhile_head_not (p : Char → Bool) :
    ∀ l : List Char, ∀ y ∈ (l.dropWhile p).head?, p y = false
  | [] => by simp
  | x :: xs => by
    by_cases hx : p x = true
    · simpa [List.dropWhile, hx] using dropWhile_head_not p xs
    · intro y hy
      simp [List.dropWhile, hx] at hy
      subst hy
      simpa using hx

theorem splitOnChar_mem (d : Char) (l : List Char) :
    ∀ seg ∈ splitOnChar d l, ∀ c ∈ seg, c ∈ l ∧ c ≠ d := by
  induction l with
  | nil => intro seg hseg c hc; simp [splitOnChar] at hseg; subst hseg; simp at hc
  | cons x xs ih =>
    intro seg hseg c hc
    unfold splitOnChar at hseg
    split at hseg
    · rename_i hx
      simp at hseg
      rcases hseg with rfl | hseg
      · simp at hc
      · have := ih seg hseg c hc
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · rename_i hx
      have hxd : x ≠ d := by simpa using hx
      cases hres : splitOnChar d xs with
      | nil => exact absurd hres (splitOnChar_ne_nil d xs)
      | cons h t =>
        rw [hres] at hseg ih
        simp at hseg
        rcases hseg with rfl | hseg
        · simp at hc
          rcases hc with rfl | hc
          · exact ⟨by simp, hxd⟩
          · have := ih h (by simp) c hc
            exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
        · have := ih seg (by simp [hseg]) c hc
          exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- PATH の健全性：`path` が成功したとき、入力は `IDENT ("." IDENT)*` と残りに分かれ、
最長一致で、残りの先頭は識別子の文字でも `.` でもない。 -/
theorem path_sound (cs rest : List Char) (p : Path) (h : path cs = some (p, rest)) :
    ∃ segs : List (List Char), segs ≠ [] ∧ cs = joinSep '.' segs ++ rest ∧
      segs.mapM ident = some p ∧
      (∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true) ∧
      (∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '.')) := by
  unfold path at h
  simp only [] at h
  split at h
  · simp at h
  · rename_i hne
    cases hm : (splitOnChar '.' (cs.takeWhile fun c => isIdChar c || c == '.')).mapM ident with
    | none => simp [hm] at h
    | some q =>
      simp [hm] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨splitOnChar '.' (cs.takeWhile fun c => isIdChar c || c == '.'),
        splitOnChar_ne_nil _ _, ?_, hm, ?_, ?_⟩
      · rw [joinSep_splitOnChar]
        exact (List.takeWhile_append_dropWhile).symm
      · intro seg hseg c hc
        have := splitOnChar_mem '.' _ seg hseg c hc
        have hp := mem_takeWhile_prop this.1
        simpa [this.2] using hp
      · intro y hy
        have := dropWhile_head_not (fun c => isIdChar c || c == '.') cs y hy
        simpa using this

theorem mem_joinSep (d : Char) :
    ∀ (segs : List (List Char)) (c : Char), c ∈ joinSep d segs → c = d ∨ ∃ s ∈ segs, c ∈ s
  | [], c, h => by simp [joinSep] at h
  | [s], c, h => Or.inr ⟨s, by simp, by simpa [joinSep] using h⟩
  | s :: t :: ts, c, h => by
    simp only [joinSep, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact Or.inr ⟨s, by simp, h⟩
    · exact Or.inl rfl
    · rcases mem_joinSep d (t :: ts) c h with h | ⟨u, hu, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, by simp [hu], hc⟩

theorem mapM_ident_isSome :
    ∀ (segs : List (List Char)) (p : Path), segs.mapM ident = some p → ∀ s ∈ segs, (ident s).isSome = true
  | [], p, _ => by simp
  | s :: t, p, h => by
    intro u hu
    simp only [List.mapM_cons] at h
    cases hs : ident s with
    | none => simp [hs] at h
    | some a =>
      cases ht : t.mapM ident with
      | none => simp [hs, ht] at h
      | some q =>
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · simp [hs]
        · exact mapM_ident_isSome t q ht u hu

/-- PATH の完全性：識別子の文字だけでできた `IDENT` を `.` でつないだ列に、識別子の文字でも
`.` でもない文字で始まる残りが続けば、`path` は成功して、その識別子の列と残りを返す。 -/
theorem path_complete (segs : List (List Char)) (rest : List Char) (p : Path)
    (hne : segs ≠ []) (hm : segs.mapM ident = some p)
    (hchars : ∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true)
    (hrest : ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '.')) :
    path (joinSep '.' segs ++ rest) = some (p, rest) := by
  have hnodot : ∀ s ∈ segs, '.' ∉ s := by
    intro s hs hd
    have := hchars s hs '.' hd
    simp [isIdChar, isAlpha] at this
  have hrun : ∀ c ∈ joinSep '.' segs, (isIdChar c || c == '.') = true := by
    intro c hc
    rcases mem_joinSep '.' segs c hc with rfl | ⟨s, hs, hcs⟩
    · simp
    · simp [hchars s hs c hcs]
  have hrest' : ∀ y ∈ rest.head?, (isIdChar y || y == '.') = false := by
    intro y hy
    have := hrest y hy
    simpa using this
  have key := takeWhile_dropWhile_append (p := fun c => isIdChar c || c == '.')
    (joinSep '.' segs) rest hrun hrest'
  unfold path
  simp only [key.1, key.2]
  have hnotempty : (joinSep '.' segs).isEmpty = false := by
    have hsome := mapM_ident_isSome segs p hm
    cases segs with
    | nil => exact absurd rfl hne
    | cons s t =>
      cases t with
      | nil =>
        have := hsome s (by simp)
        cases s with
        | nil => simp [ident] at this
        | cons c cs => simp [joinSep]
      | cons u v => simp [joinSep]
  simp [hnotempty, splitOnChar_joinSep '.' segs hne hnodot, hm]

/-- include 名の `splitOnChar` による分解：先頭の `/` のあとに区間が並ぶ。 -/
theorem includeName_split (segs : List (List Char)) (rest : List Char) (hne : segs ≠ [])
    (hchars : ∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true)
    (hrest : ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '/')) :
    (('/' :: joinSep '/' segs ++ rest).takeWhile fun c => isIdChar c || c == '/') =
        '/' :: joinSep '/' segs ∧
    (('/' :: joinSep '/' segs ++ rest).dropWhile fun c => isIdChar c || c == '/') = rest ∧
    splitOnChar '/' ('/' :: joinSep '/' segs) = [] :: segs := by
  have hnoslash : ∀ s ∈ segs, '/' ∉ s := by
    intro s hs hd
    have := hchars s hs '/' hd
    simp [isIdChar, isAlpha] at this
  have hrun : ∀ c ∈ '/' :: joinSep '/' segs, (isIdChar c || c == '/') = true := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · rcases mem_joinSep '/' segs c hc with rfl | ⟨s, hs, hcs⟩
      · simp
      · simp [hchars s hs c hcs]
  have hrest' : ∀ y ∈ rest.head?, (isIdChar y || y == '/') = false := by
    intro y hy
    simpa using hrest y hy
  have key := takeWhile_dropWhile_append (p := fun c => isIdChar c || c == '/')
    ('/' :: joinSep '/' segs) rest hrun hrest'
  refine ⟨?_, ?_, ?_⟩
  · simpa using key.1
  · simpa using key.2
  · simp [splitOnChar, splitOnChar_joinSep '/' segs hne hnoslash]

/-- include 名の完全性：区間（予約語でもよい）を `/` でつないだ名前に、識別子の文字でも `/` でもない文字で
始まる残りが続けば、`includeName` は成功する。 -/
theorem includeName_complete (segs : List (List Char)) (rest : List Char)
    (hne : segs ≠ []) (hseg : ∀ s ∈ segs, (nameSeg s).isSome = true)
    (hchars : ∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true)
    (hrest : ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '/')) :
    includeName ('/' :: joinSep '/' segs ++ rest) =
      some (String.ofList ('/' :: joinSep '/' segs), rest) := by
  obtain ⟨h1, h2, h3⟩ := includeName_split segs rest hne hchars hrest
  unfold includeName
  simp only [h1, h2, h3]
  have : segs.isEmpty = false := by cases segs <;> simp_all
  have hall : segs.all (fun s => (nameSeg s).isSome) = true := by
    simp only [List.all_eq_true]
    exact hseg
  simp [this, hall]

/-- include 名の区間に、`NAME_SEGMENT` でないもの（`_` で始まる名前、空）があれば、`includeName` は失敗する。 -/
theorem includeName_rejects_bad_segment (segs : List (List Char)) (rest : List Char)
    (hne : segs ≠ []) (hchars : ∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true)
    (hrest : ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '/'))
    (hbad : ∃ s ∈ segs, nameSeg s = none) :
    includeName ('/' :: joinSep '/' segs ++ rest) = none := by
  obtain ⟨h1, h2, h3⟩ := includeName_split segs rest hne hchars hrest
  obtain ⟨s, hs, hsn⟩ := hbad
  unfold includeName
  simp only [h1, h2, h3]
  have : segs.all (fun s => (nameSeg s).isSome) = false := by
    simp only [List.all_eq_false]
    exact ⟨s, hs, by simp [hsn]⟩
  simp [this]

/-- 予約語を区間にした include 名も受理される（§4.5.5）。 -/
theorem includeName_accepts_reserved (w : String) (hw : w ∈ reserved) (rest : List Char)
    (hrest : ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '/')) :
    includeName ('/' :: w.toList ++ rest) = some (String.ofList ('/' :: w.toList), rest) := by
  have hchars : ∀ w ∈ reserved, ∀ c ∈ w.toList, isIdChar c = true := by decide
  have hseg : ∀ w ∈ reserved, (nameSeg w.toList).isSome = true := by decide
  have := includeName_complete [w.toList] rest (by simp)
    (by intro s hs; simp at hs; subst hs; exact hseg w hw)
    (by intro s hs; simp at hs; subst hs; exact hchars w hw) hrest
  simpa [joinSep] using this

end Natsuzora
