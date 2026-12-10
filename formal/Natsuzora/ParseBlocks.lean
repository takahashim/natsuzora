import Natsuzora.ParseTag

/-! ブロックの対応：`parse items = some nodes ↔ Derives items nodes`（`spec/formal.md` の段階 6）。

`Derives`（`Grammar.lean`）は `bnf.md` の `TEMPLATE ::= NODE*` を書いた関係で、
`parse`（`Parser.lean`）はスタックを使う構文解析器である。 -/

namespace Natsuzora

/-! ### 文法の側の補題 -/

theorem Derives.append {A B : List Item} {nsA nsB : List Node}
    (hA : Derives A nsA) (hB : Derives B nsB) : Derives (A ++ B) (nsA ++ nsB) := by
  induction hA with
  | nil => simpa using hB
  | text s rest ns _ ih => simpa using Derives.text s (rest ++ B) (ns ++ nsB) ih
  | var inner p m rest ns ht _ ih => simpa using Derives.var inner p m (rest ++ B) (ns ++ nsB) ht ih
  | unsecure inner p rest ns ht _ ih =>
    simpa using Derives.unsecure inner p (rest ++ B) (ns ++ nsB) ht ih
  | «include» inner name args rest ns ht _ ih =>
    simpa using Derives.«include» inner name args (rest ++ B) (ns ++ nsB) ht ih
  | ifBlock oi ci p body rest nb ns ho hb hc _ ihb ihr =>
    simpa [List.append_assoc] using
      Derives.ifBlock oi ci p body (rest ++ B) nb (ns ++ nsB) ho hb hc ihr
  | ifElse oi ei ci p b1 b2 rest n1 n2 ns ho h1 he h2 hc _ ih1 ih2 ihr =>
    simpa [List.append_assoc] using
      Derives.ifElse oi ei ci p b1 b2 (rest ++ B) n1 n2 (ns ++ nsB) ho h1 he h2 hc ihr
  | unlessBlock oi ci p body rest nb ns ho hb hc _ ihb ihr =>
    simpa [List.append_assoc] using
      Derives.unlessBlock oi ci p body (rest ++ B) nb (ns ++ nsB) ho hb hc ihr
  | eachBlock oi ci p name body rest nb ns ho hb hc _ ihb ihr =>
    simpa [List.append_assoc] using
      Derives.eachBlock oi ci p name body (rest ++ B) nb (ns ++ nsB) ho hb hc ihr

/-! ### 構文解析器の側の補題 -/

/-- 節点を、いま開いている最も内側の容器（ブロックの本文、なければトップ）に順に足す。 -/
def PState.addAll (st : PState) (ns : List Node) : PState := ns.foldl PState.add st

theorem PState.addAll_cons (st : PState) (n : Node) (ns : List Node) :
    st.addAll (n :: ns) = (st.add n).addAll ns := rfl

theorem PState.addAll_nil (st : PState) : st.addAll [] = st := rfl

theorem PState.addAll_frame (ns : List Node) :
    ∀ (st : PState) (f : Frame) (fs : List Frame), st.stack = f :: fs →
      (st.addAll ns).stack = { f with cur := ns.reverse ++ f.cur } :: fs ∧
      (st.addAll ns).top = st.top := by
  induction ns with
  | nil =>
    intro st f fs h
    simp [PState.addAll, h]
  | cons n ns ih =>
    intro st f fs h
    have h1 : (st.add n).stack = { f with cur := n :: f.cur } :: fs := by
      simp [PState.add, h]
    have h2 : (st.add n).top = st.top := by simp [PState.add, h]
    obtain ⟨a, b⟩ := ih (st.add n) { f with cur := n :: f.cur } fs h1
    refine ⟨?_, ?_⟩
    · rw [PState.addAll_cons, a]; simp
    · rw [PState.addAll_cons, b, h2]

theorem PState.addAll_top (ns : List Node) :
    ∀ (st : PState), st.stack = [] → st.addAll ns = { st with top := ns.reverse ++ st.top } := by
  induction ns with
  | nil => intro st h; simp [PState.addAll]
  | cons n ns ih =>
    intro st h
    have h1 : (st.add n) = { st with top := n :: st.top } := by simp [PState.add, h]
    have h2 : ({ st with top := n :: st.top } : PState).stack = [] := h
    rw [PState.addAll_cons, h1, ih _ h2]
    simp

theorem PState.ext' (a b : PState) (h1 : a.top = b.top) (h2 : a.stack = b.stack) : a = b := by
  cases a; cases b; simp_all

/-! ### 完全性：文法に合う入力は、解析器が受理して同じ節点の列を作る -/

theorem step_text (st : PState) (s : String) :
    PState.step st (.text s) = some (st.add (.text s)) := rfl

theorem step_tag (st : PState) (inner : List Char) (t : Tag) (h : parseTag inner = some t) :
    PState.step st (.tag inner) = (match t with
      | .var p m => some (st.add (.var p m))
      | .unsecure p => some (st.add (.unsecure p))
      | .include name args => some (st.add (.includeN name args))
      | .ifOpen p => some { st with stack := { kind := .ifK p } :: st.stack }
      | .unlessOpen p => some { st with stack := { kind := .unlessK p } :: st.stack }
      | .eachOpen p name => some { st with stack := { kind := .eachK p name } :: st.stack }
      | .elseTag =>
        match st.stack with
        | { kind := .ifK p, cur := cur, thenPart := none } :: fs =>
          some { st with stack := { kind := .ifK p, cur := [], thenPart := some cur.reverse } :: fs }
        | _ => none
      | .ifClose =>
        match st.stack with
        | f :: fs => match f.kind with
          | .ifK _ => do let n ← f.close; some (PState.add { st with stack := fs } n)
          | _ => none
        | [] => none
      | .unlessClose =>
        match st.stack with
        | { kind := .unlessK p, cur := cur, .. } :: fs =>
          some (PState.add { st with stack := fs } (.unlessN p cur.reverse))
        | _ => none
      | .eachClose =>
        match st.stack with
        | { kind := .eachK p name, cur := cur, .. } :: fs =>
          some (PState.add { st with stack := fs } (.eachN p name cur.reverse))
        | _ => none) := by
  simp only [PState.step, h]
  cases t <;> rfl

theorem derives_run {items : List Item} {ns : List Node} (h : Derives items ns) :
    ∀ st : PState, items.foldlM PState.step st = some (st.addAll ns) := by
  induction h with
  | nil => intro st; rfl
  | text s rest ns _ ih =>
    intro st
    simp only [List.foldlM, step_text, bind, Option.bind]
    exact ih _
  | var inner p m rest ns ht _ ih =>
    intro st
    simp only [List.foldlM, step_tag st inner _ (parseTag_complete ht), bind, Option.bind]
    exact ih _
  | unsecure inner p rest ns ht _ ih =>
    intro st
    simp only [List.foldlM, step_tag st inner _ (parseTag_complete ht), bind, Option.bind]
    exact ih _
  | «include» inner name args rest ns ht _ ih =>
    intro st
    simp only [List.foldlM, step_tag st inner _ (parseTag_complete ht), bind, Option.bind]
    exact ih _
  | ifBlock oi ci p body rest nb ns ho hb hc hr ihb ihr =>
    intro st
    have hopen : PState.step st (.tag oi) =
        some { st with stack := { kind := .ifK p } :: st.stack } := by
      rw [step_tag st oi _ (parseTag_complete ho)]
    simp only [List.foldlM, hopen, bind, Option.bind]
    rw [List.foldlM_append, ihb]
    simp only [bind, Option.bind]
    obtain ⟨hS, hT⟩ := PState.addAll_frame nb { st with stack := { kind := .ifK p } :: st.stack }
      { kind := .ifK p } st.stack rfl
    simp only [List.foldlM, step_tag _ ci _ (parseTag_complete hc), hS, Frame.close, bind,
      Option.bind, List.append_nil, List.reverse_reverse]
    have hst : ({ (({ st with stack := { kind := .ifK p } :: st.stack } : PState).addAll nb) with
        stack := st.stack } : PState) = st :=
      PState.ext' _ _ (by simpa using hT) rfl
    rw [hst]
    exact ihr _
  | ifElse oi ei ci p b1 b2 rest n1 n2 ns ho h1 he h2 hc hr ih1 ih2 ihr =>
    intro st
    have hopen : PState.step st (.tag oi) =
        some { st with stack := { kind := .ifK p } :: st.stack } := by
      rw [step_tag st oi _ (parseTag_complete ho)]
    simp only [List.foldlM, hopen, bind, Option.bind]
    rw [List.foldlM_append, ih1]
    simp only [bind, Option.bind]
    obtain ⟨hS1, hT1⟩ := PState.addAll_frame n1 { st with stack := { kind := .ifK p } :: st.stack }
      { kind := .ifK p } st.stack rfl
    generalize ({ st with stack := { kind := .ifK p } :: st.stack } : PState).addAll n1 = S1 at hS1 hT1
    simp only [List.foldlM, step_tag _ ei _ (parseTag_complete he), hS1, bind, Option.bind,
      List.append_nil, List.reverse_reverse]
    rw [List.foldlM_append, ih2]
    simp only [bind, Option.bind]
    obtain ⟨hS2, hT2⟩ := PState.addAll_frame n2
      { S1 with stack := { kind := .ifK p, cur := [], thenPart := some n1 } :: st.stack }
      { kind := .ifK p, cur := [], thenPart := some n1 } st.stack rfl
    generalize ({ S1 with stack := { kind := .ifK p, cur := [], thenPart := some n1 } ::
      st.stack } : PState).addAll n2 = S2 at hS2 hT2
    simp only [List.foldlM, step_tag _ ci _ (parseTag_complete hc), hS2, Frame.close, bind,
      Option.bind, List.append_nil, List.reverse_reverse]
    have hst : ({ S2 with stack := st.stack } : PState) = st :=
      PState.ext' _ _ (by simp [hT2, hT1]) rfl
    rw [hst]
    exact ihr _
  | unlessBlock oi ci p body rest nb ns ho hb hc hr ihb ihr =>
    intro st
    have hopen : PState.step st (.tag oi) =
        some { st with stack := { kind := .unlessK p } :: st.stack } := by
      rw [step_tag st oi _ (parseTag_complete ho)]
    simp only [List.foldlM, hopen, bind, Option.bind]
    rw [List.foldlM_append, ihb]
    simp only [bind, Option.bind]
    obtain ⟨hS, hT⟩ := PState.addAll_frame nb
      { st with stack := { kind := .unlessK p } :: st.stack } { kind := .unlessK p } st.stack rfl
    generalize ({ st with stack := { kind := .unlessK p } :: st.stack } : PState).addAll nb = S
      at hS hT
    simp only [List.foldlM, step_tag _ ci _ (parseTag_complete hc), hS, bind, Option.bind,
      List.append_nil, List.reverse_reverse]
    have hst : ({ S with stack := st.stack } : PState) = st := PState.ext' _ _ (by simpa using hT) rfl
    rw [hst]
    exact ihr _
  | eachBlock oi ci p name body rest nb ns ho hb hc hr ihb ihr =>
    intro st
    have hopen : PState.step st (.tag oi) =
        some { st with stack := { kind := .eachK p name } :: st.stack } := by
      rw [step_tag st oi _ (parseTag_complete ho)]
    simp only [List.foldlM, hopen, bind, Option.bind]
    rw [List.foldlM_append, ihb]
    simp only [bind, Option.bind]
    obtain ⟨hS, hT⟩ := PState.addAll_frame nb
      { st with stack := { kind := .eachK p name } :: st.stack } { kind := .eachK p name } st.stack rfl
    generalize ({ st with stack := { kind := .eachK p name } :: st.stack } : PState).addAll nb = S
      at hS hT
    simp only [List.foldlM, step_tag _ ci _ (parseTag_complete hc), hS, bind, Option.bind,
      List.append_nil, List.reverse_reverse]
    have hst : ({ S with stack := st.stack } : PState) = st := PState.ext' _ _ (by simpa using hT) rfl
    rw [hst]
    exact ihr _

/-- 文法に合う項目の列を、解析器は受理して、同じ節点の列を返す。 -/
theorem parse_of_derives {items : List Item} {ns : List Node} (h : Derives items ns) :
    parse items = some ns := by
  have := derives_run h {}
  have hs : ({} : PState).stack = [] := rfl
  rw [PState.addAll_top ns {} hs] at this
  simp only [parse, this, bind, Option.bind]
  simp

/-! ### 健全性：解析器が受理した入力は、文法に合う

解析器の状態（節点の列とスタック）が、読み終えた項目 `P` の何を表すかを、`Inv` で定める。
`P` は、外側から順に、(閉じた節点の列) ++ 開きタグ ++ (その本文の途中) の形に分かれる。 -/

def openTag : FKind → Tag
  | .ifK p => .ifOpen p
  | .unlessK p => .unlessOpen p
  | .eachK p name => .eachOpen p name

def Inv : List Item → List Node → List Frame → Prop
  | P, top, [] => Derives P top.reverse
  | P, top, f :: fs =>
    ∃ (P0 : List Item) (inner : List Char) (B : List Item),
      P = P0 ++ Item.tag inner :: B ∧ TagGram inner (openTag f.kind) ∧ Inv P0 top fs ∧
      (match f.kind, f.thenPart with
        | _, none => Derives B f.cur.reverse
        | .ifK _, some t => ∃ (B1 : List Item) (ei : List Char) (B2 : List Item),
            B = B1 ++ Item.tag ei :: B2 ∧ Derives B1 t ∧ TagGram ei .elseTag ∧
            Derives B2 f.cur.reverse
        | _, some _ => False)

/-- 閉じた節点 1 つ分の項目 `X` を足しても、不変条件は保たれる。 -/
theorem Inv_add (P X : List Item) (n : Node) (hX : Derives X [n]) (st : PState)
    (h : Inv P st.top st.stack) : Inv (P ++ X) (st.add n).top (st.add n).stack := by
  obtain ⟨top, stack⟩ := st
  cases stack with
  | nil =>
    simp only [PState.add, Inv] at h ⊢
    simpa using Derives.append h hX
  | cons f fs =>
    simp only [PState.add, Inv] at h ⊢
    obtain ⟨P0, inner, B, hP, hg, hinv, hb⟩ := h
    refine ⟨P0, inner, B ++ X, by rw [hP]; simp, hg, hinv, ?_⟩
    obtain ⟨k, cur, tp⟩ := f
    cases tp with
    | none =>
      simpa using Derives.append hb hX
    | some t =>
      cases k with
      | ifK p =>
        obtain ⟨B1, ei, B2, hB, h1, he, h2⟩ := hb
        refine ⟨B1, ei, B2 ++ X, by rw [hB]; simp, h1, he, ?_⟩
        simpa using Derives.append h2 hX
      | unlessK p => exact hb.elim
      | eachK p name => exact hb.elim

theorem Inv_step (P : List Item) (st st1 : PState) (item : Item)
    (h : Inv P st.top st.stack) (hs : PState.step st item = some st1) :
    Inv (P ++ [item]) st1.top st1.stack := by
  cases item with
  | text s =>
    rw [step_text] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    exact Inv_add P [Item.text s] (.text s) (Derives.text s [] [] Derives.nil) st h
  | tag inner =>
    cases hp : parseTag inner with
    | none => simp [PState.step, hp] at hs
    | some t =>
      have hg := parseTag_sound hp
      rw [step_tag st inner t hp] at hs
      cases t with
      | var p m =>
        simp only [Option.some.injEq] at hs
        subst hs
        exact Inv_add P [Item.tag inner] (.var p m)
          (Derives.var inner p m [] [] hg Derives.nil) st h
      | unsecure p =>
        simp only [Option.some.injEq] at hs
        subst hs
        exact Inv_add P [Item.tag inner] (.unsecure p)
          (Derives.unsecure inner p [] [] hg Derives.nil) st h
      | «include» name args =>
        simp only [Option.some.injEq] at hs
        subst hs
        exact Inv_add P [Item.tag inner] (.includeN name args)
          (Derives.«include» inner name args [] [] hg Derives.nil) st h
      | ifOpen p =>
        simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨P, inner, [], rfl, hg, h, Derives.nil⟩
      | unlessOpen p =>
        simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨P, inner, [], rfl, hg, h, Derives.nil⟩
      | eachOpen p name =>
        simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨P, inner, [], rfl, hg, h, Derives.nil⟩
      | elseTag =>
        obtain ⟨top, stack⟩ := st
        cases stack with
        | nil => simp at hs
        | cons f fs =>
          obtain ⟨k, cur, tp⟩ := f
          cases k with
          | ifK p =>
            cases tp with
            | none =>
              simp only [Option.some.injEq] at hs
              subst hs
              obtain ⟨P0, oi, B, hP, hgo, hinv, hb⟩ := h
              refine ⟨P0, oi, B ++ [Item.tag inner], by rw [hP]; simp, hgo, hinv, ?_⟩
              exact ⟨B, inner, [], by simp, hb, hg, Derives.nil⟩
            | some t => simp at hs
          | unlessK p => simp at hs
          | eachK p name => simp at hs
      | ifClose =>
        obtain ⟨top, stack⟩ := st
        cases stack with
        | nil => simp at hs
        | cons f fs =>
          obtain ⟨k, cur, tp⟩ := f
          cases k with
          | ifK p =>
            obtain ⟨P0, oi, B, hP, hgo, hinv, hb⟩ := h
            cases tp with
            | none =>
              simp only [Frame.close, bind, Option.bind, Option.some.injEq] at hs
              subst hs
              have hX : Derives (Item.tag oi :: (B ++ [Item.tag inner])) [Node.ifN p cur.reverse none] := by
                simpa using Derives.ifBlock oi inner p B [] cur.reverse [] hgo hb hg Derives.nil
              have := Inv_add P0 _ _ hX ({ top := top, stack := fs } : PState) hinv
              rw [hP]
              simpa using this
            | some t =>
              obtain ⟨B1, ei, B2, hB, h1, he, h2⟩ := hb
              simp only [Frame.close, bind, Option.bind, Option.some.injEq] at hs
              subst hs
              have hX : Derives (Item.tag oi :: (B1 ++ Item.tag ei :: (B2 ++ [Item.tag inner])))
                  [Node.ifN p t (some cur.reverse)] := by
                simpa using Derives.ifElse oi ei inner p B1 B2 [] t cur.reverse [] hgo h1 he h2 hg
                  Derives.nil
              have := Inv_add P0 _ _ hX ({ top := top, stack := fs } : PState) hinv
              rw [hP, hB]
              simpa using this
          | unlessK p => simp at hs
          | eachK p name => simp at hs
      | unlessClose =>
        obtain ⟨top, stack⟩ := st
        cases stack with
        | nil => simp at hs
        | cons f fs =>
          obtain ⟨k, cur, tp⟩ := f
          cases k with
          | unlessK p =>
            obtain ⟨P0, oi, B, hP, hgo, hinv, hb⟩ := h
            cases tp with
            | none =>
              simp only [Option.some.injEq] at hs
              subst hs
              have hX : Derives (Item.tag oi :: (B ++ [Item.tag inner])) [Node.unlessN p cur.reverse] := by
                simpa using Derives.unlessBlock oi inner p B [] cur.reverse [] hgo hb hg Derives.nil
              have := Inv_add P0 _ _ hX ({ top := top, stack := fs } : PState) hinv
              rw [hP]
              simpa using this
            | some t => exact hb.elim
          | ifK p => simp at hs
          | eachK p name => simp at hs
      | eachClose =>
        obtain ⟨top, stack⟩ := st
        cases stack with
        | nil => simp at hs
        | cons f fs =>
          obtain ⟨k, cur, tp⟩ := f
          cases k with
          | eachK p name =>
            obtain ⟨P0, oi, B, hP, hgo, hinv, hb⟩ := h
            cases tp with
            | none =>
              simp only [Option.some.injEq] at hs
              subst hs
              have hX : Derives (Item.tag oi :: (B ++ [Item.tag inner]))
                  [Node.eachN p name cur.reverse] := by
                simpa using Derives.eachBlock oi inner p name B [] cur.reverse [] hgo hb hg
                  Derives.nil
              have := Inv_add P0 _ _ hX ({ top := top, stack := fs } : PState) hinv
              rw [hP]
              simpa using this
            | some t => exact hb.elim
          | ifK p => simp at hs
          | unlessK p => simp at hs

theorem foldlM_inv : ∀ (items P : List Item) (st st' : PState),
    Inv P st.top st.stack → items.foldlM PState.step st = some st' →
    Inv (P ++ items) st'.top st'.stack
  | [], P, st, st', h, hs => by
    simp only [List.foldlM, pure, Option.some.injEq] at hs
    subst hs
    simpa using h
  | x :: xs, P, st, st', h, hs => by
    simp only [List.foldlM, bind, Option.bind] at hs
    cases h1 : PState.step st x with
    | none => rw [h1] at hs; simp at hs
    | some st1 =>
      rw [h1] at hs
      have := foldlM_inv xs (P ++ [x]) st1 st' (Inv_step P st st1 x h h1) hs
      simpa using this

/-- 解析器が受理した項目の列は、文法に合い、解析器が返した節点の列がその導出である。 -/
theorem derives_of_parse {items : List Item} {ns : List Node} (h : parse items = some ns) :
    Derives items ns := by
  unfold parse at h
  cases hs : items.foldlM PState.step {} with
  | none => rw [hs] at h; simp at h
  | some st =>
    rw [hs] at h
    simp only [bind, Option.bind] at h
    by_cases he : st.stack.isEmpty = true
    · simp only [he, ite_true, Option.some.injEq] at h
      subst h
      have hinv := foldlM_inv items [] {} st (by simp [Inv]; exact Derives.nil) hs
      have hst : st.stack = [] := List.isEmpty_iff.mp he
      rw [hst] at hinv
      simpa [Inv] using hinv
    · simp [he] at h

/-- 構文解析器は、`bnf.md` の文法（`Derives`）に合う項目の列だけを、その節点の列として受理する。 -/
theorem parse_iff (items : List Item) (ns : List Node) :
    parse items = some ns ↔ Derives items ns :=
  ⟨derives_of_parse, parse_of_derives⟩

/-- 文法は曖昧でない：同じ項目の列に、異なる節点の列は対応しない。 -/
theorem Derives.unique {items : List Item} {a b : List Node}
    (ha : Derives items a) (hb : Derives items b) : a = b := by
  have h1 := parse_of_derives ha
  have h2 := parse_of_derives hb
  rw [h1] at h2
  exact Option.some.inj h2

end Natsuzora
