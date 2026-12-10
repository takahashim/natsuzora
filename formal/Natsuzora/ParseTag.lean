import Natsuzora.Grammar
import Natsuzora.Proofs

/-! 構文解析器と文法の一致（`spec/formal.md` の段階 6）。

タグの内側の文字列について、`parseTag inner = some t ↔ TagGram inner t` を示す。
`TagGram`（`Grammar.lean`）が `bnf.md` の規則である。 -/

namespace Natsuzora

/-! ### 空白 -/

theorem wsOpt_split (l : List Char) :
    ∃ w, l = w ++ wsOpt l ∧ IsWsOpt w ∧ ∀ y ∈ (wsOpt l).head?, isWs y = false := by
  refine ⟨l.takeWhile isWs, (List.takeWhile_append_dropWhile).symm, ?_, dropWhile_head_not isWs l⟩
  intro c hc
  exact mem_takeWhile_prop hc

theorem wsOpt_of (w r : List Char) (hw : IsWsOpt w) (hr : ∀ y ∈ r.head?, isWs y = false) :
    wsOpt (w ++ r) = r :=
  (takeWhile_dropWhile_append (p := isWs) w r hw hr).2

theorem wsOpt_eq_nil_iff (l : List Char) : wsOpt l = [] ↔ IsWsOpt l := by
  constructor
  · intro h
    obtain ⟨w, hl, hw, _⟩ := wsOpt_split l
    rw [h, List.append_nil] at hl
    rw [hl]; exact hw
  · intro h
    simpa using wsOpt_of l [] h (by simp)

theorem wsPlus_sound (l r : List Char) (h : wsPlus l = some r) :
    ∃ w, IsWsPlus w ∧ l = w ++ r ∧ ∀ y ∈ r.head?, isWs y = false := by
  cases l with
  | nil => simp [wsPlus] at h
  | cons c t =>
    simp only [wsPlus] at h
    split at h
    · rename_i hc
      simp at h
      subst h
      obtain ⟨w, hl, hw, hh⟩ := wsOpt_split t
      refine ⟨c :: w, ⟨by simp, ?_⟩, ?_, hh⟩
      · intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact hc
        · exact hw x hx
      · simp only [List.cons_append]
        rw [← hl]
    · simp at h

theorem wsPlus_complete (w r : List Char) (hw : IsWsPlus w) (hr : ∀ y ∈ r.head?, isWs y = false) :
    wsPlus (w ++ r) = some r := by
  obtain ⟨hne, hall⟩ := hw
  cases w with
  | nil => exact absurd rfl hne
  | cons c t =>
    simp only [List.cons_append, wsPlus]
    have hc : isWs c = true := hall c (by simp)
    simp [hc]
    exact wsOpt_of t r (fun x hx => hall x (by simp [hx])) hr

/-! ### 識別子と語 -/

theorem word_complete (w r : List Char) (hw : ∀ c ∈ w, isIdChar c = true)
    (hr : ∀ y ∈ r.head?, isIdChar y = false) : word (w ++ r) = (w, r) := by
  have := takeWhile_dropWhile_append (p := isIdChar) w r hw hr
  simp [word, this.1, this.2]

theorem word_sound (l run rest : List Char) (h : word l = (run, rest)) :
    l = run ++ rest ∧ (∀ c ∈ run, isIdChar c = true) ∧ ∀ y ∈ rest.head?, isIdChar y = false := by
  simp only [word, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(List.takeWhile_append_dropWhile).symm, fun c hc => mem_takeWhile_prop hc,
    dropWhile_head_not isIdChar l⟩

theorem ident_sound (w : List Char) (s : String) (hall : ∀ c ∈ w, isIdChar c = true)
    (h : ident w = some s) : IsIdent w ∧ s = String.ofList w := by
  cases w with
  | nil => simp [ident] at h
  | cons c t =>
    simp only [ident] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      simp at hc
      refine ⟨⟨⟨c, t, rfl, hc.1, fun x hx => hall x (by simp [hx])⟩, ?_⟩, h.symm⟩
      simpa using hc.2
    · simp at h

theorem ident_complete (w : List Char) (h : IsIdent w) : ident w = some (String.ofList w) := by
  obtain ⟨⟨c, t, rfl, hc, _⟩, hr⟩ := h
  simp [ident, hc]
  simpa using hr

theorem nameSeg_sound (w : List Char) (s : String) (hall : ∀ c ∈ w, isIdChar c = true)
    (h : nameSeg w = some s) : IsNameSeg w ∧ s = String.ofList w := by
  cases w with
  | nil => simp [nameSeg] at h
  | cons c t =>
    simp only [nameSeg] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      exact ⟨⟨c, t, rfl, hc, fun x hx => hall x (by simp [hx])⟩, h.symm⟩
    · simp at h

theorem nameSeg_complete (w : List Char) (h : IsNameSeg w) : (nameSeg w).isSome = true := by
  obtain ⟨c, t, rfl, hc, _⟩ := h
  simp [nameSeg, hc]

/-! ### PATH と名前 -/

theorem mapM_ident_of_isIdent :
    ∀ segs : List (List Char), (∀ s ∈ segs, IsIdent s) →
      segs.mapM ident = some (segs.map String.ofList)
  | [], _ => by simp
  | s :: t, h => by
    have h1 := ident_complete s (h s (by simp))
    have h2 := mapM_ident_of_isIdent t (fun u hu => h u (by simp [hu]))
    simp [List.mapM_cons, h1, h2]

theorem mapM_ident_cons {s : List Char} {t : List (List Char)} {p : Path} :
    (s :: t).mapM ident = some p ↔
      ∃ a q, ident s = some a ∧ t.mapM ident = some q ∧ p = a :: q := by
  rw [List.mapM_cons]
  cases hs : ident s with
  | none => simp
  | some a =>
    cases ht : t.mapM ident with
    | none => simp
    | some q => simp [eq_comm]

theorem pathGram_segs {pc : List Char} {p : Path} (h : PathGram pc p) :
    ∃ segs : List (List Char), segs ≠ [] ∧ pc = joinSep '.' segs ∧ segs.mapM ident = some p ∧
      ∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true := by
  induction h with
  | one s hs =>
    refine ⟨[s], by simp, by simp [joinSep], ?_, ?_⟩
    · simpa using mapM_ident_of_isIdent [s] (by simpa using hs)
    · intro u hu c hc
      simp at hu; subst hu
      obtain ⟨⟨a, r, rfl, ha, hr⟩, _⟩ := hs
      simp at hc
      rcases hc with rfl | hc
      · simp [isIdChar, ha]
      · exact hr c hc
  | cons s r p hs _ ih =>
    obtain ⟨segs, hne, hpc, hm, hch⟩ := ih
    refine ⟨s :: segs, by simp, ?_, ?_, ?_⟩
    · cases segs with
      | nil => exact absurd rfl hne
      | cons u v => simp [joinSep, hpc]
    · simp [List.mapM_cons, ident_complete s hs, hm]
    · intro u hu c hc
      simp at hu
      rcases hu with rfl | hu
      · obtain ⟨⟨a, r, rfl, ha, hr⟩, _⟩ := hs
        simp at hc
        rcases hc with rfl | hc
        · simp [isIdChar, ha]
        · exact hr c hc
      · exact hch u hu c hc

theorem pathGram_of_segs :
    ∀ (segs : List (List Char)) (p : Path), segs ≠ [] → segs.mapM ident = some p →
      (∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true) → PathGram (joinSep '.' segs) p
  | [], _, h, _, _ => absurd rfl h
  | [s], p, _, hm, hch => by
    obtain ⟨a, q, hs, ht, rfl⟩ := mapM_ident_cons.mp hm
    have hq : q = [] := by simpa using ht
    subst hq
    obtain ⟨hid, rfl⟩ := ident_sound s a (hch s (by simp)) hs
    simpa [joinSep] using PathGram.one s hid
  | s :: u :: v, p, _, hm, hch => by
    obtain ⟨a, q, hs, ht, rfl⟩ := mapM_ident_cons.mp hm
    obtain ⟨hid, rfl⟩ := ident_sound s a (hch s (by simp)) hs
    have := pathGram_of_segs (u :: v) q (by simp) ht (fun x hx => hch x (by simp [hx]))
    simpa [joinSep] using PathGram.cons s _ q hid this

theorem path_sound' (cs rest : List Char) (p : Path) (h : path cs = some (p, rest)) :
    ∃ pc, cs = pc ++ rest ∧ PathGram pc p ∧ ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '.') := by
  obtain ⟨segs, hne, hcs, hm, hch, hrest⟩ := path_sound cs rest p h
  exact ⟨joinSep '.' segs, hcs, pathGram_of_segs segs p hne hm hch, hrest⟩

theorem path_complete' (pc rest : List Char) (p : Path) (h : PathGram pc p)
    (hrest : ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '.')) :
    path (pc ++ rest) = some (p, rest) := by
  obtain ⟨segs, hne, rfl, hm, hch⟩ := pathGram_segs h
  exact path_complete segs rest p hne hm hch hrest

theorem nameGram_segs {nc : List Char} (h : NameGram nc) :
    ∃ segs : List (List Char), segs ≠ [] ∧ nc = '/' :: joinSep '/' segs ∧
      (∀ s ∈ segs, IsNameSeg s) ∧ ∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true := by
  have hch : ∀ s, IsNameSeg s → ∀ c ∈ s, isIdChar c = true := by
    intro s hs c hc
    obtain ⟨a, r, rfl, ha, hr⟩ := hs
    simp at hc
    rcases hc with rfl | hc
    · simp [isIdChar, ha]
    · exact hr c hc
  induction h with
  | one s hs =>
    exact ⟨[s], by simp, by simp [joinSep], by simpa using hs, by simpa using hch s hs⟩
  | cons s r hs _ ih =>
    obtain ⟨segs, hne, hr, hid, hc⟩ := ih
    refine ⟨s :: segs, by simp, ?_, ?_, ?_⟩
    · cases segs with
      | nil => exact absurd rfl hne
      | cons u v =>
        subst hr
        simp [joinSep]
    · intro u hu
      simp at hu
      rcases hu with rfl | hu
      · exact hs
      · exact hid u hu
    · intro u hu
      simp at hu
      rcases hu with rfl | hu
      · exact hch u hs
      · exact hc u hu

theorem nameGram_of_segs :
    ∀ segs : List (List Char), segs ≠ [] → (∀ s ∈ segs, IsNameSeg s) →
      NameGram ('/' :: joinSep '/' segs)
  | [], h, _ => absurd rfl h
  | [s], _, hid => by simpa [joinSep] using NameGram.one s (hid s (by simp))
  | s :: u :: v, _, hid => by
    have := NameGram.cons s ('/' :: joinSep '/' (u :: v)) (hid s (by simp))
      (nameGram_of_segs (u :: v) (by simp) (fun x hx => hid x (by simp [hx])))
    simpa [joinSep] using this

theorem includeName_sound' (cs rest : List Char) (n : String) (h : includeName cs = some (n, rest)) :
    ∃ nc, cs = nc ++ rest ∧ NameGram nc ∧ n = String.ofList nc ∧
      ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '/') := by
  unfold includeName at h
  simp only [] at h
  split at h
  · rename_i segs hsp
    by_cases hc : (segs.isEmpty || !segs.all fun s => (nameSeg s).isSome) = true
    · simp [hc] at h
    · simp only [hc] at h
      obtain ⟨rfl, rfl⟩ := h
      have hc' : segs.isEmpty = false ∧ (segs.all fun s => (nameSeg s).isSome) = true := by
        revert hc
        cases h1 : segs.isEmpty <;> cases h2 : (segs.all fun s => (nameSeg s).isSome) <;> simp
      have hne : segs ≠ [] := by
        intro e; subst e; simp at hc'
      obtain ⟨run, hrun⟩ : ∃ run, run = cs.takeWhile (fun c => isIdChar c || c == '/') := ⟨_, rfl⟩
      rw [← hrun] at hsp ⊢
      have hchars : ∀ s ∈ segs, ∀ c ∈ s, isIdChar c = true := by
        intro s hs c hc
        have hmem : s ∈ splitOnChar '/' run := by rw [hsp]; simp [hs]
        have := splitOnChar_mem '/' run s hmem c hc
        have hp := mem_takeWhile_prop (hrun ▸ this.1)
        simpa [this.2] using hp
      have hidents : ∀ s ∈ segs, IsNameSeg s := by
        intro s hs
        have hsome := (List.all_eq_true.mp hc'.2) s hs
        cases hid : nameSeg s with
        | none => simp [hid] at hsome
        | some a => exact (nameSeg_sound s a (hchars s hs) hid).1
      have hrunj : run = '/' :: joinSep '/' segs := by
        have := joinSep_splitOnChar '/' run
        rw [hsp] at this
        rw [← this]
        cases segs with
        | nil => exact absurd rfl hne
        | cons u v => simp [joinSep]
      refine ⟨run, ?_, ?_, rfl, ?_⟩
      · rw [hrun]; exact (List.takeWhile_append_dropWhile).symm
      · rw [hrunj]; exact nameGram_of_segs segs hne hidents
      · intro y hy
        have := dropWhile_head_not (fun c => isIdChar c || c == '/') cs y hy
        simpa using this
  · simp at h

theorem includeName_complete' (nc rest : List Char) (h : NameGram nc)
    (hrest : ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '/')) :
    includeName (nc ++ rest) = some (String.ofList nc, rest) := by
  obtain ⟨segs, hne, rfl, hid, hch⟩ := nameGram_segs h
  exact includeName_complete segs rest hne (fun s hs => nameSeg_complete s (hid s hs)) hch hrest

/-! ### include の引数 -/

theorem includeArg_sound (r rest : List Char) (kv : String × Path)
    (h : includeArg r = some (kv, rest)) :
    ∃ a, r = a ++ rest ∧ ArgGram a kv ∧ ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '.') := by
  unfold includeArg at h
  cases hw : word r with
  | mk k r1 =>
    rw [hw] at h
    simp only [] at h
    cases hid : ident k with
    | none => simp [hid] at h
    | some key =>
      rw [hid] at h
      simp only [bind, Option.bind] at h
      obtain ⟨hr, hkc, _⟩ := word_sound r k r1 hw
      obtain ⟨hid', rfl⟩ := ident_sound k key hkc hid
      obtain ⟨w1, hr1, hw1, _⟩ := wsOpt_split r1
      cases hws : wsOpt r1 with
      | nil => rw [hws] at h; simp at h
      | cons e r2 =>
        rw [hws] at h
        by_cases he : e = '='
        · subst he
          try simp only [] at h
          obtain ⟨w2, hr2, hw2, _⟩ := wsOpt_split r2
          cases hp : path (wsOpt r2) with
          | none => simp [hp] at h
          | some pr =>
            obtain ⟨p, r4⟩ := pr
            rw [hp] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨pc, hcs, hpg, hrest⟩ := path_sound' _ _ _ hp
            refine ⟨k ++ w1 ++ '=' :: (w2 ++ pc), ?_, ?_, hrest⟩
            · have h2 : r2 = w2 ++ (pc ++ r4) := by
                calc r2 = w2 ++ wsOpt r2 := hr2
                  _ = w2 ++ (pc ++ r4) := by rw [hcs]
              have h1 : r1 = w1 ++ '=' :: r2 := by
                calc r1 = w1 ++ wsOpt r1 := hr1
                  _ = w1 ++ '=' :: r2 := by rw [hws]
              rw [hr, h1, h2]
              simp
            · exact ArgGram.mk k w1 w2 pc p hid' hw1 hw2 hpg
        · simp [he] at h

theorem alpha_not_ws (c : Char) (h : isAlpha c = true) : isWs c = false := by
  cases hw : isWs c with
  | false => rfl
  | true =>
    have : c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' := by
      simpa [isWs, or_assoc] using hw
    rcases this with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)

theorem alpha_not_dot (c : Char) (h : isAlpha c = true) : c ≠ '.' := by
  rintro rfl; revert h; decide

theorem alpha_isIdChar (c : Char) (h : isAlpha c = true) : isIdChar c = true := by
  simp [isIdChar, h]

theorem pathGram_head {pc : List Char} {p : Path} (h : PathGram pc p) :
    ∃ c t, pc = c :: t ∧ isAlpha c = true := by
  cases h with
  | one s hs => obtain ⟨⟨c, r, rfl, hc, _⟩, _⟩ := hs; exact ⟨c, r, rfl, hc⟩
  | cons s r p hs _ => obtain ⟨⟨c, t, rfl, hc, _⟩, _⟩ := hs; exact ⟨c, t ++ '.' :: r, rfl, hc⟩

theorem includeArg_complete (a rest : List Char) (kv : String × Path) (h : ArgGram a kv)
    (hrest : ∀ y ∈ rest.head?, ¬(isIdChar y = true ∨ y = '.')) :
    includeArg (a ++ rest) = some (kv, rest) := by
  cases h with
  | mk k w1 w2 pc p hk hw1 hw2 hp =>
    obtain ⟨c, t, rfl, hc⟩ := pathGram_head hp
    have hkc : ∀ x ∈ k, isIdChar x = true := by
      obtain ⟨⟨a, r, rfl, ha, hr⟩, _⟩ := hk
      intro x hx
      simp at hx
      rcases hx with rfl | hx
      · exact alpha_isIdChar _ ha
      · exact hr x hx
    have hnotid : ∀ y ∈ (w1 ++ '=' :: (w2 ++ c :: t) ++ rest).head?, isIdChar y = false := by
      intro y hy
      cases w1 with
      | nil => simp at hy; subst hy; decide
      | cons e w1' =>
        simp at hy; subst hy
        have : isWs e = true := hw1 _ (by simp)
        have h4 : e = ' ' ∨ e = '\t' ∨ e = '\r' ∨ e = '\n' := by
          simpa [isWs, or_assoc] using this
        rcases h4 with rfl | rfl | rfl | rfl <;> decide
    have e1 : k ++ w1 ++ '=' :: (w2 ++ c :: t) ++ rest = k ++ (w1 ++ '=' :: (w2 ++ c :: t) ++ rest) := by
      simp
    unfold includeArg
    rw [e1, word_complete k _ hkc hnotid]
    simp only [bind, Option.bind, ident_complete k hk]
    have e2 : w1 ++ '=' :: (w2 ++ c :: t) ++ rest = w1 ++ ('=' :: (w2 ++ c :: t ++ rest)) := by simp
    rw [e2, wsOpt_of w1 _ hw1 (by intro y hy; simp at hy; subst hy; decide)]
    simp only []
    have e3 : w2 ++ c :: t ++ rest = w2 ++ (c :: t ++ rest) := by simp
    rw [e3, wsOpt_of w2 _ hw2 (by simpa using alpha_not_ws c hc), path_complete' _ _ p hp hrest]

theorem length_dropWhile_le' (p : Char → Bool) :
    ∀ l : List Char, (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | x :: xs => by
    by_cases hx : p x = true
    · have := length_dropWhile_le' p xs
      simp [List.dropWhile, hx]; omega
    · simp [List.dropWhile, hx]

theorem includeArgs_sound : ∀ (n : Nat) (r : List Char) (args : List (String × Path))
    (rest : List Char), r.length < n → includeArgs n r = some (args, rest) →
    ∃ a, r = a ++ rest ∧ ArgsGram a args ∧
      (IsWsOpt rest ∨ ∀ y ∈ rest.head?, isWs y = false) := by
  intro n
  induction n with
  | zero => intro r args rest h; omega
  | succ n ih =>
    intro r args rest hlen h
    unfold includeArgs at h
    cases r with
    | nil =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, ArgsGram.nil, Or.inl (by simp [IsWsOpt])⟩
    | cons c t =>
      by_cases hc : isWs c = true
      · simp only [hc, Bool.not_true, ite_false, Bool.false_eq_true] at h
        by_cases hem : (wsOpt (c :: t)).isEmpty = true
        · simp only [hem, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨[], by simp, ArgsGram.nil, Or.inl ?_⟩
          exact (wsOpt_eq_nil_iff _).mp (List.isEmpty_iff.mp hem)
        · simp only [hem, ite_false, Bool.false_eq_true] at h
          cases harg : includeArg (wsOpt (c :: t)) with
          | none => simp [harg] at h
          | some kr =>
            obtain ⟨kv, r5⟩ := kr
            rw [harg] at h
            simp only [bind, Option.bind] at h
            cases hrec : includeArgs n r5 with
            | none => simp [hrec] at h
            | some ar =>
              obtain ⟨args', rest'⟩ := ar
              rw [hrec] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨a1, hr5, hag, _⟩ := includeArg_sound _ _ _ harg
              obtain ⟨w, hw, hwo, hwh⟩ := wsOpt_split (c :: t)
              have hwne : w ≠ [] := by
                rintro rfl
                have h1 : wsOpt (c :: t) = c :: t := by simpa using hw.symm
                have := hwh c (by simp [h1])
                rw [hc] at this
                exact absurd this (by decide)
              have hlen5 : r5.length < n := by
                have hwe : wsOpt (c :: t) = wsOpt t := by simp [wsOpt, List.dropWhile, hc]
                have h1 : (wsOpt t).length ≤ t.length := length_dropWhile_le' isWs t
                have h2 : r5.length ≤ (wsOpt (c :: t)).length := by
                  rw [hr5]; simp
                simp at hlen
                rw [hwe] at h2
                omega
              obtain ⟨a2, hr6, hag2, hend⟩ := ih r5 args' rest' hlen5 hrec
              refine ⟨w ++ a1 ++ a2, ?_, ?_, hend⟩
              · calc c :: t = w ++ wsOpt (c :: t) := hw
                  _ = w ++ (a1 ++ r5) := by rw [← hr5]
                  _ = w ++ (a1 ++ (a2 ++ rest')) := by rw [← hr6]
                  _ = w ++ a1 ++ a2 ++ rest' := by simp
              · exact ArgsGram.cons w a1 a2 kv args' ⟨hwne, hwo⟩ hag hag2
      · have hc' : isWs c = false := by simpa using hc
        simp [hc'] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], by simp, ArgsGram.nil, Or.inr (by simp [hc'])⟩

theorem ws_not_idChar_or_dot (c : Char) (h : isWs c = true) : ¬(isIdChar c = true ∨ c = '.') := by
  have : c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' := by simpa [isWs, or_assoc] using h
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem argsGram_head {a : List Char} {args : List (String × Path)} (h : ArgsGram a args)
    (r : List Char) (hr : IsWsOpt r) : ∀ y ∈ (a ++ r).head?, isWs y = true := by
  cases h with
  | nil =>
    intro y hy
    cases r with
    | nil => simp at hy
    | cons e r' => simp at hy; subst hy; exact hr _ (by simp)
  | cons w a1 r2 kv kvs hw _ _ =>
    obtain ⟨hne, hwo⟩ := hw
    intro y hy
    cases w with
    | nil => exact absurd rfl hne
    | cons e w' =>
      simp at hy; subst hy
      exact hwo _ (by simp)

theorem argGram_ne_nil {a : List Char} {kv : String × Path} (h : ArgGram a kv) : a ≠ [] := by
  cases h with
  | mk k w1 w2 pc p hk _ _ _ =>
    obtain ⟨⟨c, t, rfl, _⟩, _⟩ := hk
    simp

theorem argGram_head_alpha {a : List Char} {kv : String × Path} (h : ArgGram a kv) :
    ∃ c t, a = c :: t ∧ isAlpha c = true := by
  cases h with
  | mk k w1 w2 pc p hk _ _ _ =>
    obtain ⟨⟨c, t, rfl, hc, _⟩, _⟩ := hk
    exact ⟨c, t ++ w1 ++ '=' :: (w2 ++ pc), by simp, hc⟩

theorem includeArgs_complete {a : List Char} {args : List (String × Path)} (h : ArgsGram a args) :
    ∀ (n : Nat) (r : List Char), IsWsOpt r → (a ++ r).length < n →
      includeArgs n (a ++ r) = some (args, r) := by
  induction h with
  | nil =>
    intro n r hr hlen
    cases n with
    | zero => omega
    | succ n =>
      cases r with
      | nil => simp [includeArgs]
      | cons c t =>
        have hc : isWs c = true := hr c (by simp)
        have hem : wsOpt (c :: t) = [] := (wsOpt_eq_nil_iff _).mpr hr
        simp [includeArgs, hc, hem]
  | cons w a1 r2 kv kvs hw hag hr2 ih =>
    intro n r hr hlen
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨hne, hwo⟩ := hw
      have hhead := argsGram_head hr2 r hr
      obtain ⟨c, w', rfl⟩ : ∃ c w', w = c :: w' := by
        cases w with
        | nil => exact absurd rfl hne
        | cons c w' => exact ⟨c, w', rfl⟩
      have hc : isWs c = true := hwo c (by simp)
      obtain ⟨c1, t1, ha1, hal⟩ := argGram_head_alpha hag
      have hrest : ∀ y ∈ (r2 ++ r).head?, ¬(isIdChar y = true ∨ y = '.') := by
        intro y hy
        exact ws_not_idChar_or_dot y (hhead y hy)
      have hw0 : wsOpt (c :: (w' ++ (a1 ++ (r2 ++ r)))) = a1 ++ (r2 ++ r) := by
        have := wsOpt_of (c :: w') (a1 ++ (r2 ++ r)) hwo (by
          intro y hy; rw [ha1] at hy; simp at hy; subst hy; exact alpha_not_ws _ hal)
        simpa using this
      have hlen' : (r2 ++ r).length < n := by
        simp at hlen ⊢; omega
      have hrec := ih n r hr (by simpa using hlen')
      have hne1 : (a1 ++ (r2 ++ r)).isEmpty = false := by
        rw [ha1]; simp
      have e : (c :: w') ++ a1 ++ r2 ++ r = c :: (w' ++ (a1 ++ (r2 ++ r))) := by simp
      rw [e]
      simp only [includeArgs, hc, Bool.not_true, ite_false, Bool.false_eq_true, hw0, hne1]
      rw [includeArg_complete a1 (r2 ++ r) kv hag hrest]
      simp only [bind, Option.bind, hrec]

/-! ### タグの部品 -/

theorem ws_not_idChar_or_slash (c : Char) (h : isWs c = true) : ¬(isIdChar c = true ∨ c = '/') := by
  have : c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' := by simpa [isWs, or_assoc] using h
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem ws_not_idChar (c : Char) (h : isWs c = true) : isIdChar c = false := by
  have := ws_not_idChar_or_slash c h
  cases hc : isIdChar c with
  | false => rfl
  | true => exact absurd (Or.inl hc) this

theorem spacedPath_sound (r : List Char) (p : Path) (h : spacedPath r = some p) :
    ∃ w1 pc w2, r = w1 ++ pc ++ w2 ∧ IsWsPlus w1 ∧ PathGram pc p ∧ IsWsOpt w2 := by
  unfold spacedPath at h
  cases h1 : wsPlus r with
  | none => simp [h1] at h
  | some r1 =>
    rw [h1] at h
    simp only [bind, Option.bind] at h
    cases h2 : path r1 with
    | none => simp [h2] at h
    | some pr =>
      obtain ⟨p', r2⟩ := pr
      rw [h2] at h
      simp only [] at h
      by_cases he : (wsOpt r2).isEmpty = true
      · simp only [he, ite_true, Option.some.injEq] at h
        subst h
        obtain ⟨w1, hw1, hr, _⟩ := wsPlus_sound r r1 h1
        obtain ⟨pc, hr1, hpg, _⟩ := path_sound' r1 r2 p' h2
        refine ⟨w1, pc, r2, ?_, hw1, hpg, (wsOpt_eq_nil_iff _).mp (List.isEmpty_iff.mp he)⟩
        rw [hr, hr1]; simp
      · simp [he] at h

theorem spacedPath_complete (w1 pc w2 : List Char) (p : Path) (hw1 : IsWsPlus w1)
    (hp : PathGram pc p) (hw2 : IsWsOpt w2) : spacedPath (w1 ++ pc ++ w2) = some p := by
  obtain ⟨c, t, rfl, hc⟩ := pathGram_head hp
  unfold spacedPath
  have e : w1 ++ c :: t ++ w2 = w1 ++ (c :: t ++ w2) := by simp
  rw [e, wsPlus_complete w1 _ hw1 (by intro y hy; simp at hy; subst hy; exact alpha_not_ws _ hc)]
  simp only [bind, Option.bind]
  rw [path_complete' (c :: t) w2 p hp (by
    intro y hy
    cases w2 with
    | nil => simp at hy
    | cons e w2' => simp at hy; subst hy; exact ws_not_idChar_or_dot _ (hw2 _ (by simp)))]
  simp only []
  have : wsOpt w2 = [] := (wsOpt_eq_nil_iff _).mpr hw2
  simp [this]

theorem eachTail_sound (r : List Char) (p : Path) (name : String) (h : eachTail r = some (p, name)) :
    ∃ w2 pc w3 w4 ic w5, r = w2 ++ pc ++ w3 ++ "as".toList ++ w4 ++ ic ++ w5 ∧ IsWsPlus w2 ∧
      PathGram pc p ∧ IsWsPlus w3 ∧ IsWsPlus w4 ∧ IsIdent ic ∧ IsWsOpt w5 ∧ name = String.ofList ic := by
  unfold eachTail at h
  cases h1 : wsPlus r with
  | none => simp [h1] at h
  | some r1 =>
    rw [h1] at h; simp only [bind, Option.bind] at h
    cases h2 : path r1 with
    | none => simp [h2] at h
    | some pr =>
      obtain ⟨p', r2⟩ := pr
      rw [h2] at h; simp only [] at h
      cases h3 : wsPlus r2 with
      | none => simp [h3] at h
      | some r3 =>
        rw [h3] at h; simp only [] at h
        cases h4 : word r3 with
        | mk as_ r4 =>
          rw [h4] at h; simp only [] at h
          by_cases has : as_ = "as".toList
          · rw [ite_eq_left has] at h
            cases h5 : wsPlus r4 with
            | none => simp [h5] at h
            | some r5 =>
              rw [h5] at h; simp only [] at h
              cases h6 : word r5 with
              | mk nm r6 =>
                rw [h6] at h; simp only [] at h
                cases h7 : ident nm with
                | none => simp [h7] at h
                | some nm' =>
                  rw [h7] at h; simp only [] at h
                  by_cases he : (wsOpt r6).isEmpty = true
                  · simp only [he, ite_true, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    obtain ⟨w2, hw2, hr, _⟩ := wsPlus_sound r r1 h1
                    obtain ⟨pc, hr1, hpg, _⟩ := path_sound' r1 r2 p' h2
                    obtain ⟨w3, hw3, hr2, _⟩ := wsPlus_sound r2 r3 h3
                    obtain ⟨hr3, _, _⟩ := word_sound r3 as_ r4 h4
                    obtain ⟨w4, hw4, hr4, _⟩ := wsPlus_sound r4 r5 h5
                    obtain ⟨hr5, hnm, _⟩ := word_sound r5 nm r6 h6
                    obtain ⟨hid, rfl⟩ := ident_sound nm nm' hnm h7
                    refine ⟨w2, pc, w3, w4, nm, r6, ?_, hw2, hpg, hw3, hw4, hid,
                      (wsOpt_eq_nil_iff _).mp (List.isEmpty_iff.mp he), rfl⟩
                    rw [hr, hr1, hr2, hr3, has, hr4, hr5]
                    simp
                  · simp [he] at h
          · rw [ite_eq_right has] at h; simp at h

theorem isIdent_chars {s : List Char} (h : IsIdent s) : ∀ c ∈ s, isIdChar c = true := by
  obtain ⟨⟨a, r, rfl, ha, hr⟩, _⟩ := h
  intro c hc
  simp at hc
  rcases hc with rfl | hc
  · exact alpha_isIdChar _ ha
  · exact hr c hc

theorem isIdent_head {s : List Char} (h : IsIdent s) : ∃ c t, s = c :: t ∧ isAlpha c = true := by
  obtain ⟨⟨a, r, rfl, ha, hr⟩, _⟩ := h
  exact ⟨a, r, rfl, ha⟩

/-- 空白だけの列で始まる列の先頭は、空白（識別子の文字でも `.`、`/` でもない）。 -/
theorem wsOpt_head_ws (w r : List Char) (hw : IsWsOpt w) (hr : ∀ y ∈ r.head?, isWs y = true) :
    ∀ y ∈ (w ++ r).head?, isWs y = true := by
  intro y hy
  cases w with
  | nil => exact hr y hy
  | cons e w' => simp at hy; subst hy; exact hw _ (by simp)

theorem head_ws_not_idChar {l : List Char} (h : ∀ y ∈ l.head?, isWs y = true) :
    ∀ y ∈ l.head?, isIdChar y = false := fun y hy => ws_not_idChar y (h y hy)

theorem wsPlus_head {w : List Char} (h : IsWsPlus w) (r : List Char) :
    ∀ y ∈ (w ++ r).head?, isWs y = true := by
  obtain ⟨hne, hall⟩ := h
  cases w with
  | nil => exact absurd rfl hne
  | cons e w' => intro y hy; simp at hy; subst hy; exact hall _ (by simp)

theorem eachTail_complete (w2 pc w3 w4 ic w5 : List Char) (p : Path)
    (h2 : IsWsPlus w2) (hp : PathGram pc p) (h3 : IsWsPlus w3) (h4 : IsWsPlus w4)
    (hi : IsIdent ic) (h5 : IsWsOpt w5) :
    eachTail (w2 ++ pc ++ w3 ++ "as".toList ++ w4 ++ ic ++ w5) = some (p, String.ofList ic) := by
  obtain ⟨c, t, rfl, hc⟩ := pathGram_head hp
  obtain ⟨c2, t2, rfl, hc2⟩ := isIdent_head hi
  have e : w2 ++ c :: t ++ w3 ++ "as".toList ++ w4 ++ c2 :: t2 ++ w5 =
      w2 ++ (c :: t ++ (w3 ++ ("as".toList ++ (w4 ++ (c2 :: t2 ++ w5))))) := by simp
  unfold eachTail
  rw [e, wsPlus_complete w2 _ h2 (by intro y hy; simp at hy; subst hy; exact alpha_not_ws _ hc)]
  simp only [bind, Option.bind]
  rw [path_complete' (c :: t) _ p hp (fun y hy => ws_not_idChar_or_dot y (wsPlus_head h3 _ y hy))]
  simp only []
  rw [wsPlus_complete w3 _ h3 (by intro y hy; simp at hy; subst hy; decide)]
  simp only []
  rw [word_complete "as".toList _ (by decide) (head_ws_not_idChar (wsPlus_head h4 _))]
  simp only []
  rw [ite_eq_left trivial, wsPlus_complete w4 _ h4 (by intro y hy; simp at hy; subst hy; exact alpha_not_ws _ hc2)]
  simp only []
  rw [word_complete (c2 :: t2) w5 (isIdent_chars hi) (by
    intro y hy; cases w5 with
    | nil => simp at hy
    | cons e w' => simp at hy; subst hy; exact ws_not_idChar _ (h5 _ (by simp)))]
  simp only []
  rw [ident_complete _ hi]
  simp only []
  have : wsOpt w5 = [] := (wsOpt_eq_nil_iff _).mpr h5
  simp [this]

theorem includeTail_sound (r : List Char) (t : Tag) (h : includeTail r = some t) :
    ∃ w1 nc ac w2 args, t = .include (String.ofList nc) args ∧ r = w1 ++ nc ++ ac ++ w2 ∧
      IsWsPlus w1 ∧ NameGram nc ∧ ArgsGram ac args ∧ (args.map Prod.fst).Nodup ∧ IsWsOpt w2 := by
  unfold includeTail at h
  cases h1 : wsPlus r with
  | none => simp [h1] at h
  | some r1 =>
    rw [h1] at h; simp only [bind, Option.bind] at h
    cases h2 : includeName r1 with
    | none => simp [h2] at h
    | some nr =>
      obtain ⟨name, r2⟩ := nr
      rw [h2] at h; simp only [] at h
      cases h3 : includeArgs (r2.length + 1) r2 with
      | none => simp [h3] at h
      | some ar =>
        obtain ⟨args, r3⟩ := ar
        rw [h3] at h; simp only [] at h
        by_cases he : (!(wsOpt r3).isEmpty) = true
        · simp [he] at h
        · have he' : (wsOpt r3).isEmpty = true := by simpa using he
          by_cases hn : (!(args.map Prod.fst).Nodup) = true
          · simp [he, hn] at h
          · have hn' : (args.map Prod.fst).Nodup := by simpa using hn
            simp only [he, hn, ite_false, Bool.false_eq_true, Option.some.injEq] at h
            subst h
            obtain ⟨w1, hw1, hr, _⟩ := wsPlus_sound r r1 h1
            obtain ⟨nc, hr1, hng, rfl, _⟩ := includeName_sound' r1 r2 name h2
            obtain ⟨ac, hr2, hag, _⟩ := includeArgs_sound (r2.length + 1) r2 args r3 (by omega) h3
            have hw2 : IsWsOpt r3 := (wsOpt_eq_nil_iff _).mp (List.isEmpty_iff.mp he')
            refine ⟨w1, nc, ac, r3, args, rfl, ?_, hw1, hng, hag, hn', hw2⟩
            rw [hr, hr1, hr2]; simp

theorem includeTail_complete (w1 nc ac w2 : List Char) (args : List (String × Path))
    (hw1 : IsWsPlus w1) (hn : NameGram nc) (ha : ArgsGram ac args)
    (hnd : (args.map Prod.fst).Nodup) (hw2 : IsWsOpt w2) :
    includeTail (w1 ++ nc ++ ac ++ w2) = some (.include (String.ofList nc) args) := by
  have hhead := argsGram_head ha w2 hw2
  obtain ⟨segs, hne, hnc, hid, hch⟩ := nameGram_segs hn
  have e : w1 ++ nc ++ ac ++ w2 = w1 ++ (nc ++ (ac ++ w2)) := by simp
  unfold includeTail
  rw [e, wsPlus_complete w1 _ hw1 (by
    intro y hy
    rw [hnc] at hy; simp at hy; subst hy; decide)]
  simp only [bind, Option.bind]
  rw [includeName_complete' nc _ hn (fun y hy => ws_not_idChar_or_slash y (hhead y hy))]
  simp only []
  rw [includeArgs_complete ha ((ac ++ w2).length + 1) w2 hw2 (by omega)]
  simp only []
  have : wsOpt w2 = [] := (wsOpt_eq_nil_iff _).mpr hw2
  simp [this, hnd]

theorem modSplit_other (c : Char) (r : List Char) (hq : c ≠ '?') (hb : c ≠ '!') :
    modSplit (c :: r) = (.none, c :: r) := by
  unfold modSplit
  split
  · rename_i t heq; exact absurd (List.cons.inj heq).1 hq
  · rename_i t heq; exact absurd (List.cons.inj heq).1 hb
  · rfl

theorem varTag_sound (inner : List Char) (t : Tag) (h : varTag inner = some t) :
    ∃ w1 pc mc w2 p m, t = .var p m ∧ inner = w1 ++ pc ++ mc ++ w2 ∧ IsWsOpt w1 ∧
      PathGram pc p ∧ ModGram mc m ∧ IsWsOpt w2 := by
  unfold varTag at h
  cases h1 : path (wsOpt inner) with
  | none => simp [h1] at h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    rw [h1] at h; simp only [bind, Option.bind] at h
    obtain ⟨w1, hinner, hw1, _⟩ := wsOpt_split inner
    obtain ⟨pc, hr1, hpg, _⟩ := path_sound' _ _ _ h1
    have hin : inner = w1 ++ pc ++ r := by rw [hinner, hr1]; simp
    have fin : ∀ (mc rest : List Char) (m : Modifier), ModGram mc m → r = mc ++ rest →
        modSplit r = (m, rest) → (wsOpt rest).isEmpty = true →
        ∃ w1 pc mc w2 p m, t = .var p m ∧ inner = w1 ++ pc ++ mc ++ w2 ∧ IsWsOpt w1 ∧
          PathGram pc p ∧ ModGram mc m ∧ IsWsOpt w2 := by
      intro mc rest m hm hr hms he
      rw [hms] at h
      simp only [he, ite_true, Option.some.injEq] at h
      refine ⟨w1, pc, mc, rest, p, m, h.symm, ?_, hw1, hpg, hm, ?_⟩
      · rw [hin, hr]; simp
      · exact (wsOpt_eq_nil_iff _).mp (List.isEmpty_iff.mp he)
    cases r with
    | nil =>
      refine fin [] [] .none ModGram.none rfl rfl ?_
      have := h
      simp [modSplit] at this
      simp [wsOpt]
    | cons c r' =>
      by_cases hq : c = '?'
      · subst hq
        have hms : modSplit ('?' :: r') = (.nullable, r') := rfl
        rw [hms] at h
        by_cases he : (wsOpt r').isEmpty = true
        · exact fin ['?'] r' .nullable ModGram.nullable rfl hms he
        · simp [he] at h
      · by_cases hb : c = '!'
        · subst hb
          have hms : modSplit ('!' :: r') = (.required, r') := rfl
          rw [hms] at h
          by_cases he : (wsOpt r').isEmpty = true
          · exact fin ['!'] r' .required ModGram.required rfl hms he
          · simp [he] at h
        · have hms := modSplit_other c r' hq hb
          rw [hms] at h
          by_cases he : (wsOpt (c :: r')).isEmpty = true
          · exact fin [] (c :: r') .none ModGram.none (by simp) hms he
          · simp [he] at h

theorem varTag_complete (w1 pc mc w2 : List Char) (p : Path) (m : Modifier)
    (h1 : IsWsOpt w1) (hp : PathGram pc p) (hm : ModGram mc m) (h2 : IsWsOpt w2) :
    varTag (w1 ++ pc ++ mc ++ w2) = some (.var p m) := by
  obtain ⟨c, t, rfl, hc⟩ := pathGram_head hp
  have eq1 : w1 ++ c :: t ++ mc ++ w2 = w1 ++ (c :: t ++ (mc ++ w2)) := by simp
  have hms : modSplit (mc ++ w2) = (m, w2) := by
    cases hm with
    | none =>
      cases w2 with
      | nil => rfl
      | cons e w' =>
        have he := h2 e (by simp)
        have h3 : e ≠ '?' := by rintro rfl; exact absurd he (by decide)
        have h4 : e ≠ '!' := by rintro rfl; exact absurd he (by decide)
        simpa using modSplit_other e w' h3 h4
    | nullable => rfl
    | required => rfl
  have hrest : ∀ y ∈ (mc ++ w2).head?, ¬(isIdChar y = true ∨ y = '.') := by
    intro y hy
    cases hm with
    | none =>
      cases w2 with
      | nil => simp at hy
      | cons e w' => simp at hy; subst hy; exact ws_not_idChar_or_dot _ (h2 _ (by simp))
    | nullable => simp at hy; subst hy; decide
    | required => simp at hy; subst hy; decide
  unfold varTag
  rw [eq1, wsOpt_of w1 _ h1 (by intro y hy; simp at hy; subst hy; exact alpha_not_ws _ hc),
    path_complete' (c :: t) _ p hp hrest]
  simp only [bind, Option.bind]
  rw [hms]
  have : wsOpt w2 = [] := (wsOpt_eq_nil_iff _).mpr h2
  simp [this]

/-! ### タグ全体 -/

theorem parseTag_other (c : Char) (r : List Char) (h1 : c ≠ '#') (h2 : c ≠ '/') (h3 : c ≠ '!') :
    parseTag (c :: r) = varTag (c :: r) := by
  unfold parseTag
  split
  · rename_i t heq; exact absurd (List.cons.inj heq).1 h1
  · rename_i t heq; exact absurd (List.cons.inj heq).1 h2
  · rename_i t heq; exact absurd (List.cons.inj heq).1 h3
  · rfl

theorem kwSplit_complete (w1 kw rest : List Char) (hw1 : IsWsOpt w1) (hkne : kw ≠ [])
    (hkw : ∀ c ∈ kw, isIdChar c = true) (hk0 : ∀ y ∈ kw.head?, isWs y = false)
    (hr : ∀ y ∈ rest.head?, isIdChar y = false) :
    word (wsOpt (w1 ++ (kw ++ rest))) = (kw, rest) := by
  rw [wsOpt_of w1 _ hw1 (by
    intro y hy
    cases kw with
    | nil => exact absurd rfl hkne
    | cons k ks => simp at hy; subst hy; exact hk0 _ (by simp))]
  exact word_complete kw rest hkw hr

theorem kwSplit_sound (r w rest : List Char) (h : word (wsOpt r) = (w, rest)) :
    ∃ w1, r = w1 ++ (w ++ rest) ∧ IsWsOpt w1 ∧ (∀ c ∈ w, isIdChar c = true) ∧
      ∀ y ∈ rest.head?, isIdChar y = false := by
  obtain ⟨w1, hr, hw1, _⟩ := wsOpt_split r
  obtain ⟨hw, hch, hh⟩ := word_sound _ _ _ h
  exact ⟨w1, by rw [hr, hw], hw1, hch, hh⟩

theorem parseTag_bang (r : List Char) : parseTag ('!' :: r) =
    (if (word r).1 = "unsecure".toList then (spacedPath (word r).2).map Tag.unsecure
     else if (word r).1 = "include".toList then includeTail (word r).2
     else none) := rfl

theorem parseTag_hash (r : List Char) : parseTag ('#' :: r) =
    (if (word (wsOpt r)).1 = "if".toList then (spacedPath (word (wsOpt r)).2).map Tag.ifOpen
     else if (word (wsOpt r)).1 = "unless".toList then (spacedPath (word (wsOpt r)).2).map Tag.unlessOpen
     else if (word (wsOpt r)).1 = "else".toList then
       (if (wsOpt (word (wsOpt r)).2).isEmpty then some Tag.elseTag else none)
     else if (word (wsOpt r)).1 = "each".toList then
       (eachTail (word (wsOpt r)).2).map fun (p, name) => Tag.eachOpen p name
     else none) := rfl

theorem parseTag_slash (r : List Char) : parseTag ('/' :: r) =
    (if !(wsOpt (word (wsOpt r)).2).isEmpty then none
     else if (word (wsOpt r)).1 = "if".toList then some Tag.ifClose
     else if (word (wsOpt r)).1 = "unless".toList then some Tag.unlessClose
     else if (word (wsOpt r)).1 = "each".toList then some Tag.eachClose
     else none) := rfl

theorem parseTag_complete {inner : List Char} {t : Tag} (h : TagGram inner t) :
    parseTag inner = some t := by
  cases h with
  | var w1 pc mc w2 p m h1 hp hm h2 =>
    have hv := varTag_complete w1 pc mc w2 p m h1 hp hm h2
    obtain ⟨c, t', hpc, hc⟩ := pathGram_head hp
    cases w1 with
    | nil =>
      subst hpc
      have : ∃ r, (([] : List Char) ++ c :: t' ++ mc ++ w2) = c :: r := ⟨t' ++ mc ++ w2, by simp⟩
      obtain ⟨r, hr⟩ := this
      rw [hr] at hv ⊢
      rw [parseTag_other c r ?_ ?_ ?_]
      · exact hv
      all_goals (rintro rfl; revert hc; decide)
    | cons e w1' =>
      have : ∃ r, (e :: w1' ++ pc ++ mc ++ w2) = e :: r := ⟨w1' ++ pc ++ mc ++ w2, by simp⟩
      obtain ⟨r, hr⟩ := this
      have he : isWs e = true := h1 e (by simp)
      have hne : e = ' ' ∨ e = '\t' ∨ e = '\r' ∨ e = '\n' := by simpa [isWs, or_assoc] using he
      rw [hr] at hv ⊢
      rw [parseTag_other e r ?_ ?_ ?_]
      · exact hv
      all_goals (rcases hne with rfl | rfl | rfl | rfl <;> decide)
  | unsecure w1 pc w2 p h1 hp h2 =>
    have e : '!' :: "unsecure".toList ++ w1 ++ pc ++ w2 =
        '!' :: ("unsecure".toList ++ (w1 ++ pc ++ w2)) := by simp
    rw [e, parseTag_bang]
    have hw := word_complete "unsecure".toList (w1 ++ pc ++ w2) (by decide) (by
      intro y hy
      rw [List.append_assoc] at hy
      exact ws_not_idChar _ (wsPlus_head h1 _ y hy))
    rw [hw]
    dsimp only
    rw [ite_eq_left rfl, spacedPath_complete w1 pc w2 p h1 hp h2]
    rfl
  | ifOpen w1 w2 pc w3 p h1 h2 hp h3 =>
    have e : '#' :: w1 ++ "if".toList ++ w2 ++ pc ++ w3 =
        '#' :: (w1 ++ ("if".toList ++ (w2 ++ pc ++ w3))) := by simp
    rw [e, parseTag_hash]
    have hw := kwSplit_complete w1 "if".toList (w2 ++ pc ++ w3) h1 (by decide) (by decide)
      (by decide) (by
        intro y hy
        rw [List.append_assoc] at hy
        exact ws_not_idChar _ (wsPlus_head h2 _ y hy))
    rw [hw]
    dsimp only
    rw [ite_eq_left rfl, spacedPath_complete w2 pc w3 p h2 hp h3]
    rfl
  | elseTag w1 w2 h1 h2 =>
    have e : '#' :: w1 ++ "else".toList ++ w2 = '#' :: (w1 ++ ("else".toList ++ w2)) := by simp
    rw [e, parseTag_hash]
    have hw := kwSplit_complete w1 "else".toList w2 h1 (by decide) (by decide) (by decide) (by
      intro y hy
      cases w2 with
      | nil => simp at hy
      | cons x w' => simp at hy; subst hy; exact ws_not_idChar _ (h2 _ (by simp)))
    rw [hw]
    have : wsOpt w2 = [] := (wsOpt_eq_nil_iff _).mpr h2
    simp [this]
  | ifClose w1 w2 h1 h2 =>
    have e : '/' :: w1 ++ "if".toList ++ w2 = '/' :: (w1 ++ ("if".toList ++ w2)) := by simp
    rw [e, parseTag_slash]
    have hw := kwSplit_complete w1 "if".toList w2 h1 (by decide) (by decide) (by decide) (by
      intro y hy
      cases w2 with
      | nil => simp at hy
      | cons x w' => simp at hy; subst hy; exact ws_not_idChar _ (h2 _ (by simp)))
    rw [hw]
    have : wsOpt w2 = [] := (wsOpt_eq_nil_iff _).mpr h2
    simp [this]
  | unlessOpen w1 w2 pc w3 p h1 h2 hp h3 =>
    have e : '#' :: w1 ++ "unless".toList ++ w2 ++ pc ++ w3 =
        '#' :: (w1 ++ ("unless".toList ++ (w2 ++ pc ++ w3))) := by simp
    rw [e, parseTag_hash]
    have hw := kwSplit_complete w1 "unless".toList (w2 ++ pc ++ w3) h1 (by decide) (by decide)
      (by decide) (by
        intro y hy
        rw [List.append_assoc] at hy
        exact ws_not_idChar _ (wsPlus_head h2 _ y hy))
    rw [hw]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left rfl, spacedPath_complete w2 pc w3 p h2 hp h3]
    rfl
  | unlessClose w1 w2 h1 h2 =>
    have e : '/' :: w1 ++ "unless".toList ++ w2 = '/' :: (w1 ++ ("unless".toList ++ w2)) := by simp
    rw [e, parseTag_slash]
    have hw := kwSplit_complete w1 "unless".toList w2 h1 (by decide) (by decide) (by decide) (by
      intro y hy
      cases w2 with
      | nil => simp at hy
      | cons x w' => simp at hy; subst hy; exact ws_not_idChar _ (h2 _ (by simp)))
    rw [hw]
    have : wsOpt w2 = [] := (wsOpt_eq_nil_iff _).mpr h2
    simp [this]
  | eachOpen w1 w2 pc w3 w4 ic w5 p h1 h2 hp h3 h4 hi h5 =>
    have e : '#' :: w1 ++ "each".toList ++ w2 ++ pc ++ w3 ++ "as".toList ++ w4 ++ ic ++ w5 =
        '#' :: (w1 ++ ("each".toList ++ (w2 ++ pc ++ w3 ++ "as".toList ++ w4 ++ ic ++ w5))) := by simp
    rw [e, parseTag_hash]
    have hw := kwSplit_complete w1 "each".toList (w2 ++ pc ++ w3 ++ "as".toList ++ w4 ++ ic ++ w5)
      h1 (by decide) (by decide) (by decide) (by
        intro y hy
        obtain ⟨c, t, rfl, _⟩ := pathGram_head hp
        simp only [List.append_assoc] at hy
        exact ws_not_idChar _ (wsPlus_head h2 _ y hy))
    rw [hw]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
      eachTail_complete w2 pc w3 w4 ic w5 p h2 hp h3 h4 hi h5]
    rfl
  | eachClose w1 w2 h1 h2 =>
    have e : '/' :: w1 ++ "each".toList ++ w2 = '/' :: (w1 ++ ("each".toList ++ w2)) := by simp
    rw [e, parseTag_slash]
    have hw := kwSplit_complete w1 "each".toList w2 h1 (by decide) (by decide) (by decide) (by
      intro y hy
      cases w2 with
      | nil => simp at hy
      | cons x w' => simp at hy; subst hy; exact ws_not_idChar _ (h2 _ (by simp)))
    rw [hw]
    have : wsOpt w2 = [] := (wsOpt_eq_nil_iff _).mpr h2
    simp [this]
  | «include» w1 nc ac w2 args h1 hn ha hnd h2 =>
    have e : '!' :: "include".toList ++ w1 ++ nc ++ ac ++ w2 =
        '!' :: ("include".toList ++ (w1 ++ nc ++ ac ++ w2)) := by simp
    rw [e, parseTag_bang]
    have hw := word_complete "include".toList (w1 ++ nc ++ ac ++ w2) (by decide) (by
      intro y hy
      simp only [List.append_assoc] at hy
      exact ws_not_idChar _ (wsPlus_head h1 _ y hy))
    rw [hw]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left rfl, includeTail_complete w1 nc ac w2 args h1 hn ha hnd h2]

theorem parseTag_sound {inner : List Char} {t : Tag} (h : parseTag inner = some t) :
    TagGram inner t := by
  cases inner with
  | nil => simp [parseTag, varTag, path, wsOpt] at h
  | cons c r =>
    by_cases h1 : c = '#'
    · subst h1
      rw [parseTag_hash] at h
      cases hw : word (wsOpt r) with
      | mk w r' =>
        rw [hw] at h
        dsimp only at h
        obtain ⟨w1, hr, hw1, _, _⟩ := kwSplit_sound r w r' hw
        by_cases k1 : w = "if".toList
        · rw [ite_eq_left k1] at h
          cases hs : spacedPath r' with
          | none => simp [hs] at h
          | some p =>
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨w2, pc, w3, hr', hw2, hp, hw3⟩ := spacedPath_sound r' p hs
            have : '#' :: r = '#' :: w1 ++ "if".toList ++ w2 ++ pc ++ w3 := by
              rw [hr, k1, hr']; simp
            rw [this]
            exact TagGram.ifOpen w1 w2 pc w3 p hw1 hw2 hp hw3
        · rw [ite_eq_right k1] at h
          by_cases k2 : w = "unless".toList
          · rw [ite_eq_left k2] at h
            cases hs : spacedPath r' with
            | none => simp [hs] at h
            | some p =>
              rw [hs] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨w2, pc, w3, hr', hw2, hp, hw3⟩ := spacedPath_sound r' p hs
              have : '#' :: r = '#' :: w1 ++ "unless".toList ++ w2 ++ pc ++ w3 := by
                rw [hr, k2, hr']; simp
              rw [this]
              exact TagGram.unlessOpen w1 w2 pc w3 p hw1 hw2 hp hw3
          · rw [ite_eq_right k2] at h
            by_cases k3 : w = "else".toList
            · rw [ite_eq_left k3] at h
              by_cases he : (wsOpt r').isEmpty = true
              · simp only [he, ite_true, Option.some.injEq] at h
                subst h
                have hw2 : IsWsOpt r' := (wsOpt_eq_nil_iff _).mp (List.isEmpty_iff.mp he)
                have : '#' :: r = '#' :: w1 ++ "else".toList ++ r' := by
                  rw [hr, k3]; simp
                rw [this]
                exact TagGram.elseTag w1 r' hw1 hw2
              · simp [he] at h
            · rw [ite_eq_right k3] at h
              by_cases k4 : w = "each".toList
              · rw [ite_eq_left k4] at h
                cases hs : eachTail r' with
                | none => simp [hs] at h
                | some pn =>
                  obtain ⟨p, name⟩ := pn
                  rw [hs] at h
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  obtain ⟨w2, pc, w3, w4, ic, w5, hr', hw2, hp, hw3, hw4, hid, hw5, rfl⟩ :=
                    eachTail_sound r' p name hs
                  have : '#' :: r = '#' :: w1 ++ "each".toList ++ w2 ++ pc ++ w3 ++ "as".toList ++
                      w4 ++ ic ++ w5 := by
                    rw [hr, k4, hr']; simp
                  rw [this]
                  exact TagGram.eachOpen w1 w2 pc w3 w4 ic w5 p hw1 hw2 hp hw3 hw4 hid hw5
              · rw [ite_eq_right k4] at h; simp at h
    · by_cases h2 : c = '/'
      · subst h2
        rw [parseTag_slash] at h
        cases hw : word (wsOpt r) with
        | mk w r' =>
          rw [hw] at h
          dsimp only at h
          obtain ⟨w1, hr, hw1, _, _⟩ := kwSplit_sound r w r' hw
          by_cases he : (!(wsOpt r').isEmpty) = true
          · rw [ite_eq_left he] at h; simp at h
          · rw [ite_eq_right he] at h
            have he' : (wsOpt r').isEmpty = true := by simpa using he
            have hw2 : IsWsOpt r' := (wsOpt_eq_nil_iff _).mp (List.isEmpty_iff.mp he')
            by_cases k1 : w = "if".toList
            · rw [ite_eq_left k1] at h
              simp only [Option.some.injEq] at h
              subst h
              have : '/' :: r = '/' :: w1 ++ "if".toList ++ r' := by rw [hr, k1]; simp
              rw [this]; exact TagGram.ifClose w1 r' hw1 hw2
            · rw [ite_eq_right k1] at h
              by_cases k2 : w = "unless".toList
              · rw [ite_eq_left k2] at h
                simp only [Option.some.injEq] at h
                subst h
                have : '/' :: r = '/' :: w1 ++ "unless".toList ++ r' := by rw [hr, k2]; simp
                rw [this]; exact TagGram.unlessClose w1 r' hw1 hw2
              · rw [ite_eq_right k2] at h
                by_cases k3 : w = "each".toList
                · rw [ite_eq_left k3] at h
                  simp only [Option.some.injEq] at h
                  subst h
                  have : '/' :: r = '/' :: w1 ++ "each".toList ++ r' := by rw [hr, k3]; simp
                  rw [this]; exact TagGram.eachClose w1 r' hw1 hw2
                · rw [ite_eq_right k3] at h; simp at h
      · by_cases h3 : c = '!'
        · subst h3
          rw [parseTag_bang] at h
          cases hw : word r with
          | mk w r' =>
            rw [hw] at h
            dsimp only at h
            obtain ⟨hr, _, _⟩ := word_sound r w r' hw
            by_cases k1 : w = "unsecure".toList
            · rw [ite_eq_left k1] at h
              cases hs : spacedPath r' with
              | none => simp [hs] at h
              | some p =>
                rw [hs] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                obtain ⟨w2, pc, w3, hr', hw2, hp, hw3⟩ := spacedPath_sound r' p hs
                have : '!' :: r = '!' :: "unsecure".toList ++ w2 ++ pc ++ w3 := by
                  rw [hr, k1, hr']; simp
                rw [this]
                exact TagGram.unsecure w2 pc w3 p hw2 hp hw3
            · rw [ite_eq_right k1] at h
              by_cases k2 : w = "include".toList
              · rw [ite_eq_left k2] at h
                obtain ⟨w1, nc, ac, w2, args, rfl, hr', hw1, hn, ha, hnd, hw2⟩ :=
                  includeTail_sound r' t h
                have : '!' :: r = '!' :: "include".toList ++ w1 ++ nc ++ ac ++ w2 := by
                  rw [hr, k2, hr']; simp
                rw [this]
                exact TagGram.«include» w1 nc ac w2 args hw1 hn ha hnd hw2
              · rw [ite_eq_right k2] at h; simp at h
        · rw [parseTag_other c r h1 h2 h3] at h
          obtain ⟨w1, pc, mc, w2, p, m, rfl, hin, hw1, hp, hm, hw2⟩ := varTag_sound _ t h
          rw [hin]
          exact TagGram.var w1 pc mc w2 p m hw1 hp hm hw2

/-- 構文解析器が受理するタグは、`bnf.md` の文法に合うタグ（`TagGram`）と、ちょうど一致する。 -/
theorem parseTag_iff (inner : List Char) (t : Tag) : parseTag inner = some t ↔ TagGram inner t :=
  ⟨parseTag_sound, parseTag_complete⟩

end Natsuzora
