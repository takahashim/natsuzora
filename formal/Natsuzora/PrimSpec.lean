import Natsuzora.Spec.Eval
import Natsuzora.Spec.Trim
import Natsuzora.Spec.Lex
import Natsuzora.Spec.Prim
import Natsuzora.TrimSpec

/-! 参照仕様が使う基本の規則を、実装の関数とは別に、`spec.md` の表や規則から、関係として書く。

`Semantics.lean` の関係は、実装と同じ関数（`Env.resolve`、`stringifyWith`、`escape`、`Value.truthy`、
`Value.validRoot`、`List.lookup` など）を使わず、ここの関係だけを使う。関数との一致は、この
ファイルで示す。これで、参照仕様は、実装に依存しない（trim は `TrimSpec.lean`）。

| `spec.md` | ここの関係 |
|-----------|------------|
| §3.3 真偽判定 | `TruthySpec` |
| §3.4、§4.4 文字列化と修飾子の表 | `StringifySpec` |
| §4.4 HTML エスケープ | `EscapeSpec` |
| §3.1、§3.2 値と入力データの検査 | `ValueOk`、`RootOk` |
| §5.1 名前解決、§5.2 シャドーイング | `Find`、`LookupSpec`、`WalkSpec`、`ResolveSpec`、`BindsSpec` |
| §4.6.2 `include` の引数の評価 | `ArgsSpec` |
| §4.6.1 パーシャルの名前 | `Find`（`ps` に対して） | -/

namespace Natsuzora

/-! ### 文字の分類（`bnf.md` の (4)、(5)） -/

theorem isWs_iff (c : Char) : isWs c = true ↔ IsWsChar c := by
  simp [isWs, IsWsChar, or_assoc]

theorem isAlpha_iff (c : Char) : isAlpha c = true ↔ IsAlphaChar c := by
  simp [isAlpha, IsAlphaChar, or_comm]

theorem isIdChar_iff (c : Char) : isIdChar c = true ↔ IsIdCharP c := by
  simp [isIdChar, IsIdCharP, isAlpha_iff, or_assoc]

/-- §2.2 の予約語（`spec.md` の列挙どおり）。 -/
theorem reserved_eq : reserved = ["if", "unless", "else", "each", "as", "in", "of", "unsecure",
    "true", "false", "null", "include"] := rfl

/-! ### 真偽判定（§3.3） -/

theorem truthy_iff (v : Value) (b : Bool) : v.truthy = b ↔ TruthySpec v b := by
  constructor
  · intro h
    cases v with
    | null => simp [Value.truthy] at h; subst h; exact .null
    | bool x => simp [Value.truthy] at h; subst h; exact .bool x
    | int i =>
      simp only [Value.truthy] at h
      by_cases hi : i = 0
      · subst hi; simp at h; subst h; exact .int_zero
      · have : (i != 0) = true := by simpa using hi
        rw [this] at h; subst h; exact .int_nonzero i hi
    | float => simp [Value.truthy] at h; subst h; exact .float
    | str s =>
      simp only [Value.truthy] at h
      by_cases hs : s = ""
      · subst hs
        have e : (!("" : String).isEmpty) = false := rfl
        rw [e] at h; subst h; exact .str_empty
      · have e : (!s.isEmpty) = true := by simpa [String.isEmpty_iff] using hs
        rw [e] at h; subst h; exact .str_nonempty s hs
    | arr xs =>
      cases xs with
      | nil => simp [Value.truthy] at h; subst h; exact .arr_empty
      | cons x t => simp [Value.truthy] at h; subst h; exact .arr_nonempty _ (by simp)
    | obj kvs =>
      cases kvs with
      | nil => simp [Value.truthy] at h; subst h; exact .obj_empty
      | cons x t => simp [Value.truthy] at h; subst h; exact .obj_nonempty _ (by simp)
  · intro h
    induction h with
    | null => rfl
    | bool => rfl
    | int_zero => rfl
    | int_nonzero i h => simp [Value.truthy, h]
    | str_empty => rfl
    | str_nonempty s h => simp [Value.truthy, h]
    | arr_empty => rfl
    | arr_nonempty xs h => cases xs with | nil => exact absurd rfl h | cons x t => rfl
    | obj_empty => rfl
    | obj_nonempty kvs h => cases kvs with | nil => exact absurd rfl h | cons x t => rfl
    | float => rfl

/-! ### 整数の10進表記（§3.4） -/

theorem digitChar_eq (d : Nat) (h : d < 10) : Nat.digitChar d = Char.ofNat (48 + d) := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem decNat_toDigits : ∀ n : Nat, DecNat n (Nat.toDigits 10 n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 10
    · rw [Nat.toDigits_of_lt_base h, digitChar_eq n h]; exact DecNat.digit n h
    · have hn : 0 < n / 10 := by omega
      have e : n = 10 * (n / 10) + n % 10 := by omega
      have h1 := Nat.toDigits_append_toDigits (b := 10) (n := n / 10) (d := n % 10)
        (by omega) hn (by omega)
      rw [← e] at h1
      rw [← h1, Nat.toDigits_of_lt_base (b := 10) (n := n % 10) (by omega),
        digitChar_eq _ (by omega)]
      have := DecNat.snoc (n / 10) (n % 10) _ hn (by omega) (ih (n / 10) (by omega))
      rw [← e] at this
      exact this

theorem decNat_unique {n : Nat} {s : List Char} (h : DecNat n s) : s = Nat.toDigits 10 n := by
  induction h with
  | digit d hd => rw [Nat.toDigits_of_lt_base hd, digitChar_eq d hd]
  | snoc n d s hn hd _ ih =>
    rw [ih, ← digitChar_eq d hd, ← Nat.toDigits_of_lt_base (b := 10) (n := d) hd,
      Nat.toDigits_append_toDigits (by omega) hn hd]

theorem decInt_toString (i : Int) : DecInt i (toString i).toList := by
  cases i with
  | ofNat m =>
    have : (toString (Int.ofNat m)).toList = Nat.toDigits 10 m := by
      simp [toString, Int.repr, Nat.repr]
    rw [this]; exact DecInt.nonneg m _ (decNat_toDigits m)
  | negSucc m =>
    have : (toString (Int.negSucc m)).toList = '-' :: Nat.toDigits 10 (m + 1) := by
      simp [toString, Int.repr, Nat.repr]
    rw [this]
    exact DecInt.neg m _ (decNat_toDigits (m + 1))

theorem decInt_unique {i : Int} {t : List Char} (h : DecInt i t) : t = (toString i).toList := by
  cases h with
  | nonneg n s hs =>
    have : (toString (Int.ofNat n)).toList = Nat.toDigits 10 n := by
      simp [toString, Int.repr, Nat.repr]
    rw [this]; exact decNat_unique hs
  | neg m s hs =>
    have : (toString (Int.negSucc m)).toList = '-' :: Nat.toDigits 10 (m + 1) := by
      simp [toString, Int.repr, Nat.repr]
    rw [this, decNat_unique hs]

theorem decInt_string {i : Int} {t : String} (h : DecInt i t.toList) : t = toString i :=
  String.toList_injective (decInt_unique h)

/-! ### 文字列化と修飾子の表（§3.4、§4.4） -/

theorem stringifyWith_iff (m : Modifier) (v : Value) (r : Except Error String) :
    stringifyWith m v = r ↔ StringifySpec m v r := by
  constructor
  · intro h
    cases m <;> cases v <;> simp [stringifyWith, Value.stringify] at h <;> subst h
    all_goals first
      | exact StringifySpec.int _ _ _ (decInt_toString _)
      | exact StringifySpec.str _ _ (by simp)
      | exact StringifySpec.null_nullable
      | exact StringifySpec.null_other _ (by simp)
      | exact StringifySpec.unprintable _ _ (by constructor)
      | skip
    all_goals
      rename_i s
      by_cases e : s = ""
      · subst e; exact StringifySpec.str_required_empty
      · simp [e]
        exact StringifySpec.str _ _ (fun _ => e)
  · intro h
    induction h with
    | str m s h =>
      cases m with
      | none => rfl
      | nullable => rfl
      | required =>
        by_cases e : s = ""
        · exact absurd e (h rfl)
        · simp [stringifyWith, Value.stringify, e]; rfl
    | str_required_empty => rfl
    | int m i t hd => rw [decInt_string hd]; cases m <;> rfl
    | null_nullable => rfl
    | null_other m h =>
      cases m <;> simp_all [stringifyWith, Value.stringify, throw, throwThe, MonadExceptOf.throw]
    | unprintable m v h =>
      cases h <;> cases m <;> simp [stringifyWith, Value.stringify, throw, throwThe, MonadExceptOf.throw]

/-! ### HTML エスケープ（§4.4） -/

theorem escape_toList (s : String) :
    (escape s).toList = s.toList.flatMap (fun c => (escapeChar c).toList) := by
  simp [escape, String.toList_join, List.flatMap_map]

theorem escapeList_iff (l t : List Char) :
    EscapeList l t ↔ t = l.flatMap (fun c => (escapeChar c).toList) := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | amp r t _ ih => simp [List.flatMap_cons, escapeChar, ih]
    | lt r t _ ih => simp [List.flatMap_cons, escapeChar, ih]
    | gt r t _ ih => simp [List.flatMap_cons, escapeChar, ih]
    | quot r t _ ih => simp [List.flatMap_cons, escapeChar, ih]
    | apos r t _ ih => simp [List.flatMap_cons, escapeChar, ih]
    | other c r t h1 h2 h3 h4 h5 _ ih =>
      simp [List.flatMap_cons, ih, escapeChar_other c h1 h2 h3 h4 h5]
  · intro h
    subst h
    induction l with
    | nil => exact EscapeList.nil
    | cons c r ih =>
      rw [List.flatMap_cons]
      by_cases h1 : c = '&'
      · subst h1; exact EscapeList.amp _ _ ih
      · by_cases h2 : c = '<'
        · subst h2; exact EscapeList.lt _ _ ih
        · by_cases h3 : c = '>'
          · subst h3; exact EscapeList.gt _ _ ih
          · by_cases h4 : c = '"'
            · subst h4; exact EscapeList.quot _ _ ih
            · by_cases h5 : c = '\''
              · subst h5; exact EscapeList.apos _ _ ih
              · rw [escapeChar_other c h1 h2 h3 h4 h5, String.toList_singleton]
                exact EscapeList.other c _ _ h1 h2 h3 h4 h5 ih

theorem escape_iff (s t : String) : escape s = t ↔ EscapeSpec s t := by
  unfold EscapeSpec
  rw [escapeList_iff, ← escape_toList]
  constructor
  · intro h; rw [← h]
  · intro h
    have := congrArg String.ofList h.symm
    simpa [String.ofList_toList] using this

/-! ### 値と入力データの検査（§3.1、§3.2） -/

mutual
  theorem valid_iff : ∀ v : Value, v.valid = true ↔ ValueOk v
    | .null => ⟨fun _ => .null, fun _ => rfl⟩
    | .bool b => ⟨fun _ => .bool b, fun _ => rfl⟩
    | .str s => ⟨fun _ => .str s, fun _ => rfl⟩
    | .float => ⟨fun h => by simp [Value.valid] at h, fun h => by cases h⟩
    | .int i => by
      simp only [Value.valid, intMax, Bool.and_eq_true]
      constructor
      · intro h; exact ValueOk.int i (of_decide_eq_true h.1) (of_decide_eq_true h.2)
      · intro h; cases h with | int _ h1 h2 => exact ⟨decide_eq_true h1, decide_eq_true h2⟩
    | .arr xs => by
      rw [Value.valid]
      constructor
      · intro h; exact ValueOk.arr xs ((validList_iff xs).mp h)
      · intro h; cases h with | arr _ h => exact (validList_iff xs).mpr h
    | .obj kvs => by
      rw [Value.valid]
      constructor
      · intro h; exact ValueOk.obj kvs ((validPairs_iff kvs).mp h)
      · intro h; cases h with | obj _ h => exact (validPairs_iff kvs).mpr h

  theorem validList_iff : ∀ xs : List Value, Value.validList xs = true ↔ ∀ x ∈ xs, ValueOk x
    | [] => ⟨fun _ x hx => by simp at hx, fun _ => rfl⟩
    | x :: xs => by
      simp only [Value.validList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      rw [valid_iff x, validList_iff xs]

  theorem validPairs_iff : ∀ kvs : List (String × Value),
      Value.validPairs kvs = true ↔ ∀ kv ∈ kvs, ValueOk kv.2
    | [] => ⟨fun _ kv hx => by simp at hx, fun _ => rfl⟩
    | (k, v) :: rest => by
      simp only [Value.validPairs, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      rw [valid_iff v, validPairs_iff rest]
end

theorem validRoot_iff (v : Value) : v.validRoot = true ↔ RootOk v := by
  cases v with
  | obj kvs =>
    simp only [Value.validRoot, RootOk]
    rw [validPairs_iff kvs]
    constructor
    · intro h; exact ⟨⟨kvs, rfl⟩, ValueOk.obj kvs h⟩
    · intro h; obtain ⟨_, hv⟩ := h; cases hv with | obj _ h => exact h
  | _ =>
    simp only [Value.validRoot, RootOk]
    constructor
    · intro h; simp at h
    · intro ⟨⟨kvs, h⟩, _⟩; cases h

/-! ### 名前の引き当て（§5.1、§4.6.1） -/

theorem assoc_iff (k : String) (kvs : List (String × Value)) (r : Option Value) :
    assoc k kvs = r ↔ Find k kvs r := by
  constructor
  · intro h
    induction kvs generalizing r with
    | nil => simp [assoc] at h; subst h; exact Find.nil k
    | cons kv rest ih =>
      obtain ⟨k', v⟩ := kv
      by_cases e : k = k'
      · subst e; simp [assoc] at h; subst h; exact Find.hit k v rest
      · simp [assoc, e] at h; exact Find.miss k k' v rest r e (ih r h)
  · intro h
    induction h with
    | nil => rfl
    | hit => simp [assoc]
    | miss k' v rest r hne _ ih => simp [assoc, hne, ih]

theorem lookup_iff (ps : List (String × String)) (k : String) (r : Option String) :
    ps.lookup k = r ↔ Find k ps r := by
  constructor
  · intro h
    induction ps generalizing r with
    | nil => simp [List.lookup] at h; subst h; exact Find.nil k
    | cons kv rest ih =>
      obtain ⟨k', v⟩ := kv
      by_cases e : k = k'
      · subst e; simp [List.lookup] at h; subst h; exact Find.hit k v rest
      · have e' : (k == k') = false := by simpa using e
        simp [List.lookup, e'] at h
        exact Find.miss k k' v rest r e (ih r h)
  · intro h
    induction h with
    | nil => rfl
    | hit => simp [List.lookup]
    | miss k' v rest r hne _ ih =>
      have e' : (k == k') = false := by simpa using hne
      simp [List.lookup, e', ih]

theorem lookup_in_iff (scopes : List (List (String × Value))) (root : List (String × Value))
    (k : String) (r : Option Value) :
    (match scopes.findSome? (assoc k) with | some v => some v | none => assoc k root) = r ↔
      LookupIn scopes root k r := by
  constructor
  · intro h
    induction scopes generalizing r with
    | nil => simp at h; exact LookupIn.root root k r ((assoc_iff _ _ _).mp h)
    | cons sc scs ih =>
      cases hs : assoc k sc with
      | some v =>
        simp [hs] at h
        subst h
        exact LookupIn.hit sc scs root k v ((assoc_iff _ _ _).mp hs)
      | none =>
        simp [hs] at h
        exact LookupIn.pass sc scs root k r ((assoc_iff _ _ _).mp hs) (ih r h)
  · intro h
    induction h with
    | root root k r hf => simp [(assoc_iff _ _ _).mpr hf]
    | hit sc scs root k v hf => simp [(assoc_iff _ _ _).mpr hf]
    | pass sc scs root k r hf _ ih => simp [(assoc_iff _ _ _).mpr hf, ih]

theorem env_lookup_iff (env : Env) (k : String) (r : Option Value) :
    env.lookup k = r ↔ LookupSpec env k r := lookup_in_iff env.scopes env.root k r

theorem walk_iff : ∀ (v : Value) (path : List String) (r : Except Error Value),
    walk v path = r ↔ WalkSpec v path r := by
  intro v path
  induction path generalizing v with
  | nil =>
    intro r
    constructor
    · intro h; simp [walk, pure, Except.pure] at h; subst h; exact WalkSpec.nil v
    · intro h; cases h; rfl
  | cons k ks ih =>
    intro r
    cases v with
    | obj kvs =>
      cases hk : assoc k kvs with
      | none =>
        constructor
        · intro h
          simp [walk, hk, throw, throwThe, MonadExceptOf.throw] at h; subst h
          exact WalkSpec.missing kvs k ks ((assoc_iff _ _ _).mp hk)
        · intro h
          cases h with
          | step _ _ _ v' _ hf _ => rw [(assoc_iff _ _ _).mpr hf] at hk; simp at hk
          | missing => simp [walk, hk, throw, throwThe, MonadExceptOf.throw]
          | not_object _ _ _ hne => exact absurd rfl (hne kvs)
      | some v' =>
        constructor
        · intro h
          simp [walk, hk] at h
          exact WalkSpec.step kvs k ks v' r ((assoc_iff _ _ _).mp hk) ((ih v' r).mp h)
        · intro h
          cases h with
          | step _ _ _ v'' _ hf hw =>
            have := (assoc_iff _ _ _).mpr hf
            rw [hk] at this
            cases this
            simp [walk, hk]; exact (ih v' r).mpr hw
          | missing _ _ _ hf => rw [(assoc_iff _ _ _).mpr hf] at hk; simp at hk
          | not_object _ _ _ hne => exact absurd rfl (hne kvs)
    | null | bool _ | int _ | float | str _ | arr _ =>
      constructor
      · intro h
        simp [walk, throw, throwThe, MonadExceptOf.throw] at h; subst h
        exact WalkSpec.not_object _ k ks (by intro kvs h; cases h)
      · intro h
        cases h with
        | not_object => simp [walk, throw, throwThe, MonadExceptOf.throw]

theorem stringify_iff (v : Value) (r : Except Error String) :
    v.stringify = r ↔ PlainSpec v r := by
  constructor
  · intro h
    cases v <;> simp [Value.stringify, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h <;>
      subst h
    · exact PlainSpec.null
    · exact PlainSpec.unprintable _ (Unprintable.bool _)
    · exact PlainSpec.int _ _ (decInt_toString _)
    · exact PlainSpec.unprintable _ Unprintable.float
    · exact PlainSpec.str _
    · exact PlainSpec.unprintable _ (Unprintable.arr _)
    · exact PlainSpec.unprintable _ (Unprintable.obj _)
  · intro h
    cases h with
    | str => rfl
    | int i t hd => rw [decInt_string hd]; rfl
    | null => rfl
    | unprintable v hu => cases hu <;> rfl

/-! ### 名前解決・重なり・引数・タグ本体の分割 -/

theorem resolve_iff (env : Env) (p : List String) (r : Except Error Value) :
    env.resolve p = r ↔ ResolveSpec env p r := by
  cases p with
  | nil =>
    constructor
    · intro h; simp [Env.resolve, throw, throwThe, MonadExceptOf.throw] at h; subst h
      exact ResolveSpec.empty
    · intro h; cases h; simp [Env.resolve, throw, throwThe, MonadExceptOf.throw]
  | cons n rest =>
    cases hl : env.lookup n with
    | none =>
      constructor
      · intro h; simp [Env.resolve, hl, throw, throwThe, MonadExceptOf.throw] at h; subst h
        exact ResolveSpec.unbound n rest ((env_lookup_iff _ _ _).mp hl)
      · intro h
        cases h with
        | unbound => simp [Env.resolve, hl, throw, throwThe, MonadExceptOf.throw]
        | bound _ _ v _ hs _ => have := (env_lookup_iff _ _ _).mpr hs; rw [hl] at this; cases this
    | some v =>
      constructor
      · intro h; simp [Env.resolve, hl] at h
        exact ResolveSpec.bound n rest v r ((env_lookup_iff _ _ _).mp hl) ((walk_iff _ _ _).mp h)
      · intro h
        cases h with
        | unbound _ _ hs => have := (env_lookup_iff _ _ _).mpr hs; rw [hl] at this; cases this
        | bound _ _ v' _ hs hw =>
          have := (env_lookup_iff _ _ _).mpr hs; rw [hl] at this; cases this
          simp [Env.resolve, hl]; exact (walk_iff _ _ _).mpr hw

theorem binds_iff (env : Env) (name : String) : env.binds name = true ↔ BindsSpec env name := by
  constructor
  · intro h
    simp only [Env.binds, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨sc, hsc, h⟩
    · cases hr : assoc name env.root with
      | none => rw [hr] at h; simp at h
      | some v => exact BindsSpec.root v ((assoc_iff _ _ _).mp hr)
    · cases hr : assoc name sc with
      | none => rw [hr] at h; simp at h
      | some v => exact BindsSpec.scope sc v hsc ((assoc_iff _ _ _).mp hr)
  · intro h
    cases h with
    | root v hf => simp [Env.binds, (assoc_iff _ _ _).mpr hf]
    | scope sc v hsc hf =>
      simp only [Env.binds, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨sc, hsc, by simp [(assoc_iff _ _ _).mpr hf]⟩

def argF (env : Env) : String × List String → Except Error (String × Value) :=
  fun (k, p) => do pure (k, ← env.resolve p)

theorem mapM_step (env : Env) (a : String × List String) (rest : List (String × List String)) :
    (a :: rest).mapM (argF env) =
      (match env.resolve a.2 with
       | .error e => .error e
       | .ok v =>
         match rest.mapM (argF env) with
         | .error e => .error e
         | .ok vs => .ok ((a.1, v) :: vs)) := by
  obtain ⟨k, p⟩ := a
  rw [List.mapM_cons]
  cases hr : env.resolve p <;> cases hm : rest.mapM (argF env) <;>
    simp [argF, hr, bind, Except.bind, pure, Except.pure]

theorem args_iff (env : Env) (args : List (String × List String))
    (r : Except Error (List (String × Value))) :
    (args.mapM fun (k, p) => do pure (k, ← env.resolve p)) = r ↔ ArgsSpec env args r := by
  change args.mapM (argF env) = r ↔ _
  induction args generalizing r with
  | nil =>
    constructor
    · intro h; simp [List.mapM] at h; subst h; exact ArgsSpec.nil
    · intro h; cases h; rfl
  | cons a rest ih =>
    obtain ⟨k, p⟩ := a
    rw [mapM_step]
    cases hr : env.resolve p with
    | error e =>
      constructor
      · intro h; simp only [] at h; subst h
        exact ArgsSpec.fail k p rest e ((resolve_iff _ _ _).mp hr)
      · intro h
        cases h with
        | fail _ _ _ _ hres =>
          have := (resolve_iff _ _ _).mpr hres; rw [hr] at this; cases this; simp []
        | later_fail _ _ _ v _ hres _ =>
          have := (resolve_iff _ _ _).mpr hres; rw [hr] at this; cases this
        | cons _ _ _ v _ hres _ =>
          have := (resolve_iff _ _ _).mpr hres; rw [hr] at this; cases this
    | ok v =>
      cases hm : rest.mapM (argF env) with
      | error e =>
        constructor
        · intro h; simp only [] at h; subst h
          exact ArgsSpec.later_fail k p rest v e ((resolve_iff _ _ _).mp hr) ((ih _).mp hm)
        · intro h
          cases h with
          | fail _ _ _ _ hres =>
            have := (resolve_iff _ _ _).mpr hres; rw [hr] at this; cases this
          | later_fail _ _ _ _ _ hres hrest =>
            have h1 := (ih _).mpr hrest; rw [hm] at h1; cases h1
            have h2 := (resolve_iff _ _ _).mpr hres; rw [hr] at h2
            try cases h2
            try simp [hr, hm]
          | cons _ _ _ _ vs _ hrest =>
            have := (ih _).mpr hrest; rw [hm] at this; cases this
      | ok vs =>
        constructor
        · intro h; simp only [] at h; subst h
          exact ArgsSpec.cons k p rest v vs ((resolve_iff _ _ _).mp hr) ((ih _).mp hm)
        · intro h
          cases h with
          | fail _ _ _ _ hres =>
            have := (resolve_iff _ _ _).mpr hres; rw [hr] at this; cases this
          | later_fail _ _ _ _ e _ hrest =>
            have := (ih _).mpr hrest; rw [hm] at this; cases this
          | cons _ _ _ _ _ hres hrest =>
            have h1 := (ih _).mpr hrest; rw [hm] at h1; cases h1
            have h2 := (resolve_iff _ _ _).mpr hres; rw [hr] at h2; cases h2
            simp []

theorem dashLeft_iff (body : List Char) (l : Bool) (b1 : List Char) :
    (match body with | '-' :: r => (true, r) | _ => (false, body)) = (l, b1) ↔
      DashLeft body l b1 := by
  constructor
  · intro h
    match body, h with
    | '-' :: r, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact DashLeft.dash r
    | [], h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact DashLeft.plain _ (by simp)
    | c :: cs, h =>
      by_cases hc : c = '-'
      · subst hc; simp at h; obtain ⟨rfl, rfl⟩ := h; exact DashLeft.dash cs
      · simp [hc] at h
        obtain ⟨rfl, rfl⟩ := h
        exact DashLeft.plain _ (by intro r hr; cases hr; exact hc rfl)
  · intro h
    cases h with
    | dash r => rfl
    | plain _ hb =>
      match body, hb with
      | [], _ => rfl
      | c :: cs, hb =>
        by_cases hc : c = '-'
        · subst hc; exact absurd rfl (hb cs)
        · simp []

theorem dashRight_iff (b : List Char) (r : Bool) (inner : List Char) :
    (match b.getLast? with | some '-' => (true, b.dropLast) | _ => (false, b)) = (r, inner) ↔
      DashRight b r inner := by
  constructor
  · intro h
    cases hl : b.getLast? with
    | none =>
      simp [hl] at h; obtain ⟨rfl, rfl⟩ := h
      refine DashRight.plain _ ?_
      intro r hr
      have : (r ++ ['-']).getLast? = some '-' := by simp
      rw [← hr, hl] at this; simp at this
    | some c =>
      by_cases hc : c = '-'
      · subst hc
        simp [hl] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
        subst hys
        simpa using DashRight.dash ys
      · simp [hl, hc] at h; obtain ⟨rfl, rfl⟩ := h
        refine DashRight.plain _ ?_
        intro r hr
        have : (r ++ ['-']).getLast? = some '-' := by simp
        rw [← hr, hl] at this; simp at this; exact hc this
  · intro h
    cases h with
    | dash r => simp
    | plain b hb =>
      cases hl : b.getLast? with
      | none => simp
      | some c =>
        by_cases hc : c = '-'
        · subst hc
          obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
          exact absurd hys (hb ys)
        · simp [hc]

def dl (body : List Char) : Bool × List Char :=
  match body with | '-' :: r => (true, r) | _ => (false, body)

def dr (b : List Char) : Bool × List Char :=
  match b.getLast? with | some '-' => (true, b.dropLast) | _ => (false, b)

theorem splitTrim_eq (body : List Char) :
    splitTrim body = ((dl body).1, (dr (dl body).2).1, (dr (dl body).2).2) := by
  have aux : ∀ (l0 : Bool) (b1 : List Char),
      (match b1.getLast? with | some '-' => (l0, true, b1.dropLast) | _ => (l0, false, b1)) =
        (l0, (dr b1).1, (dr b1).2) := by
    intro l0 b1; unfold dr; split <;> simp_all
  have h : splitTrim body = (match dl body with
      | (l, b1) => match b1.getLast? with
        | some '-' => (l, true, b1.dropLast) | _ => (l, false, b1)) := by
    unfold splitTrim dl; rfl
  rw [h]
  rcases hd : dl body with ⟨l0, b1⟩
  simp only []
  exact aux l0 b1

theorem splitTrim_iff (body : List Char) (l r : Bool) (inner : List Char) :
    splitTrim body = (l, r, inner) ↔ SplitSpec body l r inner := by
  rw [splitTrim_eq]
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨(dl body).2, (dashLeft_iff body l _).mp ?_, (dashRight_iff _ r inner).mp ?_⟩
    · show dl body = (l, _); rw [← h1]
    · show dr _ = (r, inner); rw [← h2, ← h3]
  · rintro ⟨b1, hl, hr⟩
    have e1 : dl body = (l, b1) := (dashLeft_iff body l b1).mpr hl
    have e2 : dr b1 = (r, inner) := (dashRight_iff b1 r inner).mpr hr
    rw [e1]; simp only []; rw [e2]

end Natsuzora
