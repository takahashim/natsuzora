import Natsuzora.Spec.Types
import Natsuzora.Spec.Chars

/-! 評価が使う基本の規則（`spec.md` §3〜§5）を、`spec.md` の表や規則から、関係として書く。 -/

namespace Natsuzora

/-- 偽になる値は、`false`、`null`、整数 `0`、空文字列、空の配列、空のオブジェクト。それ以外は、真
（文字列 `"0"` も真）。 -/
inductive TruthySpec : Value → Bool → Prop where
  | null : TruthySpec .null false
  | bool (b : Bool) : TruthySpec (.bool b) b
  | int_zero : TruthySpec (.int 0) false
  | int_nonzero (i : Int) (h : i ≠ 0) : TruthySpec (.int i) true
  | str_empty : TruthySpec (.str "") false
  | str_nonempty (s : String) (h : s ≠ "") : TruthySpec (.str s) true
  | arr_empty : TruthySpec (.arr []) false
  | arr_nonempty (xs : List Value) (h : xs ≠ []) : TruthySpec (.arr xs) true
  | obj_empty : TruthySpec (.obj []) false
  | obj_nonempty (kvs : List (String × Value)) (h : kvs ≠ []) : TruthySpec (.obj kvs) true
  /-- 浮動小数点数は、入力データの検査で拒否される（§3.2）ので、ここには来ない。 -/
  | float : TruthySpec .float true

/-- 非負整数の10進表記：1 桁か、「上の桁の表記」に 1 桁を足したもの（先頭に 0 は付かない）。 -/
inductive DecNat : Nat → List Char → Prop where
  | digit (d : Nat) : d < 10 → DecNat d [Char.ofNat (48 + d)]
  | snoc (n d : Nat) (s : List Char) : 0 < n → d < 10 → DecNat n s →
      DecNat (10 * n + d) (s ++ [Char.ofNat (48 + d)])

/-- 整数の10進表記：負なら、`-` を先頭に付ける。 -/
inductive DecInt : Int → List Char → Prop where
  | nonneg (n : Nat) (s : List Char) : DecNat n s → DecInt (Int.ofNat n) s
  | neg (m : Nat) (s : List Char) : DecNat (m + 1) s → DecInt (Int.negSucc m) ('-' :: s)

/-- 文字列化できない値：真偽値、配列、オブジェクト（§3.4）。浮動小数点数は、入力データの検査で拒否される。 -/
inductive Unprintable : Value → Prop where
  | bool (b : Bool) : Unprintable (.bool b)
  | arr (xs : List Value) : Unprintable (.arr xs)
  | obj (kvs : List (String × Value)) : Unprintable (.obj kvs)
  | float : Unprintable .float

/-- §4.4 の修飾子の表。文字列と整数は、そのまま文字列になる。`null` は、`?` なら空、それ以外は型エラー。
空文字列は、`!` なら型エラー（整数 0 は許す）、それ以外は空。文字列化できない値は、型エラー。 -/
inductive StringifySpec : Modifier → Value → Except Error String → Prop where
  | str (m : Modifier) (s : String) (h : m = .required → s ≠ "") :
      StringifySpec m (.str s) (.ok s)
  | str_required_empty : StringifySpec .required (.str "") (.error .type)
  | int (m : Modifier) (i : Int) (t : String) (h : DecInt i t.toList) :
      StringifySpec m (.int i) (.ok t)
  | null_nullable : StringifySpec .nullable .null (.ok "")
  | null_other (m : Modifier) (h : m ≠ .nullable) : StringifySpec m .null (.error .type)
  | unprintable (m : Modifier) (v : Value) (h : Unprintable v) : StringifySpec m v (.error .type)

/-- 文字の列のエスケープ：`&`、`<`、`>`、`"`、`'` を、それぞれ `&amp;`、`&lt;`、`&gt;`、`&quot;`、`&#39;` に
直し、それ以外の文字は、そのまま。 -/
inductive EscapeList : List Char → List Char → Prop where
  | nil : EscapeList [] []
  | amp (r t : List Char) : EscapeList r t → EscapeList ('&' :: r) ("&amp;".toList ++ t)
  | lt (r t : List Char) : EscapeList r t → EscapeList ('<' :: r) ("&lt;".toList ++ t)
  | gt (r t : List Char) : EscapeList r t → EscapeList ('>' :: r) ("&gt;".toList ++ t)
  | quot (r t : List Char) : EscapeList r t → EscapeList ('"' :: r) ("&quot;".toList ++ t)
  | apos (r t : List Char) : EscapeList r t → EscapeList ('\'' :: r) ("&#39;".toList ++ t)
  | other (c : Char) (r t : List Char) :
      c ≠ '&' → c ≠ '<' → c ≠ '>' → c ≠ '"' → c ≠ '\'' → EscapeList r t → EscapeList (c :: r) (c :: t)

def EscapeSpec (s t : String) : Prop := EscapeList s.toList t.toList

/-- 値の型に収まる値：`null`、真偽値、文字列、−(2^53−1) 以上 2^53−1 以下の整数、そして、それらからなる配列と
オブジェクト。浮動小数点数は、整数とみなせないので、収まらない（参照されない値も対象にする）。 -/
inductive ValueOk : Value → Prop where
  | null : ValueOk .null
  | bool (b : Bool) : ValueOk (.bool b)
  | str (s : String) : ValueOk (.str s)
  | int (i : Int) : -9007199254740991 ≤ i → i ≤ 9007199254740991 → ValueOk (.int i)
  | arr (xs : List Value) : (∀ x ∈ xs, ValueOk x) → ValueOk (.arr xs)
  | obj (kvs : List (String × Value)) : (∀ kv ∈ kvs, ValueOk kv.2) → ValueOk (.obj kvs)

/-- ルートの値は、連想配列で、全体が値の型に収まる（§3.2）。 -/
def RootOk (v : Value) : Prop := (∃ kvs, v = .obj kvs) ∧ ValueOk v

/-- キーで引く。同じキーが複数あれば、最初のものを取る。見つからなければ `none`。 -/
inductive Find {α : Type} : String → List (String × α) → Option α → Prop where
  | nil (k : String) : Find k [] none
  | hit (k : String) (v : α) (rest : List (String × α)) : Find k ((k, v) :: rest) (some v)
  | miss (k k' : String) (v : α) (rest : List (String × α)) (r : Option α) :
      k ≠ k' → Find k rest r → Find k ((k', v) :: rest) r

/-- 名前の探索：内側のスコープから外へ、最後にルートの順（§5.1）。 -/
inductive LookupIn : List (List (String × Value)) → List (String × Value) → String →
    Option Value → Prop where
  | root (root : List (String × Value)) (k : String) (r : Option Value) :
      Find k root r → LookupIn [] root k r
  | hit (sc : List (String × Value)) (scs : List (List (String × Value)))
      (root : List (String × Value)) (k : String) (v : Value) :
      Find k sc (some v) → LookupIn (sc :: scs) root k (some v)
  | pass (sc : List (String × Value)) (scs : List (List (String × Value)))
      (root : List (String × Value)) (k : String) (r : Option Value) :
      Find k sc none → LookupIn scs root k r → LookupIn (sc :: scs) root k r

def LookupSpec (env : Env) (k : String) (r : Option Value) : Prop :=
  LookupIn env.scopes env.root k r

/-- パスをたどる：オブジェクトのキーを順に引く。キーがなければ未定義参照、オブジェクトでない値の中を
たどろうとすれば型エラー（§5.1）。 -/
inductive WalkSpec : Value → List String → Except Error Value → Prop where
  | nil (v : Value) : WalkSpec v [] (.ok v)
  | step (kvs : List (String × Value)) (k : String) (ks : List String) (v : Value)
      (r : Except Error Value) : Find k kvs (some v) → WalkSpec v ks r →
      WalkSpec (.obj kvs) (k :: ks) r
  | missing (kvs : List (String × Value)) (k : String) (ks : List String) :
      Find k kvs none → WalkSpec (.obj kvs) (k :: ks) (.error .undefinedVariable)
  | not_object (v : Value) (k : String) (ks : List String) :
      (∀ kvs, v ≠ .obj kvs) → WalkSpec v (k :: ks) (.error .type)

/-- `unsecure`（§4.5.3）の文字列化：文字列と整数は、そのまま文字列。それ以外（`null` を含む）は型エラー。 -/
inductive PlainSpec : Value → Except Error String → Prop where
  | str (s : String) : PlainSpec (.str s) (.ok s)
  | int (i : Int) (t : String) (h : DecInt i t.toList) : PlainSpec (.int i) (.ok t)
  | null : PlainSpec .null (.error .type)
  | unprintable (v : Value) (h : Unprintable v) : PlainSpec v (.error .type)

/-- 名前解決（§5.1）：先頭の名前を探し、見つかればその値の中を残りのパスでたどる。 -/
inductive ResolveSpec (env : Env) : List String → Except Error Value → Prop where
  | empty : ResolveSpec env [] (.error .undefinedVariable)
  | unbound (n : String) (rest : List String) :
      LookupSpec env n none → ResolveSpec env (n :: rest) (.error .undefinedVariable)
  | bound (n : String) (rest : List String) (v : Value) (r : Except Error Value) :
      LookupSpec env n (some v) → WalkSpec v rest r → ResolveSpec env (n :: rest) r

/-- 反復変数が、見えている名前（ルートのキーか、外側のどれかのスコープ）と重なる（§5.2）。 -/
inductive BindsSpec (env : Env) (name : String) : Prop where
  | root (v : Value) : Find name env.root (some v) → BindsSpec env name
  | scope (sc : List (String × Value)) (v : Value) :
      sc ∈ env.scopes → Find name sc (some v) → BindsSpec env name

/-- include の引数：左から順に解決し、最初の失敗で止まる。全部通れば、名前と値の組が並ぶ。 -/
inductive ArgsSpec (env : Env) : List (String × List String) → Except Error (List (String × Value)) → Prop where
  | nil : ArgsSpec env [] (.ok [])
  | fail (k : String) (p : List String) (rest : List (String × List String)) (e : Error) :
      ResolveSpec env p (.error e) → ArgsSpec env ((k, p) :: rest) (.error e)
  | later_fail (k : String) (p : List String) (rest : List (String × List String)) (v : Value)
      (e : Error) :
      ResolveSpec env p (.ok v) → ArgsSpec env rest (.error e) →
      ArgsSpec env ((k, p) :: rest) (.error e)
  | cons (k : String) (p : List String) (rest : List (String × List String)) (v : Value)
      (vs : List (String × Value)) :
      ResolveSpec env p (.ok v) → ArgsSpec env rest (.ok vs) →
      ArgsSpec env ((k, p) :: rest) (.ok ((k, v) :: vs))

end Natsuzora
