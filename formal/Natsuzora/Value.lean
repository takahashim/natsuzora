import Natsuzora.Error

/-! 値（spec.md §3）。 -/

namespace Natsuzora

/-- §3.1 の整数の範囲の上限（2^53 − 1）。 -/
def intMax : Int := 9007199254740991

mutual
  /-- §3.1、§3.2：入力データの全体が値の型に収まっている。参照されない値も対象にする。 -/
  def Value.valid : Value → Bool
    | .int i => -intMax ≤ i && i ≤ intMax
    | .float => false
    | .arr xs => Value.validList xs
    | .obj kvs => Value.validPairs kvs
    | _ => true

  def Value.validList : List Value → Bool
    | [] => true
    | x :: xs => x.valid && Value.validList xs

  def Value.validPairs : List (String × Value) → Bool
    | [] => true
    | (_, v) :: rest => v.valid && Value.validPairs rest
end

/-- ルートの値は連想配列でなければならない。 -/
def Value.validRoot : Value → Bool
  | .obj kvs => Value.validPairs kvs
  | _ => false

/-- 連想配列の検索。 -/
def assoc (k : String) : List (String × Value) → Option Value
  | [] => none
  | (k', v) :: rest => if k == k' then some v else assoc k rest

/-- §3.3 真偽判定。 -/
def Value.truthy : Value → Bool
  | .null => false
  | .bool b => b
  | .int i => i != 0
  | .float => true
  | .str s => !s.isEmpty
  | .arr xs => !xs.isEmpty
  | .obj kvs => !kvs.isEmpty

/-- §3.4 文字列化。 -/
def Value.stringify : Value → Except Error String
  | .str s => pure s
  | .int i => pure (toString i)
  | _ => throw .type

end Natsuzora
