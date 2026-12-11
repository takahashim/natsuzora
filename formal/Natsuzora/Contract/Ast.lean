import Natsuzora.Spec.ContractTypes

/-! Natsuzora Contract の実装が使う、構文木の道具。型そのものは `Spec/ContractTypes.lean` にある。 -/

namespace Natsuzora.Contract

namespace Props

def has (n : String) : Props → Bool
  | .nil => false
  | .cons k _ r => k == n || has n r

def snoc (ps : Props) (n : String) (t : Ty) : Props :=
  match ps with
  | .nil => .cons n t .nil
  | .cons k u r => .cons k u (snoc r n t)

end Props

end Natsuzora.Contract
