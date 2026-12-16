import LeanTest2.Basic.GroupAbstract

namespace Algebra
namespace Example

def S (X : Type _) : GroupAbstract where
  G := Bijection X X
  op x y := BijectionCompose x y
  identity := BijectionIdentity X
  inverse := BijectionInverse
  right_inverse x := by simp [BijectionCompose, BijectionIdentity, BijectionInverse]
  left_inverse x := by simp [BijectionCompose, BijectionIdentity, BijectionInverse]
  assoc a b c := by simp [BijectionCompose]
  right_identity x := by simp [BijectionIdentity, BijectionCompose]
  left_identity x := by simp [BijectionCompose, BijectionIdentity]

def C (n : Nat) (h : n > 0) : GroupAbstract where
  G := Fin n
  op x y := ⟨(Nat.add x y) % n, by apply Nat.mod_lt _ h ⟩
  identity := ⟨0, h⟩
  inverse x := ⟨(n - x) % n, by apply Nat.mod_lt _ h ⟩

  right_identity x := by simp; congr; apply Nat.mod_eq_of_lt x.isLt
  left_identity x := by simp; congr; apply Nat.mod_eq_of_lt x.isLt
  right_inverse x := by simp;
  left_inverse x := by simp
  assoc x := by simp [Nat.add_assoc]

end Example
end Algebra
