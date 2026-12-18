import LeanTest2.Basic.RingAbstract

namespace Algebra
namespace Example

def BooleanField : Field := {
  G := Bool
  add := Bool.xor
  mul := Bool.and
  zero := Bool.false
  add_inverse x := x
  right_add_zero := by
    intro x
    exact Bool.xor_false x
  left_add_zero := by
    intro x
    exact Bool.false_xor x
  right_add_inverse := by intro x; rw[Bool.xor_self]
  left_add_inverse := by intro x; rw[Bool.xor_self]
  add_assoc := by exact fun x y z => Bool.xor_assoc x y z
  add_commute := by exact fun x y => Bool.xor_comm x y
  left_distribute := by exact fun a b c => Bool.and_xor_distrib_left a b c
  right_distribute := by exact fun a b c => Bool.and_xor_distrib_right a b c
  one := Bool.true
  left_mul_one := by exact fun x => Bool.true_and x
  right_mul_one := by exact fun x => Bool.and_true x
  mul_inverse g h := Bool.true
  left_mul_inverse g h := by
    rw [Bool.true_and]
    exact eq_true_of_ne_false h
  right_mul_inverse g h := by
    rw [Bool.and_true]
    exact eq_true_of_ne_false h
  assoc := {
    mul_assoc a b c := by exact Bool.and_assoc a b c
  }
  commute := {
    mul_commute a b := by exact Bool.and_comm a b
  }
  zero_ne_one := by exact Bool.false_ne_true
}

end Example
end Algebra
