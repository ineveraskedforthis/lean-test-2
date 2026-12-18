import LeanTest2.Basic.RingAbstract

namespace Algebra
namespace Example

def RationalField : Field := {
  G := Rat
  add := Rat.add
  mul := Rat.mul
  zero := 0
  add_inverse x := -x
  right_add_zero x := by apply Rat.add_zero
  left_add_zero x := by apply Rat.zero_add
  right_add_inverse x := by apply Rat.add_neg_cancel
  left_add_inverse x := by apply Rat.neg_add_cancel
  add_assoc x y z := by apply Rat.add_assoc
  add_commute x y := by apply Rat.add_comm
  left_distribute x y z := by apply Rat.mul_add
  right_distribute x y z := by apply Rat.add_mul
  one := 1
  left_mul_one := by apply Rat.one_mul
  right_mul_one := by apply Rat.mul_one
  mul_inverse x h := Rat.inv x
  left_mul_inverse := by apply Rat.inv_mul_cancel
  right_mul_inverse := by apply Rat.mul_inv_cancel
  assoc := {
    mul_assoc a b c := by apply Rat.mul_assoc
  }
  commute  := {
    mul_commute a b := by apply Rat.mul_comm
  }
}



end Example
end Algebra
