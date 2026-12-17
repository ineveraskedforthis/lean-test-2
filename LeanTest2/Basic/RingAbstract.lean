import LeanTest2.Basic.RingRaw
import LeanTest2.Basic.GroupRaw
import LeanTest2.Basic.GroupAbstract
import LeanTest2.Basic.OperationBinary


namespace Algebra


structure Rng extends RingRaw where
  right_add_zero x : add x zero = x
  left_add_zero x : add zero x = x
  right_add_inverse x : add x (add_inverse x) = zero
  left_add_inverse x : add (add_inverse x) x = zero
  add_assoc x y z : add (add x y) z = add x (add y z)
  add_commute x y : add x y = add y x
  left_distribute (a b c : G) : mul a (add b c) = add (mul a b) (mul a c)
  right_distribute (a b c : G) : mul (add a b) c = add (mul a c) (mul b c)

abbrev RngToAddGroup (R : Rng) : GroupAbstract := {
  G := R.G
  op := R.add
  identity := R.zero
  inverse := R.add_inverse
  right_identity := R.right_add_zero
  left_identity := R.left_add_zero
  right_inverse := R.right_add_inverse
  left_inverse := R.left_add_inverse
  assoc := R.add_assoc
}

theorem Ring.mul_zero_left
  (R : Rng)
  (x : R.G)
:
  R.mul R.zero x = R.zero
:= by
  have add_lhs_lhs : R.add (R.mul R.zero x) (R.mul R.zero x) = R.mul R.zero x := by
    rw [←R.right_distribute, R.left_add_zero]
  have lhs_eq_inv_lhs : R.add (R.mul R.zero x) (R.add_inverse (R.mul R.zero x)) = (R.mul R.zero x) := by
    apply left_inverse_cancel
      R.G R.add R.add_assoc
      R.zero R.left_add_zero
      R.add_inverse R.left_add_inverse
      _ _ (R.mul R.zero x)
    rw [add_lhs_lhs, R.right_add_inverse, R.right_add_zero]
  conv => rhs; rw [←R.right_add_inverse (R.mul R.zero x)]
  rw [lhs_eq_inv_lhs]

theorem Ring.mul_zero_right
  (R : Rng)
  (x : R.G)
:
  R.mul x R.zero = R.zero
:= by
  generalize b_def : R.mul x R.zero = b
  have add_lhs_lhs : R.add b b = b := by
    simp [←b_def]
    rw [←R.left_distribute, R.left_add_zero]
  apply (RngToAddGroup R).cancel_right _ _ b
  dsimp
  rw [add_lhs_lhs]
  rw [R.left_add_zero]


theorem Ring.mul_inverse_right
  (R : Rng)
  (a b : R.G)
:
  R.mul a (R.add_inverse b) = R.add_inverse (R.mul a b)
:= by
  apply (RngToAddGroup R).inverse_right_unique
  dsimp
  rw [←R.left_distribute, R.right_add_inverse]
  exact mul_zero_right R a


theorem Ring.mul_inverse_left
  (R : Rng)
  (a b : R.G)
:
  R.mul (R.add_inverse a) (b) = R.add_inverse (R.mul a b)
:= by
  apply (RngToAddGroup R).inverse_right_unique
  dsimp
  rw [←R.right_distribute, R.right_add_inverse]
  exact mul_zero_left R b


theorem Ring.left_distribute_sub
  (R : Rng)
  (a b c: R.G)
:
  R.mul a (R.add b (R.add_inverse c)) = R.add (R.mul a b) (R.add_inverse (R.mul a c))
:= by
  rw [R.left_distribute]
  congr
  exact mul_inverse_right R a c

theorem Ring.right_distribute_sub
  (R : Rng)
  (a b c: R.G)
:
  R.mul (R.add a (R.add_inverse b)) c = R.add (R.mul a c) (R.add_inverse (R.mul b c))
:= by
  rw [R.right_distribute]
  congr
  exact mul_inverse_left R b c

class CommutativeRng (R : Rng) where
  mul_commute a b : R.mul a b = R.mul b a

class AssociativeRng (R : Rng) where
  mul_assoc x y z : R.mul (R.mul x y) z = R.mul x (R.mul y z)

structure Ring extends Rng where
  one : G
  left_mul_one x : mul one x = x
  right_mul_one x : mul x one = x

theorem Ring.trivial
  (R : Ring)
  (h : R.one = R.zero)
  (x : R.G)
:
  x = R.zero
:= by
  rw [←R.left_mul_one x]
  rw [h]
  exact mul_zero_left R.toRng x

structure Field extends Ring where
  mul_inverse : G → G


end Algebra
