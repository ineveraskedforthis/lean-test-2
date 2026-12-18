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
  assoc : AssociativeRng (toRng)
  commute : CommutativeRng (toRng)
  mul_inverse (g : G) (h : g ≠ zero) : G
  left_mul_inverse (g : G) (h : g ≠ zero) : mul (mul_inverse g h) g = one
  right_mul_inverse (g : G) (h : g ≠ zero) : mul g (mul_inverse g h) = one

instance (F : Field) : AssociativeRng (F.toRng) := F.assoc
instance (F : Field) : CommutativeRng (F.toRng) := F.commute

structure RingMorphism (H : Ring.{u}) (K : Ring.{v}) where
  compute : H.G → K.G
  add_homo x y : compute (H.add x y) = K.add (compute x) (compute y)
  mul_homo x y : compute (H.mul x y) = K.mul (compute x) (compute y)
  one_homo : compute H.one = K.one

class RingMorphismInjective (f : RingMorphism H K) where
  cancel (x y : H.G) (h : f.compute x = f.compute y) : x = y

theorem RingMorphism.map_zero
  (f : RingMorphism H K)
:
  (f.compute H.zero = K.zero)
:= by
  apply (RngToAddGroup K.toRng).identity_unique_left _ (f.compute H.zero)
  dsimp
  rw [←f.add_homo, H.left_add_zero]


theorem RingMorphism.map_ne_zero
  (f : RingMorphism H K) [f_injective : RingMorphismInjective f]
  (a : H.G) (h : a ≠ H.zero)
:
  (f.compute a ≠ K.zero)
:= by
  false_or_by_contra
  apply h
  apply f_injective.cancel
  rw [RingMorphism.map_zero]
  assumption

-- Definitions of modules and their morphisms

structure RightModule.{u} (R : Ring.{v}) where
  group : GroupAbstract.{u}
  ab : Abelian group
  action : group.G → R.G → group.G
  assoc x y z : action (action x y) z = action x (R.mul y z)
  left_linear x y z : action (group.op x y) z = group.op (action x z) (action y z)
  right_linear x y z : action x (R.add y z) = group.op (action x y) (action x z)

structure RightModuleMorphism
  {R : Ring.{v}}
  (M : RightModule.{u} R)
  (N : RightModule.{t} R)
where
  group : GroupAbstractMorphism M.group N.group
  action_homo x y : group.compute (M.action x y) = N.action (group.compute x) y

class RightModuleMorphismInjective (f : RightModuleMorphism M N) where
  cancel x y (h : f.group.compute x = f.group.compute y) : x = y

structure LeftModule.{u} (R : Ring.{v}) where
  group : GroupAbstract.{u}
  ab : Abelian group
  action : R.G → group.G → group.G
  assoc x y z : action x (action y z) = action (R.mul x y) z
  left_linear x y z : action x (group.op y z) = group.op (action x y) (action x z)
  right_linear x y z : action (R.add x y) z = group.op (action x z) (action y z)

structure LeftModuleMorphism
  {R : Ring.{v}}
  (M : RightModule.{u} R)
  (N : RightModule.{t} R)
where
  group : GroupAbstractMorphism M.group N.group
  action_homo x y : group.compute (M.action x y) = N.action (group.compute x) y

class LeftModuleMorphismInjective (f : RightModuleMorphism M N) where
  cancel x y (h : f.group.compute x = f.group.compute y) : x = y

abbrev RingModule (R : Ring) [assoc : AssociativeRng R.toRng] : RightModule R := {
  group := RngToAddGroup R.toRng
  ab := {
    commute x y := R.add_commute x y
  }
  action x a := R.mul x a
  assoc a b c := assoc.mul_assoc a b c
  left_linear a b c := R.right_distribute a b c
  right_linear a b c := R.left_distribute a b c
}


def Ring.right_mul_action
  (R : Ring)
  [assoc : AssociativeRng R.toRng]
  [comm : CommutativeRng R.toRng]
  (a : R.G)
:
  RightModuleMorphism (RingModule R) (RingModule R)
:= {
  group := {
    compute (x : R.G) := R.mul x a
    homo x y := by
      exact R.right_distribute x y a
  }
  action_homo x y := by
    dsimp
    rw[assoc.mul_assoc, comm.mul_commute y a, ←assoc.mul_assoc]
}

theorem Ring.cancel_mul_right
  (R : Ring)
  [assoc : AssociativeRng R.toRng]
  (a : R.G)
  (b : R.G)
  (hb : R.mul a b = R.one)
  (x y : R.G)
  (h : R.mul x a =  R.mul y a)
:
  x = y
:= by
  rw [← R.right_mul_one x, ← R.right_mul_one y]
  rw [← hb, ← assoc.mul_assoc, ← assoc.mul_assoc]
  rw [h]

theorem Ring.cancel_mul_left
  (R : Ring)
  [assoc : AssociativeRng R.toRng]
  (a : R.G)
  (b : R.G)
  (hb : R.mul b a = R.one)
  (x y : R.G)
  (h : R.mul a x =  R.mul a y)
:
  x = y
:= by
  rw [← R.left_mul_one x, ← R.left_mul_one y]
  rw [← hb, assoc.mul_assoc, assoc.mul_assoc]
  rw [h]

theorem Ring.inverse_unique_left (R : Ring) [AssociativeRng R.toRng] (a : R.G) (b b' : R.G)
  (hb_right : R.mul a b = R.one)
  (hb_left : R.mul b a = R.one)
  (hb'_left : R.mul b' a = R.one)
:
  (b = b')
:= by
  apply Ring.cancel_mul_right R a b hb_right _ _ (by
    rw [hb_left]
    rw [hb'_left]
  )

theorem Ring.inverse_unique_right (R : Ring) [AssociativeRng R.toRng] (a : R.G) (b b' : R.G)
  (hb_right : R.mul a b = R.one)
  (hb_left : R.mul b a = R.one)
  (hb'_right : R.mul a b' = R.one)
:
  (b = b')
:= by
  apply Ring.cancel_mul_left R a b hb_left _ _ (by
    rw [hb_right]
    rw [hb'_right]
  )

theorem RingMorphism.map_inv
  (H : Field.{u}) (K : Field.{v})
  (f : RingMorphism H.toRing K.toRing)
  [RingMorphismInjective f]
  (g : H.G) (h : g ≠ H.zero)
:
  f.compute (H.mul_inverse g h) = K.mul_inverse (f.compute g) (RingMorphism.map_ne_zero f g h)
:= by
  apply Ring.inverse_unique_right K.toRing (f.compute g) _ _ (by
    rw[←f.mul_homo, H.right_mul_inverse, f.one_homo]
  ) (by
    rw[←f.mul_homo, H.left_mul_inverse, f.one_homo]
  ) (by
    apply K.right_mul_inverse
  )

structure RightIdeal (R : Ring.{u}) [AssociativeRng R.toRng] where
  content : RightModule.{v} R
  inclusion : RightModuleMorphism content (RingModule R)


end Algebra
