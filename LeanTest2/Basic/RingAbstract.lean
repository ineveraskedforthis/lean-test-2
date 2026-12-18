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

abbrev Rng.additive_group (R : Rng) : GroupAbstract := {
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
  apply (R.additive_group).cancel_right _ _ b
  dsimp
  rw [add_lhs_lhs]
  rw [R.left_add_zero]


theorem Ring.mul_inverse_right
  (R : Rng)
  (a b : R.G)
:
  R.mul a (R.add_inverse b) = R.add_inverse (R.mul a b)
:= by
  apply (R.additive_group).inverse_right_unique
  dsimp
  rw [←R.left_distribute, R.right_add_inverse]
  exact mul_zero_right R a


theorem Ring.mul_inverse_left
  (R : Rng)
  (a b : R.G)
:
  R.mul (R.add_inverse a) (b) = R.add_inverse (R.mul a b)
:= by
  apply (R.additive_group).inverse_right_unique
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

def Ring.from_nat (R : Ring) (n : Nat) : R.G :=
  match n with
  | 0 => R.zero
  | k + 1 => R.add (Ring.from_nat R k) R.one

def Ring.from_int (R : Ring) (n : Int) : R.G :=
  match n with
  | Int.ofNat k => R.from_nat k
  | Int.negSucc k => R.add_inverse (R.from_nat (k + 1))

@[simp]
theorem Ring.from_int_of_nat (R : Ring) (n : Nat) :
  R.from_int (n : Int) = R.from_nat n := rfl

@[simp]
theorem Ring.from_int_of_neg_nat (R : Ring) (n : Nat) :
  R.from_int (Int.negSucc n) = R.add_inverse (R.from_nat (n + 1)) := rfl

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
  zero_ne_one : zero ≠ one

instance (F : Field) : AssociativeRng (F.toRng) := F.assoc
instance (F : Field) : CommutativeRng (F.toRng) := F.commute

structure RingMorphism (H : Ring.{u}) (K : Ring.{v}) where
  compute : H.G → K.G
  add_homo x y : compute (H.add x y) = K.add (compute x) (compute y)
  map_mul x y : compute (H.mul x y) = K.mul (compute x) (compute y)
  map_one : compute H.one = K.one

abbrev RingMorphism.to_abelian_additive
  (f : RingMorphism H K)
:
  GroupAbstractMorphism H.additive_group K.additive_group
:= {
  compute x := f.compute x
  homo := f.add_homo
}

class RingMorphismInjective (f : RingMorphism H K) where
  cancel (x y : H.G) (h : f.compute x = f.compute y) : x = y

theorem RingMorphism.map_zero
  (f : RingMorphism H K)
:
  (f.compute H.zero = K.zero)
:= by
  apply (K.additive_group).identity_unique_left _ (f.compute H.zero)
  dsimp
  rw [←f.add_homo, H.left_add_zero]

theorem RingMorphism.kernel_diff
  (f : RingMorphism H K)
  (a b : H.G)
  (h : f.compute a = f.compute b)
:
  f.compute (H.add a (H.add_inverse b)) = K.zero
:= by
  rw [f.add_homo, h, ←f.add_homo, H.right_add_inverse, f.map_zero]

theorem RingMorphism.map_nat
  (f : RingMorphism H K)
  (n : Nat)
:
  f.compute (H.from_nat n) = K.from_nat n
:= by
  match n with
  | 0 => apply RingMorphism.map_zero
  | k + 1 =>
    dsimp [Ring.from_nat]
    rw [f.add_homo, f.map_one]
    congr
    apply RingMorphism.map_nat

theorem RingMorphism.map_int
  (f : RingMorphism H K)
  (n : Int)
:
  f.compute (H.from_int n) = K.from_int n
:= by
  match n with
  | Int.ofNat k =>
    simp_all
    exact map_nat f k
  | Int.negSucc k =>
    simp_all
    rw [← f.map_nat]
    apply f.to_abelian_additive.forward_inverse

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
  group := R.additive_group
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

theorem RingMorphism.preimage_zero_fields
  (H : Field.{u}) (K : Field.{v})
  (f : RingMorphism H.toRing K.toRing)
  (a : H.G) (h : f.compute a = K.zero)
:
  (a = H.zero)
:= by
  if ha : a = H.zero then
    apply ha
  else
    let a_inv := (H.mul_inverse a ha)
    let image_a_inv := (f.compute a_inv)
    have h' : K.mul (f.compute a) (f.compute a_inv) = K.mul K.zero (f.compute a_inv)  := by
      congr
    rw [← f.map_mul, Ring.mul_zero_left, H.right_mul_inverse, f.map_one] at h'
    symm at h'
    have contr := K.zero_ne_one h'
    false_or_by_contra
    assumption

theorem RingMorphism.preimage_one_fields
  (H : Field.{u}) (K : Field.{v})
  (f : RingMorphism H.toRing K.toRing)
  (a : H.G) (h : f.compute a = K.one)
:
  (a = H.one)
:= by
  rw [←f.map_one] at h
  have h_diff :=  f.kernel_diff _ _ h
  have h_preimage := f.preimage_zero_fields _ _ _ h_diff
  have h_preimage_add := (H.additive_group).append_right _ _ H.one h_preimage
  dsimp at h_preimage_add
  rw [H.add_assoc, H.left_add_inverse, H.left_add_zero, H.right_add_zero] at h_preimage_add
  assumption

instance RingMorphism.injective_on_fields
  (H : Field.{u}) (K : Field.{v})
  (f : RingMorphism H.toRing K.toRing)
:
  RingMorphismInjective f
where
  cancel x y h := by
    if x_is_zero : x = H.zero then
      rw [x_is_zero, f.map_zero] at h
      rw [x_is_zero]
      symm
      exact preimage_zero_fields H K f y (id (Eq.symm h))
    else
      have h_append := binary_append_right K.G K.mul _ _ (f.compute (H.mul_inverse x x_is_zero)) h
      rw [← f.map_mul, H.right_mul_inverse, ← f.map_mul, f.map_one] at h_append
      symm at h_append
      have x_is_y := binary_append_right H.G H.mul _ _ x (f.preimage_one_fields _ _ _ h_append)
      rw [H.assoc.mul_assoc, H.left_mul_inverse, H.left_mul_one, H.right_mul_one] at x_is_y
      symm
      assumption

theorem RingMorphism.map_inv
  (H : Field.{u}) (K : Field.{v})
  (f : RingMorphism H.toRing K.toRing)
  (g : H.G) (h : g ≠ H.zero)
:
  f.compute (H.mul_inverse g h) = K.mul_inverse (f.compute g) (RingMorphism.map_ne_zero f g h)
:= by
  apply Ring.inverse_unique_right K.toRing (f.compute g) _ _ (by
    rw[←f.map_mul, H.right_mul_inverse, f.map_one]
  ) (by
    rw[←f.map_mul, H.left_mul_inverse, f.map_one]
  ) (by
    apply K.right_mul_inverse
  )

structure RightIdeal (R : Ring.{u}) [AssociativeRng R.toRng] where
  content : RightModule.{v} R
  inclusion : RightModuleMorphism content (RingModule R)


end Algebra
