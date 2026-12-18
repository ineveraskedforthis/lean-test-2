import LeanTest2.Basic.RingAbstract

namespace Algebra
namespace Example

def RationalField : Field := {
  G := Rat
  add x y := x + y
  mul x y := x * y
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
  mul_inverse x h := x⁻¹
  left_mul_inverse := by apply Rat.inv_mul_cancel
  right_mul_inverse := by apply Rat.mul_inv_cancel
  assoc := {
    mul_assoc a b c := by apply Rat.mul_assoc
  }
  commute  := {
    mul_commute a b := by apply Rat.mul_comm
  }
  zero_ne_one := by exact Rat.ne_of_lt rfl
}


theorem RationalFromNatural
  (a : Nat)
:
  RationalField.from_nat a = (a : Rat)
:= by
  match a with
  | 0 => rfl
  | k + 1 =>
    dsimp [Ring.from_nat]
    rw [RationalFromNatural k]
    dsimp [RationalField]
    rw [Rat.natCast_add]
    rfl

theorem RationalFromInteger
  (a : Int)
:
  RationalField.from_int a = (a : Rat)
:= by
  match a with
  | Int.ofNat k => apply RationalFromNatural
  | Int.negSucc k =>
    dsimp [Ring.from_int]
    rw [RationalFromNatural]
    dsimp [RationalField]
    rfl

-- A course in algebra. Vinberg. Chapter 3. Exercise 5.
theorem RationalSubfield
  (K : Field)
  (ι : RingMorphism K.toRing RationalField.toRing)
:
  ∀ q : RationalField.G, ∃ k : K.G, ι.compute k = q
:= by
  intro q
  rcases q with ⟨ num, den, den_valid, reduced ⟩
  let a := K.from_int num
  let b := K.from_nat den

  have b_image : ι.compute b = (den: Rat) := by
    rw[RingMorphism.map_nat ι]
    exact RationalFromNatural den

  have a_image : ι.compute a = (num: Rat) := by
    rw [ι.map_int]
    exact RationalFromInteger num

  have b_ne_zero : b ≠ K.zero := by
    -- false_or_by_contra
    -- apply den_valid
    -- simp_all
    intro b_is_zero
    rw [b_is_zero] at b_image
    rw [ι.map_zero] at b_image
    dsimp [RationalField] at b_image
    apply den_valid
    symm
    apply Rat.ofNat_eq_ofNat.mp
    apply b_image

  exists K.mul a (K.mul_inverse b b_ne_zero)
  rw [ι.map_mul, ι.map_inv]

  dsimp [RationalField]
  simp_all
  apply Rat.eq_iff_mul_eq_mul.mpr
  rw [Rat.num_mul]
  simp_all
  rw [Int.natAbs_mul, Int.natAbs_sign]
  rw [Int.sign_natCast_of_ne_zero]
  rw [Rat.den_mul]
  simp_all
  rw [Int.sign_natCast_of_ne_zero]
  simp
  congr
  rw [reduced]
  simp
  assumption
  assumption








end Example
end Algebra
