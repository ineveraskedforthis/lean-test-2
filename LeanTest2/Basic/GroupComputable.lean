import LeanTest2.Basic.GroupRaw
import LeanTest2.Basic.GroupAbstract

namespace Algebra

structure ComputableGroup extends GroupRaw where
  [dec : DecidableEq G]
  group_equality : G → G → Prop
  [equiv : Equivalence group_equality]
  op_eq (ha : group_equality a a') (hb : group_equality b b')  : group_equality (op a b) (op a' b')
  inverse_eq (ha : group_equality a a') : group_equality (inverse a) (inverse a')
  right_identity x : group_equality (op x identity) x
  left_identity x : group_equality (op identity x) x
  right_inverse x : group_equality (op x (inverse x)) identity
  left_inverse x : group_equality (op (inverse x) x) identity
  assoc x y z : group_equality (op (op x y) z) (op x (op y z))


def ComputableGroup.toAbstract (CG : ComputableGroup) : GroupAbstract where
  G := Quotient (Setoid.mk CG.group_equality CG.equiv)
  op := Quotient.lift₂ (fun a b => Quotient.mk _ (CG.op a b)) (by
    intro a a' b b' ha hb
    exact Quotient.sound (CG.op_eq ha hb)
  )
  inverse := Quotient.lift (fun a => Quotient.mk _ (CG.inverse a)) (by
    intro a a' ha
    exact Quotient.sound (CG.inverse_eq ha)
  )
  identity := Quotient.mk _ CG.identity
  right_identity x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact Quotient.sound (CG.right_identity a)
  left_identity x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact Quotient.sound (CG.left_identity a)
  right_inverse x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact Quotient.sound (CG.right_inverse a)
  left_inverse x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact Quotient.sound (CG.left_inverse a)
  assoc x y z := by
    refine Quotient.inductionOn x ?_
    intro a
    refine Quotient.inductionOn y ?_
    intro b
    refine Quotient.inductionOn z ?_
    intro c
    exact Quotient.sound (CG.assoc a b c)


structure ComputableGroupMap (A B : ComputableGroup)  where
  compute : A.G → B.G
  eq (x y : A.G) (h : A.group_equality x  y) : B.group_equality (compute x) (compute y)

structure ComputableGroupMorphism (A B : ComputableGroup)  where
  compute : A.G → B.G
  homo x y : B.group_equality (compute (A.op x y) ) (B.op (compute x) (compute y))
  eq (x y : A.G) (h : A.group_equality x  y) : B.group_equality (compute x) (compute y)

structure ComputableGroupBijection (A B : ComputableGroup) where
  forward : ComputableGroupMap A B
  backward : ComputableGroupMap B A
  forward_backward x : B.group_equality (forward.compute (backward.compute x))  x
  backward_forward x : A.group_equality (backward.compute  (forward.compute x)) x

structure ComputableGroupIsomorphism (A B : ComputableGroup) where
  forward : ComputableGroupMorphism A B
  backward : ComputableGroupMorphism B A
  forward_backward x : B.group_equality (forward.compute (backward.compute x))  x
  backward_forward x : A.group_equality (backward.compute  (forward.compute x)) x

def RawShiftRight {A : ComputableGroup} (g : A.G) (x : A.G) := A.op g x

theorem RawShiftRight.respect_group_equality {A : ComputableGroup} (g x y: A.G) (h : A.group_equality x y) :
  A.group_equality (RawShiftRight g x) (RawShiftRight g y) := by
  apply A.op_eq
  apply A.equiv.refl
  assumption

end Algebra
