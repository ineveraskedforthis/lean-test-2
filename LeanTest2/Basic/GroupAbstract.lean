import LeanTest2.Basic.GroupRaw
import LeanTest2.Basic.Bijection
import LeanTest2.Basic.MonoidRaw
import LeanTest2.Basic.MonoidAbstract

namespace Algebra

structure GroupAbstract extends GroupRaw where
  right_identity x : op x identity = x
  left_identity x : op identity x = x
  right_inverse x : op x (inverse x) = identity
  left_inverse x : op (inverse x) x = identity
  assoc x y z : op (op x y) z = op x (op y z)

attribute [simp] GroupAbstract.right_inverse
attribute [simp] GroupAbstract.left_inverse

def GroupAbstract.op_right_bijection (A : GroupAbstract) (g : A.G) : Bijection A.G A.G where
  forward x := A.op x g
  backward x := A.op x (A.inverse g)
  backward_forward x := by simp [A.assoc, A.right_identity]
  forward_backward x := by simp [A.assoc, A.right_identity]

def GroupAbstract.op_left_bijection (A : GroupAbstract) (g : A.G) : Bijection A.G A.G where
  forward x := A.op g x
  backward x := A.op (A.inverse g) x
  backward_forward x := by simp [←A.assoc, A.left_identity]
  forward_backward x := by simp [←A.assoc, A.left_identity]

structure GroupAbstractMorphism (A B : GroupAbstract)  where
  compute : A.G → B.G
  homo x y : compute (A.op x y) = B.op (compute x) (compute y)

def GroupAbstractMorphism.compose (f : GroupAbstractMorphism A B) (g : GroupAbstractMorphism B C) : GroupAbstractMorphism A C where
  compute x := x |> f.compute |> g.compute
  homo x y := by simp [GroupAbstractMorphism.homo]

def GroupAbstractMorphism.identity (A) : GroupAbstractMorphism A A where
  compute x := x
  homo x y := by rfl

structure GroupAbstractIsomorphism (A B : GroupAbstract) where
  forward : GroupAbstractMorphism A B
  backward : GroupAbstractMorphism B A
  forward_backward x : forward.compute (backward.compute x) = x
  backward_forward x : backward.compute (forward.compute x) = x

theorem GroupAbstract.identity_unique_left
  {A : GroupAbstract}
  (candidate : A.G)
  (a : A.G)
  (h : A.op candidate a = a)
:
  candidate = A.identity
:= by
  rw [←A.right_identity candidate, ←A.right_inverse a, ←A.assoc, h]

theorem GroupAbstract.identity_unique_right
  {A : GroupAbstract}
  (candidate : A.G)
  (a : A.G)
  (h : A.op a candidate = a)
:
  candidate = A.identity
:= by
  rw [←A.left_identity candidate, ←A.left_inverse a, A.assoc, h]

theorem GroupAbstract.cancel_right {A : GroupAbstract} (a b c : A.G) (h : A.op a c = A.op b c) : a = b := by
  apply Bijection.cancel _ _ (GroupAbstract.op_right_bijection A c) _
  assumption
theorem GroupAbstract.cancel_left {A : GroupAbstract} (a b c : A.G) (h : A.op c a = A.op c b) : a = b := by
  apply Bijection.cancel _ _ (GroupAbstract.op_left_bijection A c) _
  assumption

theorem GroupAbstract.append_right {A : GroupAbstract} (a b c : A.G) (h : a = b) : A.op a c = A.op b c := by
  congr
theorem GroupAbstract.append_left {A : GroupAbstract} (a b c : A.G) (h : a = b) : A.op c a = A.op c b := by
  congr

theorem GroupAbstract.inverse_right_unique (A : GroupAbstract) (a : A.G) (candidate : A.G) (h : A.op a candidate = A.identity) : candidate = A.inverse a := by
  apply GroupAbstract.cancel_left _ _ (a)
  simp [h]


theorem GroupAbstractMorphism.forward_identity {A B : GroupAbstract} (f : GroupAbstractMorphism A B) : f.compute A.identity = B.identity := by
  apply GroupAbstract.identity_unique_left _ (f.compute A.identity)
  rw [←f.homo, A.left_identity]

theorem GroupAbstractMorphism.forward_inverse {A B : GroupAbstract} (f : GroupAbstractMorphism A B) (a : A.G) : f.compute (A.inverse a) = B.inverse (f.compute a) := by
  apply GroupAbstract.inverse_right_unique
  rw [←f.homo]
  simp [GroupAbstractMorphism.forward_identity]

class Abelian (G : GroupAbstract) where
  commute (a b : G.G) : G.op a b = G.op b a


abbrev SubgroupEquivalence
  (M : GroupAbstract)
  (N : GroupAbstract)
  (i : GroupAbstractMorphism M N)
:
  N.G → N.G → Prop
:=
  fun x y => ∃ m, N.op x (i.compute m) = y

theorem SubgroupEquivalence.is_eqv
  (M : GroupAbstract)
  (N : GroupAbstract)
  (i : GroupAbstractMorphism M N)
:
  Equivalence (SubgroupEquivalence M N i)
where
  refl x := by
    exists M.identity
    rw [i.forward_identity]
    exact N.right_identity x
  symm h := by
    rcases h with ⟨ m, h ⟩
    exists M.inverse m
    rw [GroupAbstractMorphism.forward_inverse]
    generalize q_def : i.compute m = q at *
    apply GroupAbstract.cancel_right _ _ q
    rw [N.assoc, N.left_inverse, N.right_identity]
    symm
    apply h
  trans h1 h2 := by
    rcases h1 with ⟨ m1, d1 ⟩
    rcases h2 with ⟨ m2, d2 ⟩
    exists M.op m1 m2
    rw [i.homo, ←N.assoc, d1, d2]

def SubgroupSetoid
  (M : GroupAbstract)
  (N : GroupAbstract)
  (i : GroupAbstractMorphism M N)
  -- (inj : RightModuleMorphismInjective i)
:
  Setoid N.G
:= {
  r x y := SubgroupEquivalence M N i x y
  iseqv := SubgroupEquivalence.is_eqv M N i
}

end Algebra
