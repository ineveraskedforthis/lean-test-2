structure Bijection (X Y : Type _) where
  forward : X → Y
  backward : Y → X
  forward_backward x : forward (backward x) = x
  backward_forward x : backward (forward x) = x

attribute [simp] Bijection.forward_backward
attribute [simp] Bijection.backward_forward

def BijectionCompose (f : Bijection X Y) (g : Bijection Y Z) : Bijection X Z where
  forward x := g.forward (f.forward x)
  backward x := f.backward (g.backward x)
  backward_forward x := by simp
  forward_backward x := by simp

def BijectionIdentity(X : Type _) : Bijection X X where
  forward x := x
  backward x := x
  backward_forward _ := rfl
  forward_backward _ := rfl

def BijectionInverse (f : Bijection X Y) : Bijection Y X where
  forward := f.backward
  backward := f.forward
  backward_forward := f.forward_backward
  forward_backward := f.backward_forward

theorem Bijection.cancel (x y : X) (f : Bijection X Y) (h : f.forward x = f.forward y) : x = y := by
  rw [←f.backward_forward x, ←f.backward_forward y, h]
