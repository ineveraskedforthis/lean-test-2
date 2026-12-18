theorem binary_append_right
  (G : Type u)
  (op : G → G → G)
  (x y a: G)
  (h : x = y)
:
  op x a = op y a
:= by congr

theorem binary_append_left
  (G : Type u)
  (op : G → G → G)
  (x y a: G)
  (h : x = y)
:
  op a x = op a y
:= by congr

theorem right_identity_eq_left_identity
  (G : Type u)
  (op : G → G → G)
  (e₁ : G) (h₁ : ∀ x, op x e₁ = x)
  (e₂ : G) (h₂ : ∀ x, op e₂ x = x)
:
  e₁ = e₂
:= by
  rw[←h₂ e₁]
  apply h₁

theorem right_inverse_cancel
  (G : Type u)
  (op : G → G → G)
  (assoc : ∀ a b c, op (op a b) c = op a (op b c))
  (e : G)
  (he : ∀ x, op x e = x)
  (right_inverse : G → G)
  (op_inverse : ∀ x, op x (right_inverse x) = e)
  (a b c : G)
  (h : op a c = op b c)
:
  a = b
:= by
  rw [←he a, ←op_inverse c, ←assoc, h, assoc, op_inverse, he]

theorem left_inverse_cancel
  (G : Type u)
  (op : G → G → G)
  (assoc : ∀ a b c, op (op a b) c = op a (op b c))
  (e : G)
  (he : ∀ x, op e x = x)
  (left_inverse : G → G)
  (op_inverse : ∀ x, op (left_inverse x) x = e)
  (a b c : G)
  (h : op c a = op c b)
:
  a = b
:= by
  rw [←he a, ←op_inverse c, assoc, h, ←assoc, op_inverse, he]

theorem if_shift_is_trivial_then_identity
  (G : Type u)
  (op : G → G → G)
  (assoc : ∀ a b c, op (op a b) c = op a (op b c))
  (e : G)
  (he_right : ∀ x, op x e = x)
  (he_left : ∀ x, op e x = x)
  (right_inverse : G → G)
  (op_inverse : ∀ x, op x (right_inverse x) = e)
  (candidate : G)
  (x : G)
  (trivial_shift : op candidate x = x)
:
  ∀ g, op candidate g = g
:= by
  intro g
  apply right_inverse_cancel G op assoc e he_right right_inverse op_inverse _ _ (op (right_inverse g) x)
  rw [assoc]
  conv => lhs; arg 2; rw[←assoc, op_inverse]
  conv => rhs; rw[←assoc, op_inverse]
  simp [he_left]
  assumption
