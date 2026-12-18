namespace Algebra

structure RingRaw.{u} where
  G : Type u
  add : G → G → G
  mul : G → G → G
  zero : G
  add_inverse : G → G

end Algebra
