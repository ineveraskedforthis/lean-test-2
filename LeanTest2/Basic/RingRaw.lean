namespace Algebra

structure RingRaw where
  G : Type _
  add : G → G → G
  mul : G → G → G
  zero : G
  add_inverse : G → G

end Algebra
