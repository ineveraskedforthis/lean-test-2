namespace Algebra

structure GroupRaw.{u} where
  G : Type u
  op : G → G → G
  identity : G
  inverse : G → G

end Algebra
