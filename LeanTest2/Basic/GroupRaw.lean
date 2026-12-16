namespace Algebra

structure GroupRaw where
  G : Type _
  op : G → G → G
  identity : G
  inverse : G → G

end Algebra
