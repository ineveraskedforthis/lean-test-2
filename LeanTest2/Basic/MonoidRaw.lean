namespace Algebra

structure MonoidRaw where
  G : Type _
  op : G → G → G
  identity : G

end Algebra
