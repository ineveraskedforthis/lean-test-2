import LeanTest2.Basic.MonoidRaw
import LeanTest2.Basic.OperationBinary

namespace Algebra

class MonoidCommute (m : MonoidRaw) where
  commute (a b : m.G) : m.op a b = m.op b a

class MonoidLeftIdentity (m : MonoidRaw) where
  left_identity (a : m.G) : m.op m.identity a = a

class MonoidRightIdentity (m : MonoidRaw) where
  right_identity (a : m.G) : m.op a m.identity = a

class MonoidAssociative (m : MonoidRaw) where
  assoc (a b c : m.G) : m.op (m.op a b) c = m.op a (m.op b c)

class Monoid (m : MonoidRaw)
  extends MonoidLeftIdentity m, MonoidRightIdentity m, MonoidAssociative m

class MonoidCommutative (m : MonoidRaw)
  extends Monoid m, MonoidCommute m

theorem Monoid.left_identity_unique
  {A : MonoidRaw}
  [Monoid A]
  (candidate : A.G)
  (h : ∀ a, A.op candidate a = a)
:
  candidate = A.identity
:= by
  symm
  apply right_identity_eq_left_identity
    A.G A.op
    A.identity MonoidRightIdentity.right_identity
    candidate h

theorem Monoid.right_identity_unique
  {A : MonoidRaw}
  [Monoid A]
  (candidate : A.G)
  (h : ∀ a, A.op a candidate = a)
:
  candidate = A.identity
:= by
  apply right_identity_eq_left_identity
    A.G A.op
    candidate h
    A.identity MonoidLeftIdentity.left_identity

end Algebra
