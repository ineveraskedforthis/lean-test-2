import LeanTest2.Basic.RingAbstract

namespace Algebra
namespace Example


def PredicateRing (X : Type u) : Ring := {
  G := X → Bool
  add f g x := Bool.xor (f x) (g x)
  mul f g x := Bool.and (f x) (g x)
  zero x := Bool.false
  add_inverse f x := (f x)
  right_add_zero f := by
    funext x
    dsimp
    exact Bool.xor_false (f x)
  left_add_zero f := by
    funext x
    dsimp
    exact Bool.false_xor (f x)
  right_add_inverse f := by
    funext x
    dsimp
    rw [Bool.xor_self]
  left_add_inverse f := by
    funext x
    dsimp
    rw [Bool.xor_self]
  add_assoc f g h := by
    funext x
    dsimp
    exact Bool.xor_assoc (f x) (g x) (h x)
  add_commute f g := by
    funext x
    exact Bool.xor_comm (f x) (g x)
  left_distribute f g h := by
    funext x
    dsimp
    exact Bool.and_xor_distrib_left (f x) (g x) (h x)
  right_distribute f g h := by
    funext x
    dsimp
    exact Bool.and_xor_distrib_right (f x) (g x) (h x)
  one x := Bool.true
  left_mul_one f := by
    funext x
    dsimp
    exact Bool.true_and (f x)
  right_mul_one f:= by
    funext x
    dsimp
    exact Bool.and_true (f x)
}


end Example
end Algebra
