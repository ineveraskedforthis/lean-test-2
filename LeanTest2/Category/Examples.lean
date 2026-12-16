import LeanTest2.Category.Category
import LeanTest2.Basic.GroupAbstract

namespace Category

open Algebra

def GroupCat : Category.Category where
  Obj := GroupAbstract
  Mor := GroupAbstractMorphism
  compose := GroupAbstractMorphism.compose
  compose_identity := GroupAbstractMorphism.identity
  compose_identity_left := by
    simp [
      GroupAbstractMorphism.identity,
      GroupAbstractMorphism.compose
    ]
  compose_identity_right := by
    simp [GroupAbstractMorphism.identity, GroupAbstractMorphism.compose]
  compose_assoc := by
    simp [GroupAbstractMorphism.compose]



end Category
