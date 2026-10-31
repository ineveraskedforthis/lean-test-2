import LeanTest2.Algebra

namespace Category

-- universe u v w u' v' w' u'' v'' w'' u''' v''' w'''

set_option maxHeartbeats 30000
-- set_option diagnostics true
-- set_option trace.Meta.isDefEq true
-- set_option trace.Meta.isDefEq.printTransparency true
-- set_option trace.Meta.Tactic.simp true
-- set_option trace.Elab.definition true
-- set_option trace.Kernel true
set_option backward.isDefEq.respectTransparency true

structure Category.{U_OBJECT, U_MORPHISM} : Type max (U_OBJECT + 1) (U_MORPHISM + 1) where
  Obj : Type U_OBJECT
  Mor : Obj → Obj → Type U_MORPHISM
  compose {a b c : Obj} (x : Mor a b) (y : Mor b c) : Mor a c
  compose_identity (a : Obj) : Mor a a

  compose_identity_left (a : Obj) (b : Obj) (h : Mor a b) : compose (compose_identity a) h = h
  compose_identity_right (a : Obj) (b : Obj) (h : Mor a b) : compose h (compose_identity b) = h
  compose_assoc {a b c d : Obj} (h₁ : Mor a b) (h₂ : Mor b c) (h₃ : Mor c d) : compose (compose h₁ h₂) h₃ = compose h₁ (compose h₂ h₃)



-- attribute [simp] Category.compose_assoc
attribute [simp] Category.compose_identity_left
attribute [simp] Category.compose_identity_right

theorem Category.equal_mor (T : Category) (A B C D : T.Obj) (h : A = B) (h' : C = D) : T.Mor A C = T.Mor B D := by
  simp_all

scoped notation:80 f:80 " ▸" C g:79  => Category.compose C f g

@[ext]
structure Functor.{A_U_OBJ, A_U_MOR, B_U_OBJ, B_U_MOR} (A : Category.{A_U_OBJ, A_U_MOR}) (B : Category.{B_U_OBJ, B_U_MOR}) : Type max A_U_OBJ A_U_MOR B_U_OBJ B_U_MOR where
  obj : A.Obj → B.Obj
  mor {a b} (h : A.Mor a b) : B.Mor (obj a) (obj b)

  mor_compose : mor (A.compose h k) = B.compose (mor h) (mor k)
  mor_identity : mor (A.compose_identity a) = B.compose_identity (obj a)



#print Functor.obj

infix:120 "⥤" => Functor

instance : CoeFun (Functor A B) (fun _ ↦ A.Obj → B.Obj) where
  coe := Functor.obj


theorem Functor.ext'
    (F G : Functor A B)
    (h_obj : ∀ a, F a = G a)
    (h_mor : ∀ a b (f : A.Mor a b), HEq (F.mor f) (G.mor f)) :
    F = G
:= by
  cases F with | mk Fo Fm Fc Fi =>
  cases G with | mk Go Gm Gc Gi =>
  have ho : Fo = Go := funext h_obj
  subst ho
  ext <;> simp
  funext a b f
  apply eq_of_heq
  apply h_mor



attribute [simp] Functor.mor_identity

infix:100 " ↻ " => Functor.mor

@[ext]
structure
  Transformation.{A_U_OBJ, A_U_MOR, B_U_OBJ, B_U_MOR}
  {A : Category.{A_U_OBJ, A_U_MOR}}
  {B : Category.{B_U_OBJ, B_U_MOR}}
  (F : Functor.{A_U_OBJ, A_U_MOR, B_U_OBJ, B_U_MOR} A B)
  (G : Functor.{A_U_OBJ, A_U_MOR, B_U_OBJ, B_U_MOR} A B)
  : Type max A_U_OBJ A_U_MOR B_U_OBJ B_U_MOR where
  data (x : A.Obj) : B.Mor (F x) (G x)
  naturality {a b : A.Obj} (f : A.Mor a b) : B.compose (F.mor f) (data b) = B.compose (data a) (G.mor f)

infix:100 "ₐ " => Transformation.data

theorem Transformation.heq_ext'.{S_OBJ, S_MOR, T_OBJ, T_MOR}
    (S : Category.{S_OBJ, S_MOR})
    (T : Category.{T_OBJ, T_MOR})
    (A : Functor.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T)
    (B : Functor.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T)
    (A' : Functor.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T)
    (B' : Functor.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T)
    (τ : Transformation.{S_OBJ, S_MOR, T_OBJ, T_MOR} A B)
    (ε : Transformation.{S_OBJ, S_MOR, T_OBJ, T_MOR} A' B')
    (hA : A = A')
    (hB : B = B')
    (h : ∀ a, HEq (τ.data a) (ε.data a))
:
    HEq τ ε
:= by
  subst hA
  subst hB
  cases A with
  | mk Ao Am Ac Ai
  cases B with
  | mk Bo Bm Bc Bi
  cases τ with
  | mk τo τn
  cases ε with
  | mk εo εn
  simp_all
  funext x
  apply h


theorem Transformation.if_eq
  {A B : Category}
  {F F' : Functor A B} (h h' : Transformation F F') (both_eq : h = h') (x : A.Obj)
:
  h.data x = h'.data x
:= by
  exact ((fun a => congrFun a x) ∘ congrArg data) both_eq

-- theorem Transformation.eq_if
--   {A B : Category}
--   {F F' : Functor A B} (h h' : Transformation F F') (data_eq : ∀ x : A.Obj, h.data x = h'.data x)
-- :
--   h = h'
-- := by
--   ext x

@[reducible]
def FunctorCompose.{A_OBJ, A_MOR, B_OBJ, B_MOR, C_OBJ, C_MOR}
  (F : Functor.{A_OBJ, A_MOR, B_OBJ, B_MOR} A B)
  (G : Functor.{B_OBJ, B_MOR, C_OBJ, C_MOR} B C)
: Functor.{A_OBJ, A_MOR, C_OBJ, C_MOR} A C where
  obj x := G (F x)
  mor x := G.mor (F.mor x)

  mor_compose := by simp [F.mor_compose, G.mor_compose]
  mor_identity := by simp

-- @[simp]
theorem FunctorCompose.action (F : Functor A B) (G : Functor B C) {a b : A.Obj} (f : A.Mor a b)
  : (FunctorCompose F G).mor f = G.mor (F.mor f) := rfl

infix:100 " ∘ᶠ " => FunctorCompose

@[reducible]
def IdentityFunctor (C : Category) : Functor C C where
  obj x := x
  mor f := f
  mor_compose := rfl
  mor_identity := rfl

def FunctorActionOnTransformation.{A_OBJ, A_MOR, B_OBJ, B_MOR, C_OBJ, C_MOR}
  {A : Category.{A_OBJ, A_MOR}}
  {B : Category.{B_OBJ, B_MOR}}
  {C : Category.{C_OBJ, C_MOR}}
  {G : Functor.{A_OBJ, A_MOR, B_OBJ, B_MOR} A B}
  {H : Functor.{A_OBJ, A_MOR, B_OBJ, B_MOR} A B}
  (τ : Transformation G H)
  (F : Functor B C)
  : Transformation (G ∘ᶠF) (H ∘ᶠF) where
  data x := F.mor (τ.data x)
  naturality f := by simp [FunctorCompose]; rw [←F.mor_compose, τ.naturality, F.mor_compose]

@[reducible]
def TransformationCompose
  {A : Category.{u, v}}
  {B : Category.{u', v'}}
  {F G H: Functor A B}
  (τ : Transformation F G)
  (μ : Transformation G H)
  : Transformation F H where
  data x := B.compose (τ.data x) (μ.data x)
  naturality (f) := by rw [←B.compose_assoc, τ.naturality, B.compose_assoc, μ.naturality, ←B.compose_assoc]



theorem TransformationCompose.apply
  {A : Category.{u, v}}
  {B : Category.{u', v'}}
  {F G H: Functor A B}
  (τ : Transformation F G)
  (μ : Transformation G H)
  (q : A.Obj)
  :
  B.compose (τ.data q) (μ.data q) = (TransformationCompose τ μ).data q
  := rfl

theorem FunctorActionOnTransformation.compose.{A_OBJ, A_MOR, B_OBJ, B_MOR, C_OBJ, C_MOR}
  {A : Category.{A_OBJ, A_MOR}}
  {B : Category.{B_OBJ, B_MOR}}
  {C : Category.{C_OBJ, C_MOR}}
  {G : Functor.{A_OBJ, A_MOR, B_OBJ, B_MOR} A B}
  {H : Functor.{A_OBJ, A_MOR, B_OBJ, B_MOR} A B}
  {K : Functor.{A_OBJ, A_MOR, B_OBJ, B_MOR} A B}
  (τ : Transformation G H)
  (ε : Transformation H K)
  (F : Functor B C)
  : FunctorActionOnTransformation (TransformationCompose τ ε) F
    = TransformationCompose (FunctorActionOnTransformation τ F) (FunctorActionOnTransformation ε F)
  :=
by
  simp [TransformationCompose, FunctorActionOnTransformation, Functor.mor_compose]
  -- rfl

@[reducible]
def TransformationIdentity (F : Functor A B) : Transformation F F where
  data x := B.compose_identity (F x)
  naturality := by simp

structure NaturalEquivalence
  {A : Category.{u, v}}
  {B : Category.{u', v'}}
  (F G: Functor A B)
where
  forward : Transformation F G
  backward : Transformation G F
  forward_backward : TransformationCompose forward backward = TransformationIdentity F
  backward_forward : TransformationCompose backward forward = TransformationIdentity G

@[simp]
theorem FunctorActionOnTransformation.identity
  {G : Functor A B}
  (F : Functor B C)
  : FunctorActionOnTransformation (TransformationIdentity G) F
    = TransformationIdentity (FunctorCompose G F)
  :=
by
  simp [TransformationIdentity, FunctorActionOnTransformation]
  -- rfl


def TransformationConsumeFunctor
  {A : Category.{u, v}}
  {B : Category.{u', v'}}
  {C : Category.{u'', v''}}
  {G H : Functor B C} (F : Functor A B) (τ : Transformation G H)
  : Transformation (F ∘ᶠG) (F ∘ᶠH) where
  data x := τ.data (F x)
  naturality f := by simp [FunctorCompose]; rw [τ.naturality]

theorem TransformationConsumeFunctor.compose
  {A : Category.{u, v}}
  {B : Category.{u', v'}}
  {C : Category.{u'', v''}}
  {G H K: Functor B C}
  (F : Functor A B)
  (τ : Transformation G H)
  (η : Transformation H K)
  :
  TransformationConsumeFunctor F (TransformationCompose τ η)
  =
  TransformationCompose (TransformationConsumeFunctor F τ) (TransformationConsumeFunctor F η)
  :=
by
  simp [TransformationConsumeFunctor, TransformationCompose]
  -- rfl

@[reducible]
def FunctorCategory.{S_OBJ, S_MOR, T_OBJ, T_MOR}
  (S :  Category.{S_OBJ, S_MOR})
  (T :  Category.{T_OBJ, T_MOR})
  : Category.{max S_OBJ S_MOR T_OBJ T_MOR, max S_OBJ S_MOR T_OBJ T_MOR}
where
-- Category.{max u v u' v', max u v u' v'} where
  Obj := Functor.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T
  Mor A B := Transformation.{S_OBJ, S_MOR, T_OBJ, T_MOR} A B
  compose := TransformationCompose
  compose_identity := TransformationIdentity

  compose_identity_left := by simp [TransformationCompose]
  compose_identity_right := by simp [TransformationCompose]
  compose_assoc (s t u) := by simp [TransformationCompose, T.compose_assoc]

def FunctorCategory.Obj.of.{S_OBJ, S_MOR, T_OBJ, T_MOR}
  {S :  Category.{S_OBJ, S_MOR}}
  {T :  Category.{T_OBJ, T_MOR}}
  (F : Functor.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T)
  :
  (FunctorCategory S T).Obj
  := F

def FunctorCategory.Mor.of.{S_OBJ, S_MOR, T_OBJ, T_MOR}
  {S :  Category.{S_OBJ, S_MOR}}
  {T :  Category.{T_OBJ, T_MOR}}
  {F : Functor.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T}
  {G : Functor.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T}
  (a : Transformation F G)
  : (FunctorCategory.{S_OBJ, S_MOR, T_OBJ, T_MOR} S T).Mor F G := a

theorem TransformationCompose'.apply
  {F G H: Functor A B}
  (τ : Transformation F G)
  (μ : Transformation G H)
  (q : A.Obj)
  :
  B.compose (τ.data q) (μ.data q) = ((FunctorCategory A B).compose τ μ).data q
  := rfl


infix:60 "∶" => FunctorCategory

@[simp]
def Identity {C : Category} (X : C.Obj) := C.compose_identity X

-- def Compose {C : A∶B} ()

notation  " 𝟙" => Category.compose_identity

notation " 𝟙ₜ" => TransformationIdentity

theorem FunctorActionOnTransformation.identity'
  {G : (A∶B).Obj}
  (F : B ⥤ C)
  : FunctorActionOnTransformation (𝟙 _ G) F
    = 𝟙ₜ (FunctorCompose G F)
  :=
by
  simp [FunctorActionOnTransformation, FunctorCategory]
  -- apply FunctorActionOnTransformation.identity

theorem TransformationConsumeFunctor.identity
  {G : B ⥤ C} (F : A ⥤ B)
  : TransformationConsumeFunctor F ((B∶C).compose_identity G) = (A∶C).compose_identity (FunctorCompose F G)
  := rfl

def Associator.{A_OBJ, A_MOR, B_OBJ, B_MOR, C_OBJ, C_MOR, D_OBJ, D_MOR}
  {F : Functor.{A_OBJ, A_MOR, B_OBJ, B_MOR} A B}
  {G : Functor.{B_OBJ, B_MOR, C_OBJ, C_MOR} B C}
  {H : Functor.{C_OBJ, C_MOR, D_OBJ, D_MOR} C D} :
  Transformation (FunctorCompose (FunctorCompose F G) H) (FunctorCompose F (FunctorCompose G H)) where
  data q := D.compose_identity _
  naturality := by
    intro a b f
    simp [FunctorCompose]

macro "catsimp" : tactic => `(tactic|
  (simp [
      TransformationConsumeFunctor.identity,
      FunctorActionOnTransformation.identity',
      Identity,
      TransformationIdentity,
      FunctorCategory, FunctorCategory.Mor.of, FunctorCategory.Obj.of,
      TransformationConsumeFunctor,
      FunctorActionOnTransformation.identity,
      TransformationCompose,
      FunctorActionOnTransformation,
      IdentityFunctor,
      FunctorCompose,
      Functor.mor_compose,
      Associator,
      Transformation.naturality
  ])
)

macro "catdsimp" : tactic => `(tactic|
  (dsimp only [
      TransformationConsumeFunctor.identity,
      FunctorActionOnTransformation.identity',
      Identity,
      TransformationIdentity,
      FunctorCategory,
      TransformationConsumeFunctor,
      FunctorActionOnTransformation.identity,
      TransformationCompose,
      FunctorActionOnTransformation,
      IdentityFunctor,
      FunctorCompose,
      Functor.mor_compose,
      Associator,
      Transformation.naturality
  ])
)

macro "catsimp_all" : tactic => `(tactic|
  (simp_all [
      TransformationConsumeFunctor.identity,
      FunctorActionOnTransformation.identity',
      Identity,
      TransformationIdentity,
      FunctorCategory,
      TransformationConsumeFunctor,
      FunctorActionOnTransformation.identity,
      TransformationCompose,
      FunctorActionOnTransformation,
      IdentityFunctor,
      FunctorCompose,
      Functor.mor_compose,
      Associator,
      Transformation.naturality
  ])
)

structure Category2' : Type max max (u + 2) (v + 2) (w+1) where
  C : Category.{u, v}

  Cell {a b : C.Obj} : C.Mor a b → C.Mor a b → Type w

  cell_id {a b : C.Obj} (f : C.Mor a b) : Cell f f

  vcomp {x y : C.Obj} {a b c : C.Mor x y} (τ : Cell a b) (ε : Cell b c) : Cell a c
  hcomp {a b c : C.Obj} {f g : C.Mor a b} {h k : C.Mor b c} : Cell f g → Cell h k → Cell (C.compose f h) (C.compose g k)
  whisker_arg { a b c } {F G : C.Mor b c} (H : C.Mor a b) (τ : Cell F G) : Cell (C.compose H F) (C.compose H G)
  whisker_apply { a b c } {F G : C.Mor a b} (τ : Cell F G) (H : C.Mor b c) : Cell (C.compose F H) (C.compose G H)
  vcomp_assoc  (τ : Cell a b) (ε : Cell b c) (η : Cell c d) : vcomp (vcomp τ ε) η = vcomp τ (vcomp ε η)
  vcomp_id_right {F : C.Mor A B} (τ : Cell G F) : vcomp τ (cell_id F) = τ
  vcomp_id_left {G : C.Mor A B} (τ : Cell G F) : vcomp (cell_id G) τ = τ

  associator {a b c d : C.Obj} (G : C.Mor a b) (F : C.Mor b c) (H : C.Mor c d)
    : Cell (C.compose (C.compose G F) H) (C.compose G (C.compose F H))
  associator_is_id {a b c d : C.Obj} (G : C.Mor a b) (F : C.Mor b c) (H : C.Mor c d)
    : associator G F H ≍ cell_id (C.compose G (C.compose F H))

  hcomp_assoc {f g : C.Mor a b} {h k : C.Mor b c} {s t : C.Mor c d} (τ : Cell f g) (ε : Cell h k) (η : Cell s t) :
    vcomp  (hcomp (hcomp τ ε) η) (associator g k t) = vcomp (associator f h s) (hcomp τ (hcomp ε η))
  hcomp_id_id {f : C.Mor a b} {g : C.Mor b c} : hcomp (cell_id f) (cell_id g) = cell_id (C.compose f g)
  hcomp_id_left {F G : C.Mor A B} (τ : Cell F G) : hcomp (cell_id (C.compose_identity A)) τ = whisker_arg _ τ
  hcomp_id_right  {F G : C.Mor A B} (τ : Cell F G) : hcomp τ (cell_id (C.compose_identity B)) = whisker_apply τ _

  interchange : hcomp (vcomp τ ε) (vcomp η μ) = vcomp (hcomp τ η) (hcomp ε μ)

  whisker_arg_to_hcomp {a b c : C.Obj} (H : C.Mor a b) {Q W : C.Mor b c} (τ : Cell Q W) : whisker_arg H τ = hcomp (cell_id H) τ
  whisker_apply_to_hcomp   {a b c : C.Obj} {Q W : C.Mor a b} (τ : Cell Q W)  (H : C.Mor b c) : whisker_apply τ H = hcomp τ (cell_id H)


structure Category2.{OBJ, MOR, CELL} : Type max max (OBJ + 2) (MOR + 2) (CELL + 1) where
  C : Category.{OBJ, MOR}

  Cell {a b : C.Obj} : C.Mor a b → C.Mor a b → Type CELL

  cell_id {a b : C.Obj} (f : C.Mor a b) : Cell f f

  vcomp {x y : C.Obj} {a b c : C.Mor x y} (τ : Cell a b) (ε : Cell b c) : Cell a c
  vcomp_assoc  (τ : Cell a b) (ε : Cell b c) (η : Cell c d) : vcomp (vcomp τ ε) η = vcomp τ (vcomp ε η)
  vcomp_id_right {F : C.Mor A B} (τ : Cell G F) : vcomp τ (cell_id F) = τ
  vcomp_id_left {G : C.Mor A B} (τ : Cell G F) : vcomp (cell_id G) τ = τ


  -- Use functor on the argument of transformation
  whisker_arg { a b c } {F G : C.Mor b c} (H : C.Mor a b) (τ : Cell F G) : Cell (C.compose H F) (C.compose H G)
  -- Apply functor to transformation
  whisker_apply { a b c } {F G : C.Mor a b} (τ : Cell F G) (H : C.Mor b c) : Cell (C.compose F H) (C.compose G H)

  --  id transformation is id tranformation on image of any functor
  whisker_arg_id { a b c } { f : C.Mor a b } { g : C.Mor b c } : whisker_arg f (cell_id g) = cell_id (C.compose f g)
  -- Functors map id tranformation to id transformation
  whisker_apply_id { a b c } { f : C.Mor a b } { g : C.Mor b c } : whisker_apply (cell_id f) g = cell_id (C.compose f g)

  -- Composition of transformations agree on images of functors
  vcomp_whisker_arg { a b c } { f : C.Mor a b } { g h i : C.Mor b c } ( η : Cell g h ) ( θ : Cell h i ) : vcomp (whisker_arg f η) (whisker_arg f θ) = whisker_arg f (vcomp η θ)
  -- Functors are functorial on transformations
  vcomp_whisker_apply  { a b c } { g h i : C.Mor a b } { f : C.Mor b c } ( η : Cell g h ) ( θ : Cell h i ) : vcomp (whisker_apply η f) (whisker_apply θ f) = whisker_apply (vcomp η θ) f

  -- Trivial associator: required because types of functor compositions are not trivailly equal
  associator {a b c d : C.Obj} (G : C.Mor a b) (F : C.Mor b c) (H : C.Mor c d)
    : Cell (C.compose (C.compose G F) H) (C.compose G (C.compose F H))
  associator_is_id {a b c d : C.Obj} (G : C.Mor a b) (F : C.Mor b c) (H : C.Mor c d)
    : associator G F H ≍ cell_id (C.compose G (C.compose F H))

  -- Associativity of adding functors to arguments of natural transformation
  whisker_arg_assoc { a b c d } { f : C.Mor a b } { g : C.Mor b c } { h i : C.Mor c d } ( η : Cell h i)
    : vcomp (whisker_arg (C.compose f g) η) (associator f g i) = vcomp (associator f g h) (whisker_arg f (whisker_arg g η))
  -- Associativity of applying functors
  whisker_apply_assoc { a b c d } { f g : C.Mor a b } ( h : C.Mor b c ) ( i : C.Mor c d ) ( η : Cell f g)
    : vcomp (associator f h i) (whisker_apply η (C.compose h i)) = vcomp (whisker_apply (whisker_apply η h) i) (associator g h i)
  -- Functors applied to the argument and to the natural transformation itself do not interfere with each other
  whisker_assoc { a b c d } { f : C.Mor a b } { g h : C.Mor b c } { i : C.Mor c d } ( η : Cell g h )
    : vcomp (associator f g i) (whisker_arg f (whisker_apply η i)) = vcomp (whisker_apply (whisker_arg f η) i) (associator f h i)

  --  Cells are natural transformations and commute between each other
  cell_natural { a b c } { f g : C.Mor a b} { h i : C.Mor b c } ( η : Cell f g ) ( θ : Cell h i )
    : vcomp (whisker_apply η h) (whisker_arg g θ) = vcomp (whisker_arg f θ) (whisker_apply η i)

-- def Cat2'.{OBJ, MOR} : Category2'.{(max (OBJ + 1) (MOR + 1)), max OBJ MOR, max OBJ MOR} where
--   C := {
--     Obj := Category.{OBJ, MOR}
--     Mor := Functor.{u, v, u, v}
--     compose := FunctorCompose
--     compose_identity := IdentityFunctor
--     compose_identity_left := by simp [FunctorCompose]
--     compose_identity_right := by simp [FunctorCompose]
--     compose_assoc := by simp [FunctorCompose]
--   }
--   Cell := Transformation
--   cell_id := TransformationIdentity
--   vcomp := TransformationCompose
--   hcomp
--     {A B C} {F G : Functor A B} {F' G' : Functor B C}
--     (τ : Transformation F G) (ε : Transformation F' G')
--     := TransformationCompose (FunctorActionOnTransformation τ F') (TransformationConsumeFunctor G ε)
--   whisker_arg := TransformationConsumeFunctor
--   whisker_apply := FunctorActionOnTransformation

--   associator G F H := Associator
--   associator_is_id := by
--     intro a b c d G F H
--     simp [Associator]
--     -- apply Transformation.heq_ext' <;> try rfl
--     -- intro object
--     -- rfl

--   vcomp_assoc := by
--     intro x y f b c d τ ε η
--     simp [TransformationCompose]
--     funext object
--     apply y.compose_assoc
--   vcomp_id_left := by
--     intro A B F G τ
--     simp [TransformationCompose, TransformationIdentity]
--   vcomp_id_right := by
--     intro A B F G τ
--     simp [TransformationCompose, TransformationIdentity]

--   hcomp_assoc := by
--     intro a b c d f g h k s t τ ε η
--     simp [TransformationCompose, Associator, FunctorActionOnTransformation, TransformationConsumeFunctor, FunctorCompose, Functor.mor_compose]
--     funext object
--     exact d.compose_assoc (s ↻ (h ↻ (τ ₐ object))) (s ↻ (ε ₐ g object)) (η ₐ k (g object))
--   hcomp_id_id := by
--     intro a b c f g
--     simp [TransformationCompose, TransformationConsumeFunctor, TransformationIdentity, FunctorActionOnTransformation]
--     -- ext object
--     -- exact c.compose_identity_left _ _ _
--   hcomp_id_left := by
--     intro a b c f g
--     simp [TransformationCompose, TransformationConsumeFunctor, TransformationIdentity, FunctorActionOnTransformation]
--     -- ext object
--     -- simp
--     -- exact b.compose_identity_left _ _ _
--   hcomp_id_right := by
--     intro a b c f g
--     unfold TransformationCompose TransformationConsumeFunctor TransformationIdentity FunctorActionOnTransformation
--     ext object
--     simp
--     -- exact b.compose_identity_right _ _ _

--   interchange := by
--     intro x y z w τ q ε t e r η a μ
--     unfold TransformationCompose TransformationConsumeFunctor FunctorActionOnTransformation FunctorCompose
--     ext object
--     dsimp only [Transformation.data]
--     rw [Functor.mor_compose]
--     rw [t.compose_assoc, t.compose_assoc]
--     apply congrArg
--     rw [←t.compose_assoc, ←t.compose_assoc]
--     congr 1
--     exact η.naturality (ε ₐ object)

--   whisker_apply_to_hcomp := by
--     intro x y z w τ q H
--     unfold FunctorActionOnTransformation TransformationIdentity TransformationCompose TransformationConsumeFunctor
--     ext X
--     exact Eq.symm (z.compose_identity_right ((w ∘ᶠ H) X) ((τ ∘ᶠ H) X) (H ↻ (q ₐ X)))

--   whisker_arg_to_hcomp := by
--     intros
--     simp [
--       FunctorActionOnTransformation, TransformationIdentity, TransformationCompose, TransformationConsumeFunctor
--     ]
--     -- ext X;
--     -- (expose_names;
--       -- exact Eq.symm (c.compose_identity_left ((H ∘ᶠ Q) X) ((H ∘ᶠ W) X) (τ ₐ H X)))

@[reducible]
def Cat2CatData.{OBJ, MOR} : Category.{max (OBJ + 1) (MOR + 1), max OBJ MOR} where
  Obj := Category.{OBJ, MOR}
  Mor := Functor.{OBJ, MOR, OBJ, MOR}
  compose := FunctorCompose
  compose_identity := IdentityFunctor
  compose_identity_left a b h := by
    unfold IdentityFunctor FunctorCompose
    dsimp
  compose_identity_right := by simp [FunctorCompose]
  compose_assoc := by simp [FunctorCompose]


-- @[implicit_reducible]
def Cat2.{OBJ, MOR} : Category2.{(max (OBJ + 1) (MOR + 1)), max OBJ MOR, max OBJ MOR} where
  C := Cat2CatData.{OBJ, MOR}
  Cell := Transformation.{OBJ, MOR, OBJ, MOR}
  cell_id := TransformationIdentity
  vcomp := TransformationCompose
  whisker_arg := TransformationConsumeFunctor
  whisker_apply := FunctorActionOnTransformation

  associator G F H := Associator.{OBJ, MOR, OBJ, MOR, OBJ, MOR, OBJ, MOR}
  associator_is_id := by
    intro a b c d G F H
    simp [Associator]
    -- apply Transformation.heq_ext' <;> try rfl
    -- intro object
    -- rfl

  vcomp_assoc := by
    intro x y f b c d τ ε η
    simp [TransformationCompose]
    -- apply Transformation.ext
    funext object
    apply y.compose_assoc
  vcomp_id_left := by catsimp
  vcomp_id_right := by catsimp
  whisker_arg_id := by catsimp
  whisker_apply_id := by catsimp
  vcomp_whisker_arg := by catsimp
  vcomp_whisker_apply := by catsimp;
  whisker_arg_assoc := by catsimp
  whisker_apply_assoc := by catsimp
  whisker_assoc := by catsimp
  cell_natural := by catsimp

-- attribute [implicit_reducible] Cat2.C

-- def Composition (C : Cat2.C.Obj) (T : Cat2.C.Obj) (S : Cat2.C.Obj) : ((C∶T)∶((T∶S)∶(C∶S))).Obj := FunctorComposition C T S

-- macro "discharge" : tactic => `(tactic|
--   (try ext <;> simp [
--     TransformationCompose,
--     TransformationIdentity,
--     FunctorActionOnTransformation,
--     TransformationConsumeFunctor,
--     FunctorCompose,
--     Functor.mor_compose,
--     Functor.mor_identity,
--     Cat2.interchange,
--     Cat2.hcomp_id_left,
--     Cat2.hcomp_id_right
--     ] <;> try rfl
--   )
-- )


-- u v
-- Cat2.C.Obj -> u
-- Cat2.C.Mor -> v
-- Functor Cat2.C.Obj Cat2.C.Obj -> max u v

@[reducible]
def ULiftCategory.{A_OBJ, A_MOR, RES_OBJ, RES_MOR}
  (A : Cat2.{A_OBJ, A_MOR}.C.Obj)
:
  Cat2.{max A_OBJ RES_OBJ, max A_MOR RES_MOR}.C.Obj
:= {
  Obj := ULift.{RES_OBJ, A_OBJ} A.Obj
  Mor a b := ULift.{RES_MOR, A_MOR} (A.Mor a.down b.down)
  compose f g := ULift.up (A.compose f.down g.down)
  compose_identity a := ULift.up (A.compose_identity a.down)
  compose_identity_left a b h := by cases A <;> simp_all
  compose_identity_right := by cases A <;> simp_all
  compose_assoc := by simp [A.compose_assoc]
}

@[reducible]
def ULiftFunctor.{A_OBJ, A_MOR, B_OBJ, B_MOR, AL_OBJ, AL_MOR, BL_OBJ, BL_MOR}
  {A : Category.{A_OBJ, A_MOR}}
  {B : Category.{B_OBJ, B_MOR}}
  (F : Functor A B)
:
  (
    Functor
    (ULiftCategory.{A_OBJ, A_MOR, AL_OBJ, AL_MOR} A)
    (ULiftCategory.{B_OBJ, B_MOR, BL_OBJ, BL_MOR} B)
  )
:= {
  obj x := ULift.up (F.obj x.down)
  mor f := ULift.up (F.mor f.down)
  mor_compose := by
    cases F <;> simp_all
  mor_identity := by
    cases F <;> simp_all
}

def ULiftTransformation.{A_OBJ, A_MOR, B_OBJ, B_MOR, AL_OBJ, AL_MOR, BL_OBJ, BL_MOR}
  {A : Category.{A_OBJ, A_MOR}}
  {B : Category.{B_OBJ, B_MOR}}
  {F G : Functor A B}
  (τ : Transformation F G)
:
  Transformation
  (ULiftFunctor.{A_OBJ, A_MOR, B_OBJ, B_MOR, AL_OBJ, AL_MOR, BL_OBJ, BL_MOR} F)
  (ULiftFunctor.{A_OBJ, A_MOR, B_OBJ, B_MOR, AL_OBJ, AL_MOR, BL_OBJ, BL_MOR} G)
:= {
  data x := ULift.up (τ.data x.down)
  naturality := by
    cases τ <;> simp_all
}

def Cat2.C.Obj.of.{A_OBJ, A_MOR}
  (A : Category.{A_OBJ, A_MOR}) : Cat2.C.Obj := A

def Cat2.C.Mor.of.{A_OBJ, A_MOR, B_OBJ, B_MOR}
  {A : Category.{A_OBJ, A_MOR}}
  {B : Category.{B_OBJ, B_MOR}}
  (F : Functor A B)
  :
  Cat2.{max A_OBJ B_OBJ, max A_MOR B_MOR}.C.Mor
  (Cat2.C.Obj.of (ULiftCategory.{A_OBJ, A_MOR, max A_OBJ B_OBJ, max A_MOR B_MOR} A))
  (Cat2.C.Obj.of (ULiftCategory.{B_OBJ, B_MOR, max A_OBJ B_OBJ, max A_MOR B_MOR} B))
:=
  ULiftFunctor F

instance : Coe (Cat2.C.Mor A B) (Functor A B) where
  coe f := f

instance : Coe (Cat2.C.Obj) (Category) where
  coe f := f




structure StrictFunctor2.{A_OBJ, A_MOR, A_CELL, B_OBJ, B_MOR, B_CELL}
  (a : Category2.{A_OBJ, A_MOR, A_CELL})
  (b : Category2.{B_OBJ, B_MOR, B_CELL})
: Type max (A_OBJ + 1) (A_MOR + 1) (A_CELL + 1) (B_OBJ + 1) (B_MOR + 1) (B_CELL + 1) where
  functor1 : Functor.{A_OBJ, A_MOR, B_OBJ, B_MOR} a.C b.C
  cell { α β : a.C.Obj } { f g : a.C.Mor α β } : a.Cell f g → b.Cell (functor1.mor f) (functor1.mor g)
  cell_vcomp { α β : a.C.Obj } { f g h : a.C.Mor α β } { τ : a.Cell f g } { ε : a.Cell g h } :
    cell (a.vcomp τ ε) = b.vcomp (cell τ) (cell ε)

def ComposeStrictFunctor2.{A_OBJ, A_MOR, A_CELL, B_OBJ, B_MOR, B_CELL, C_OBJ, C_MOR, C_CELL}
  {a : Category2.{A_OBJ, A_MOR, A_CELL}}
  {b : Category2.{B_OBJ, B_MOR, B_CELL}}
  {c : Category2.{C_OBJ, C_MOR, C_CELL}}
  (f : StrictFunctor2 a b)
  (g : StrictFunctor2 b c)
  : StrictFunctor2 a c
:= {
  functor1 := FunctorCompose f.functor1 g.functor1
  cell x := x |> f.cell |> g.cell
  cell_vcomp := by
    intros
    rw [f.cell_vcomp, g.cell_vcomp]
}

def ULift2.{A_OBJ, A_MOR, B_OBJ, B_MOR}
  : StrictFunctor2 Cat2.{A_OBJ, A_MOR} Cat2.{max A_OBJ B_OBJ, max A_MOR B_MOR}
:= {
  functor1 := {
    obj := ULiftCategory
    mor := ULiftFunctor
    mor_compose := by
      intro α β α_to_β γ β_to_γ
      dsimp [ULiftFunctor, Cat2]
    mor_identity := by
      intros
      dsimp [ULiftFunctor, Cat2]
  }
  cell := ULiftTransformation
  cell_vcomp := by
      intros
      dsimp [ULiftTransformation, ULiftFunctor, Cat2]
}


-- def Exp (A : Cat2.{u, v}.C.Obj) (B : Cat2.{u', v'}.C.Obj) : Cat2.{max u u' v v', max u u' v v'}.C.Obj := {
--   Obj := Cat2.{max u u', max v v'}.C.Mor (ULiftCategory A) (ULiftCategory B)
--   Mor F G := Cat2.{max u u', max v v'}.Cell F G
--   compose := Cat2.vcomp
--   compose_identity := Cat2.cell_id
--   compose_identity_left a b h := by exact Cat2.vcomp_id_left h
--   compose_identity_right a b h := by exact Cat2.vcomp_id_right h
--   compose_assoc := by exact Cat2.vcomp_assoc
-- }


macro "cat2simp" : tactic => `(tactic|
  (simp [
      -- ULiftCategory,
      Category2.associator_is_id,
      Category2.cell_natural,
      Category2.vcomp_assoc,
      Category2.vcomp_id_left,
      Category2.vcomp_id_right,
      Category2.vcomp_whisker_apply,
      Category2.vcomp_whisker_arg,
      Category2.whisker_apply_assoc,
      Category2.whisker_arg_assoc,
      Category2.whisker_assoc,
      Category2.whisker_apply_id,
      Category2.whisker_arg_id,
      -- Exp,
  ] <;> try rfl)
)


-- infix:120 " ⟶ " => Exp

def FunctorComposition.{A_OBJ, A_MOR, B_OBJ, B_MOR, C_OBJ, C_MOR}
  (A : Category.{A_OBJ, A_MOR})
  (B : Category.{B_OBJ, B_MOR})
  (C : Category.{C_OBJ, C_MOR})
  :
  Functor.{
    max A_OBJ B_OBJ A_MOR B_MOR,
    max A_OBJ B_OBJ A_MOR B_MOR,
    max A_OBJ A_MOR B_OBJ B_MOR C_OBJ C_MOR,
    max A_OBJ A_MOR B_OBJ B_MOR C_OBJ C_MOR
  } (FunctorCategory.{A_OBJ, A_MOR, B_OBJ, B_MOR} A B)
    ((B∶C)∶(A∶C)) where
  obj F := {
    obj G := FunctorCompose F G
    mor τ := TransformationConsumeFunctor F τ
    mor_compose := by
      intro a b f c h
      apply TransformationConsumeFunctor.compose
    mor_identity := by
      intro G
      apply TransformationConsumeFunctor.identity
  }
  mor {S T} τ := {
    data G := FunctorActionOnTransformation τ G
    naturality := by
      intro H K η
      simp [TransformationConsumeFunctor, FunctorActionOnTransformation, FunctorCategory, TransformationCompose]
      funext x
      exact Eq.symm (η.naturality (τ ₐ x))
  }
  mor_compose := by
    intro F G τ H η
    simp [FunctorCategory, TransformationCompose]
    funext x
    apply FunctorActionOnTransformation.compose
  mor_identity := by
    intro a
    conv => lhs; arg 1; intro x; rw [FunctorActionOnTransformation.identity' x]
    -- rfl

def FunctorPostComposition.{A_OBJ, A_MOR, B_OBJ, B_MOR, C_OBJ, C_MOR}
  (A : Category.{A_OBJ, A_MOR})
  (B : Category.{B_OBJ, B_MOR})
  (C : Category.{C_OBJ, C_MOR})
  (F : Functor.{B_OBJ, B_MOR, C_OBJ, C_MOR} B C)
: Functor.{max A_OBJ A_MOR B_OBJ B_MOR, max A_OBJ A_MOR B_OBJ B_MOR, max A_OBJ A_MOR C_OBJ C_MOR,  max A_OBJ A_MOR C_OBJ C_MOR}
  (A ∶ B) (A ∶ C)
:= {
  obj G := FunctorCategory.Obj.of (FunctorCompose.{A_OBJ, A_MOR, B_OBJ, B_MOR, C_OBJ, C_MOR} G F)
  mor τ := (FunctorActionOnTransformation.{A_OBJ, A_MOR, B_OBJ, B_MOR, C_OBJ, C_MOR} τ F)
  mor_compose:= by
    intro x y f z g
    unfold FunctorActionOnTransformation FunctorCategory TransformationCompose
    dsimp
    apply Transformation.ext
    dsimp only [Transformation.data]
    funext obj
    exact F.mor_compose
  mor_identity := by
    intro x
    catsimp
}

@[reducible]
def Hom2_functor.{A_OBJ, A_MOR, B_OBJ, B_MOR}
  (a : Cat2.{A_OBJ, A_MOR}.C.Obj)
  :
  Cat2.{B_OBJ, B_MOR}.C ⥤ Cat2.{max A_OBJ A_MOR B_OBJ B_MOR, max A_OBJ A_MOR B_OBJ B_MOR}.C
:= {
  obj d := FunctorCategory.{A_OBJ, A_MOR, B_OBJ, B_MOR} a d
  mor {b c} f := FunctorPostComposition a b c f
  mor_compose := by
    intros;
    simp[FunctorPostComposition, Cat2];
    catsimp;
  mor_identity := by
    intros;
    simp[FunctorPostComposition, Cat2]; catsimp;
}


@[reducible]
def Hom2.{A_OBJ, A_MOR, B_OBJ, B_MOR}
  (a : Cat2.{A_OBJ, A_MOR}.C.Obj)
: StrictFunctor2 Cat2.{B_OBJ, B_MOR} Cat2.{max A_OBJ A_MOR B_OBJ B_MOR, max A_OBJ A_MOR B_OBJ B_MOR} where
  functor1 := Hom2_functor a
  cell { α β : Cat2.C.Obj } { f g : Cat2.C.Mor α β } τ := {
    data x := TransformationConsumeFunctor x τ
    naturality := by
      intros a b f
      simp
      catsimp
      apply Transformation.ext
      -- simp
      funext
      apply τ.naturality
  }
  cell_vcomp := by intros; simp[FunctorPostComposition, Cat2]; catsimp;


abbrev TupleCategory (S : Category.{u, v}) (T : Category.{u', v'}) : Category := {
  Obj := S.Obj × T.Obj
  Mor a b := (S.Mor a.fst b.fst) × (T.Mor a.snd b.snd)
  compose f g := ⟨ S.compose f.fst g.fst, T.compose f.snd g.snd ⟩
  compose_identity a := ⟨ S.compose_identity a.fst, T.compose_identity a.snd ⟩
  compose_identity_left := by simp
  compose_identity_right := by simp
  compose_assoc := by simp [Category.compose_assoc]
}

def OpCategory (S : Category) : Category := {
  Obj := S.Obj
  Mor a b := S.Mor b a
  compose f g := S.compose g f
  compose_identity := S.compose_identity
  compose_identity_left := by simp
  compose_identity_right :=by simp
  compose_assoc := by simp[Category.compose_assoc]
}

abbrev TupleFunctorArg1 {S : Category} {T: Category} {Q: Category}  (s : S.Obj) (F : Functor (TupleCategory S T) Q): Functor T Q := {
  obj t := F.obj ⟨ s, t ⟩
  mor f := F.mor ⟨ S.compose_identity s, f ⟩
  mor_compose := by
    intros t₁ t₂ f t₃ g
    rcases F with ⟨ F_obj, F_mor, F_compose, F_id ⟩
    conv => lhs; rw[←S.compose_identity_left s s (S.compose_identity s)]
    dsimp
    have F_mor_f_g := @F_compose  ⟨ s, t₁ ⟩ ⟨ s, t₂ ⟩ ⟨ S.compose_identity s, f ⟩  ⟨ s, t₃ ⟩  ⟨ S.compose_identity s, g⟩
    dsimp [TupleCategory] at F_mor_f_g
    apply F_mor_f_g
  mor_identity := by
    intros t
    generalize hf : (S.compose_identity s, T.compose_identity t ) = f
    let one_st := (TupleCategory S T).compose_identity (s, t)
    have f_is_one : f = one_st := by symm; apply hf
    rw [f_is_one]
    dsimp [one_st]
    exact F.mor_identity
}

abbrev TupleFunctorArgMor1 {S : Category} {T: Category} {Q: Category}
  (s s' : S.Obj) (f : S.Mor s s') (F : Functor (TupleCategory S T) Q)
:
  Transformation (TupleFunctorArg1 s F) (TupleFunctorArg1 s' F)
:= {
  data t := F.mor (f, T.compose_identity t)
  naturality := by
    dsimp [TupleCategory] at F
    rcases F with ⟨ F_obj, F_mor, F_comp, F_id ⟩
    dsimp [TupleFunctorArg1]
    intro t₁ t₂ h
    rw [←F_comp, ←F_comp]
    simp
}

def  TupleSwitch (S : Category) (T : Category) : Functor (TupleCategory S T) (TupleCategory T S) := {
  obj pair := ⟨ pair.snd, pair.fst ⟩
  mor pair := ⟨ pair.snd, pair.fst ⟩
  mor_compose := rfl
  mor_identity := rfl
}


abbrev TupleFunctorSwitchArg
  {S : Category} {T: Category} {Q: Category}
  (F : Functor (TupleCategory S T) Q)
: Functor (TupleCategory T S) Q
:=
  FunctorCompose (TupleSwitch T S) F

abbrev TupleFunctorArg2 {S : Category} {T: Category} {Q: Category}  (t : T.Obj) (F : Functor (TupleCategory S T) Q)
: Functor S Q
  := TupleFunctorArg1 t (FunctorCompose (TupleSwitch T S) F )

def TupleFunctorDecomposeLeft {S : Category} {T: Category} {Q: Category}
  (F : Functor (TupleCategory S T) Q)
  :
  Functor S (FunctorCategory T Q)
:= {
  obj s := TupleFunctorArg1 s F
  mor f := TupleFunctorArgMor1 _ _ f F
  mor_compose := by
    intros s₁ s₂ h s₃ k
    dsimp only [TupleFunctorArgMor1, TransformationCompose]
    apply Transformation.ext
    funext t
    dsimp only [Transformation.data]
    rw [←F.mor_compose]
    simp
  mor_identity := by
    intro s
    simp
    funext t
    apply F.mor_identity
}

def TupleFunctorRebuild {S : Category} {T: Category} {Q: Category}
  (F : Functor S (FunctorCategory T Q))
  :
  Functor (TupleCategory S T) Q
:= {
  obj st := (F.obj st.fst).obj st.snd
  mor{p₁ p₂} f := Q.compose ((F.mor f.fst).data p₁.snd) ((F.obj p₂.fst).mor f.snd)
  mor_compose := by
    intro ⟨s₁, t₁⟩
    intro ⟨ s₂, t₂ ⟩
    intro ⟨ h₁, k₁ ⟩
    intro ⟨ s₃, t₃ ⟩
    intro ⟨ h₂, k₂ ⟩
    dsimp
    simp [Functor.mor_compose, ←TransformationCompose.apply, Q.compose_assoc]
    congr 1
    repeat rw [← Q.compose_assoc]
    congr 1
    exact Eq.symm ((F ↻ h₂).naturality k₁)
  mor_identity := by
    intro ⟨ s, t ⟩
    simp
}

abbrev TupleFunctorDecomposeRight {S : Category} {T: Category} {Q: Category}
  (F : Functor (TupleCategory S T) Q)
  :
  Functor T (FunctorCategory S Q)
:=
  TupleFunctorDecomposeLeft (TupleFunctorSwitchArg F)

-- @[simp, reducible]
abbrev TupleApply1 {W : Category} {S : Category}
(G : Functor W S) (T: Category) : (Functor (TupleCategory W T) (TupleCategory S T)) := {
  obj pair := ⟨ G.obj pair.fst, pair.snd ⟩
  mor pair := ⟨ G.mor pair.fst, pair.snd ⟩
  mor_compose := by
    intro ⟨ w1, s1 ⟩
    intro ⟨ w2, s2 ⟩
    intro ⟨ h1, f1 ⟩
    intro ⟨ w3, s3 ⟩
    intro ⟨ h2, f2 ⟩
    rcases G with ⟨ G_obj, G_mor, G_compose, G_identity  ⟩
    dsimp [TupleCategory]
    congr
    apply G_compose
  mor_identity := by simp [TupleCategory]
}

-- @[simp, reducible]
abbrev TupleApply2
  {W : Category} (S : Category) {T: Category}
  (G : Functor W T) : (Functor (TupleCategory S W) (TupleCategory S T))
:=
  FunctorCompose (FunctorCompose (TupleSwitch S W) (TupleApply1 G S )) (TupleSwitch T S)

-- @[simp, reducible]
abbrev  TupleCompose1 {W : Category} {S : Category} {T: Category} {Q : Category}
  (F : Functor W S) (G : Functor (TupleCategory S T) Q) : Functor (TupleCategory W T) Q
:=
  FunctorCompose (TupleApply1 F T) G

-- @[simp, reducible]
abbrev TupleCompose2 {W : Category} {S : Category} {T: Category} {Q : Category}
  (F : Functor W T) (G : Functor (TupleCategory S T) Q) : Functor (TupleCategory S W) Q
:=
  FunctorCompose (TupleApply2 S F) G

abbrev TupleAssoc (A : Category) (B : Category) (C: Category)
: Functor (TupleCategory A (TupleCategory B C)) (TupleCategory (TupleCategory A B) C) := {
  obj triple := ⟨ ⟨ triple.fst, triple.snd.fst⟩, triple.snd.snd  ⟩
  mor  triple := ⟨ ⟨ triple.fst, triple.snd.fst⟩, triple.snd.snd  ⟩
  mor_compose := rfl
  mor_identity := rfl
}

def TripleFunctorApply2
  {A : Category} {B : Category} {C : Category} {D : Category}
  (b : B.Obj)
  (F : Functor (TupleCategory A (TupleCategory B C)) D)
  : Functor (TupleCategory A C) D
  := {
    obj tuple := F.obj ⟨ tuple.fst, ⟨ b, tuple.snd ⟩  ⟩
    mor tuple := F.mor ⟨ tuple.fst, ⟨ B.compose_identity b, tuple.snd ⟩  ⟩
    mor_compose := by
      intro ⟨ a, c ⟩
      intro ⟨ a', c' ⟩
      intro ⟨ h, f ⟩
      intro ⟨ a'', c'' ⟩
      intro ⟨ h', f' ⟩
      rcases F with ⟨ F_obj, F_mor, F_compose, F_id ⟩
      dsimp [ TupleCategory]
      conv => lhs; rw [←B.compose_identity_left b b (B.compose_identity b)]
      dsimp [TupleCategory] at F_compose
      have F_compose_here := @F_compose (a, b, c) (a', b, c') (h, (B.compose_identity b), f) (a'', b, c'') (h', (B.compose_identity b), f')
      apply F_compose_here
    mor_identity := by
      intro ⟨ a, c ⟩
      dsimp [TupleCategory]
      apply F.mor_identity
  }

def TripleTransformationApply2
  {A : Category} {B : Category} {C : Category} {D : Category}
  (b : B.Obj)
  (F : Functor (TupleCategory A (TupleCategory B C)) D)
  (G : Functor (TupleCategory A (TupleCategory B C)) D)
  (τ : Transformation F G)
  : Transformation (TripleFunctorApply2 b F) (TripleFunctorApply2 b G)
  := {
    data x :=  τ.data (x.fst, b, x.snd)
    naturality := by
      intro ⟨a₁, c₁⟩
      intro ⟨a₂, c₂ ⟩
      intro ⟨h, f⟩
      -- dsimp [TripleFunctorApply2]
      let q : (TupleCategory A (TupleCategory B C)).Obj := (a₁, b, c₁)
      let w : (TupleCategory A (TupleCategory B C)).Obj := (a₂, b, c₂)
      let q_to_w : (TupleCategory A (TupleCategory B C)).Mor q w := (h, (B.compose_identity b), f)
      have naturality := τ.naturality q_to_w
      apply naturality
  }


structure MonoidalCategory.{U_OBJECT, U_MORPHISM} : Type max (U_OBJECT + 1) (U_MORPHISM + 1) where
  C : Category.{U_OBJECT, U_MORPHISM}
  Tensor : Functor (TupleCategory C C) C
  Unit : C.Obj
  Associator : NaturalEquivalence
    (FunctorCompose (TupleAssoc C C C) (TupleCompose1 Tensor Tensor) )
    ((TupleCompose2 Tensor Tensor) )
  left_unitor : NaturalEquivalence (TupleFunctorArg1 Unit Tensor) (IdentityFunctor C)
  right_unitor : NaturalEquivalence (TupleFunctorArg2 Unit Tensor) (IdentityFunctor C)

  triangle_assoc (a c : C.Obj)
    : C.Mor (Tensor.obj (Tensor.obj (a, Unit), c)) (Tensor.obj (a, Tensor.obj (Unit, c)))
    := (Associator.forward.data (a, Unit, c))

  triangle_left (x y : C.Obj) :
    C.Mor (Tensor.obj (x, Tensor.obj (Unit, y))) (Tensor.obj (x, y))
    :=
    (Tensor.mor (C.compose_identity x, left_unitor.forward.data y))

  triangle_right (x y : C.Obj) :
    C.Mor (Tensor.obj (Tensor.obj (x, Unit), y)) (Tensor.obj (x, y))
    := Tensor.mor (right_unitor.forward.data x, C.compose_identity y)

  triangle (x y : C.Obj) : C.compose (triangle_assoc x y) (triangle_left x y) = (triangle_right x y)

  pentagon__12_3_4to_12__34_ (w x y z : C.Obj)
    : C.Mor
      (Tensor.obj (Tensor.obj ((Tensor.obj (w, x)), y), z))
      (Tensor.obj ((Tensor.obj (w, x)), Tensor.obj (y, z)))
    :=
      Associator.forward.data (Tensor.obj (w, x), y, z)
  pentagon__12_3_4to_1_23__4 (w x y z : C.Obj)
    : C.Mor
      (Tensor.obj (Tensor.obj ((Tensor.obj (w, x)), y), z))
      (Tensor.obj ((Tensor.obj (w, Tensor.obj (x, y))), z))
    :=
      Tensor.mor (Associator.forward.data (w, x, y), C.compose_identity z)
  pentagon_12__34_to1_2_34__ (w x y z : C.Obj)
    : C.Mor
      (Tensor.obj ((Tensor.obj (w, x)), Tensor.obj (y, z)))
      (Tensor.obj (w, Tensor.obj (x, Tensor.obj (y, z))))
    :=
      Associator.forward.data (w, x, Tensor.obj (y, z))
  pentagon_1_23__4to1__23_4_ (w x y z : C.Obj)
    : C.Mor
      (Tensor.obj ((Tensor.obj (w, Tensor.obj (x, y))), z))
      (Tensor.obj (w, Tensor.obj (Tensor.obj (x, y), z)))
  pentagon1__23_4_to1_2_34__ (w x y z : C.Obj)
    : C.Mor
      (Tensor.obj (w, Tensor.obj (Tensor.obj (x, y), z)))
      (Tensor.obj (w, Tensor.obj (x, Tensor.obj (y, z))))
    :=
      Tensor.mor (C.compose_identity w, Associator.forward.data (x, y, z))

  pentagon (w x y z : C.Obj) :
    C.compose
      (pentagon__12_3_4to_12__34_ w x y z)
      (pentagon_12__34_to1_2_34__ w x y z)
    =
    C.compose
      (
        C.compose
          (pentagon__12_3_4to_1_23__4 w x y z)
          (pentagon_1_23__4to1__23_4_ w x y z)
      )
        (pentagon1__23_4_to1_2_34__ w x y z)






-- def TupleCategory2 (S : Category2.{u, v, w}) (T : Category2.{u', v', w'}) : Category2 := {
--   C := TupleCategory S.C T.C
--   Cell f g := (S.Cell f.fst g.fst) × (T.Cell f.snd g.snd)
--   cell_id a := ⟨ (S.cell_id a.fst),  (T.cell_id a.snd) ⟩
--   vcomp f g := _
--   vcomp_assoc := _
--   vcomp_id_right := _
--   vcomp_id_left := _
--   whisker_arg := _
--   whisker_apply := _
--   whisker_arg_id := _
--   whisker_apply_id := _
--   vcomp_whisker_arg := _
--   vcomp_whisker_apply := _
--   associator := _
--   associator_is_id := _
--   whisker_arg_assoc := _
--   whisker_apply_assoc := _
--   whisker_assoc := _
--   cell_natural := _
-- }

-- def Cat2.Hom : StrictFunctor2 (TupleCategory (OpCategory a) b) Cat2

structure DiscreteMor {J : Type u} (a b : J) : Type u where
  data : a = b

def Discrete (J : Type _) : Category where
  Obj := J
  Mor := DiscreteMor
  compose a b := {data := Eq.trans a.data b.data}
  compose_identity a := {data := rfl}
  compose_identity_left a b := by simp
  compose_identity_right a b := by simp
  compose_assoc a b := by simp

def TypeCat : Category := {
  Obj := Type _
  Mor a b := a → b
  compose f g := g ∘ f
  compose_identity _ a := a
  compose_identity_left _ _ _ := rfl
  compose_identity_right _ _ _ := rfl
  compose_assoc _ _ _ := rfl
}

def Category.Hom (S : Category.{u, v}) :
  Functor (TupleCategory (OpCategory S) S) TypeCat := {
    obj pair := S.Mor pair.fst pair.snd
    mor pair := fun input => S.compose (S.compose (pair.fst) input) pair.snd
    mor_compose := by intros; funext; simp [TupleCategory, OpCategory, TypeCat, Category.compose_assoc];
    mor_identity := by simp [TupleCategory, OpCategory, TypeCat]
  }

structure IsInitialObject (T : Category) (obj : T.Obj) where
  mor (a : T.Obj) : T.Mor obj a
  unique (a : T.Obj) (h : T.Mor obj a) : h = mor a

theorem InitialObject.iso (T : Category) (a b : T.Obj) (A : IsInitialObject T a) (B : IsInitialObject T b) :
  T.compose (A.mor b) (B.mor a) = T.compose_identity a := by
  rw [A.unique a (T.compose_identity a)]
  rw [A.unique a (T.compose (A.mor b) (B.mor a))]

@[simp]
theorem InitialObject.self (T : Category) (a : T.Obj) (A : IsInitialObject T a) :
  A.mor a = T.compose_identity a := by
  rw [A.unique a (T.compose_identity a)]

@[simp]
theorem InitialObject.compose {T : Category} {a b c: T.Obj} (A : IsInitialObject T a) (f : T.Mor b c) :
  T.compose (A.mor b) f = A.mor c := by
  induction A <;> simp_all

structure AdditiveCategory (T : Category) where
  add (x y : T.Obj) : algebra.AbelianGroup (T.Mor x y)

  add_compose (f h : T.Mor x y) (t : T.Mor y z) : T.compose (f ⊹ h) t = (T.compose f t) ⊹ (T.compose h t)
  compose_add (f : T.Mor x y) (h t : T.Mor y z) : T.compose f (h ⊹ t) = (T.compose f h) ⊹ (T.compose f t)

@[reducible]
def End (C : Category) := FunctorCategory C C


@[reducible]
def ConstantFunctor (A B :Category) (i : B.Obj) : Functor A B where
  obj x := i
  mor f := B.compose_identity i
  mor_identity := rfl
  mor_compose := by simp

@[reducible]
def ConstantTranformation (A B : Category) {i j : B.Obj} (f : B.Mor i j) : Transformation (ConstantFunctor A B i) (ConstantFunctor A B j) where
  data x := f
  naturality := by simp [ConstantFunctor]

@[reducible]
def Δ (J : Category.{u, v}) (C : Category.{u', v'}) : Functor C (FunctorCategory J C) where
  obj c := ConstantFunctor J C c
  mor f := ConstantTranformation J C f
  mor_compose := by intros; rfl
  mor_identity := by intros; rfl

-- def Cocone' (J : Category) (C : Category) (F : (OpCategory (FunctorCategory J C)).Obj)
--   := (Category.Hom (FunctorCategory J C)).obj ⟨ F, (Δ J C).obj  ⟩

@[ext]
structure Cocone (J : Category) (C : Category) (F : (FunctorCategory J C).Obj) where
  c : C.Obj
  data : (FunctorCategory J C).Mor F ((Δ J C) c)

-- @[reducible]
def TrivialCocone (C : Category) (F : (FunctorCategory (Discrete Unit) C).Obj) : Cocone _ _ F where
  c := F.obj ()
  data := {
    data x := C.compose_identity (F.obj ())
    naturality := by
      intro a b f
      simp [Δ, ConstantFunctor]
      have p : f = (Discrete Unit).compose_identity () := by rfl
      have ha : a = () := by rfl
      have hb : b = () := by rfl
      subst ha hb
      rw [p]
      rw[@F.mor_identity ()]
  }

@[ext]
structure CoconeMor (J : Category.{u, v}) (C : Category.{u', v'}) (F : (FunctorCategory J C).Obj) (a b : Cocone J C F) : Type (max (max u v) (max u' v')) where
  c : C.Mor a.c b.c
  valid : (FunctorCategory J C).compose a.data ((Δ J C).mor c) = b.data

def ExtendCocone (J C : Category) (F : Functor J C) (χ : Cocone J C F) (b : C.Obj) (f : C.Mor χ.c b) : Cocone J C F := {
  c := b
  data := {
    data x := C.compose (χ.data.data x) f
    naturality := by
      intros α β f'
      have t := χ.data.naturality f'
      simp_all [Δ, ConstantFunctor]
      rw[← C.compose_assoc]
      congr
  }
}

def ExtendCoconeMor  (J C : Category) (F : Functor J C) (χ : Cocone J C F) (b : C.Obj) (f : C.Mor χ.c b) : CoconeMor J C F χ (ExtendCocone J C F χ b f) := {
  c := f
  valid := by rfl
}

def ExtendBackCocone (J C : Category) (F : Functor J C) (χ : Cocone J C F) (F' : Functor J C) (τ : Transformation F' F) : Cocone J C F' := {
  c := χ.c
  data := TransformationCompose τ χ.data
}

-- @[reducible]
def CoconeCategory.{J_OBJ, J_MOR, C_OBJ, C_MOR}
  (J : Category.{J_OBJ, J_MOR})
  (C : Category.{C_OBJ, C_MOR})
  (F : (FunctorCategory J C).Obj)
  : Category
where
  Obj := Cocone J C F
  Mor := CoconeMor J C F
  compose x y := {
    c := C.compose x.c y.c
    valid := by
      have x_valid := x.valid
      have y_valid := y.valid
      rw [←y_valid, ←x_valid, Category.compose_assoc, Functor.mor_compose]
    }
  compose_identity a := {
    c := C.compose_identity a.c
    valid := by
      unfold Δ ConstantFunctor ConstantTranformation FunctorCategory TransformationCompose
      simp
      -- rfl
  }
  compose_identity_left a b := by simp
  compose_identity_right a b := by simp
  compose_assoc a b c := by simp [C.compose_assoc]

def CoconeFromUnit
  (J : Category.{u, v})
  (C : Category.{u', v'})
  (F : Functor J C)
  (Γ : Functor (FunctorCategory J C) C)
  (τ : Transformation (IdentityFunctor (FunctorCategory J C)) (FunctorCompose Γ (Δ J C)))
  : Cocone J C F
  := {
    c := Γ F
    data := τ.data F
  }

structure IsColimit.{J_OBJ, J_MOR, C_OBJ, C_MOR}
  (J : Category.{J_OBJ, J_MOR})
  (C : Category.{C_OBJ, C_MOR})
  (Γ : Functor (FunctorCategory J C) C)
where
  τ : (End (FunctorCategory J C)).Mor (IdentityFunctor (FunctorCategory J C)) (FunctorCompose Γ (Δ J C))
  uni (F : (FunctorCategory J C).Obj) : IsInitialObject (CoconeCategory J C F) (CoconeFromUnit J C F Γ τ)

def SingletonFunctorToObject (C : Category) : Functor (FunctorCategory (Discrete Unit) C) C where
  obj a := a.obj ()
  mor f := f.data ()
  mor_compose := by intros; rfl
  mor_identity := by intros; rfl



@[simp]
theorem SingletonFunctorΔ
  (C : Category) :
  FunctorCompose
  (SingletonFunctorToObject C)
  (Δ (Discrete Unit) C)
  = IdentityFunctor (FunctorCategory (Discrete Unit) C)
  :=
by
  apply Functor.ext' <;> simp
  · intro F
    simp [SingletonFunctorToObject, Δ, FunctorCompose, FunctorCategory, Discrete, ConstantFunctor]
    cases F with
    | mk Fo Fm Fc Fi
    apply Functor.ext' <;> simp
    intro a b f
    have h : f = (Discrete Unit).compose_identity a := by rfl
    rw [h]
    have h2 := @Fi a
    rw [h2]
  · intro a b f
    simp [SingletonFunctorToObject, Δ, FunctorCompose, FunctorCategory, Discrete, ConstantFunctor, ConstantTranformation]
    cases f with
    | mk transform_data naturality
    simp_all
    apply Transformation.heq_ext'
    · apply Functor.ext' <;> simp
      intro a b f
      have h : f = (Discrete Unit).compose_identity a := by rfl
      have ha : a = () := by rfl
      rw [h, ha]
      (expose_names; exact Eq.symm a_1.mor_identity)
    · apply Functor.ext' <;> simp
      intro a b f
      have h : f = (Discrete Unit).compose_identity a := by rfl
      have ha : a = () := by rfl
      rw [h, ha]
      (expose_names; exact Eq.symm b_1.mor_identity)
    · intro a
      exact heq_of_eq rfl



@[simp]
theorem ΔSingletonFunctor
  (C : Category) :
  FunctorCompose (Δ (Discrete Unit) C) (SingletonFunctorToObject C)  = IdentityFunctor C
:=
by
  apply Functor.ext' <;> simp
  · intro F
    simp [SingletonFunctorToObject, Δ, FunctorCompose, FunctorCategory, Discrete, ConstantFunctor]
  · intro a b f
    simp [SingletonFunctorToObject, Δ, FunctorCompose, FunctorCategory, Discrete, ConstantFunctor, ConstantTranformation]

theorem SingletonCoproduct_RightInverse
  (C : Category)
  (Γ : Functor (FunctorCategory (Discrete Unit) C) C)
  (h : IsColimit (Discrete Unit) C Γ)
  (a : Functor (Discrete Unit) C)
  :
    C.compose
    ((h.τ.data a).data ())
    ((h.uni a).mor (TrivialCocone _ a)).c
    =
    C.compose_identity (a ()) :=
by
  have h_mor_main_property := ((h.uni a).mor (TrivialCocone _ a)).valid
  simp_all [Δ, ConstantTranformation, TrivialCocone, FunctorCategory, TransformationCompose]
  have t := Transformation.if_eq _ _ h_mor_main_property
  simp_all
  apply t


theorem SingletonCoproduct_LeftInverse
  (C : Category)
  (Γ : Functor (FunctorCategory (Discrete Unit) C) C)
  (h : IsColimit (Discrete Unit) C Γ)
  (a : (FunctorCategory (Discrete Unit) C).Obj)
  : C.compose
  ((h.uni a).mor (TrivialCocone _ a)).c
  ((h.τ.data a).data ())
  =
  C.compose_identity ((Γ a)) :=
by
  let map_Γa_a := (h.uni a).mor (TrivialCocone _ a)
  let map_a_Γa
    : (CoconeCategory (Discrete Unit) C a).Mor
      (TrivialCocone _ a)
      { c := Γ a, data := h.τ ₐ a }
    := {
      c := cast (by
        simp [Δ, FunctorCategory, FunctorCompose, ConstantFunctor, TrivialCocone];
      ) ((h.τ.data a).data ())
      valid := by
        simp [FunctorCategory, Δ, cast, ConstantTranformation, TrivialCocone, TransformationCompose, ConstantFunctor]
        ext j
        cases j
        exact C.compose_identity_left (a.obj PUnit.unit) (Γ.obj a) ((h.τ ₐ a)ₐ ())
    }
  let map_composed := (CoconeCategory (Discrete Unit) C a).compose map_Γa_a map_a_Γa
  let cone_Γ : (CoconeCategory (Discrete Unit) C _).Obj := {c :=(Γ.obj a), data := (h.τ.data a)}
  have cone_Γ_identity := InitialObject.self _ _ (h.uni a)
  have uniqueness := (h.uni a).unique _ map_composed
  have identity_lift :
    C.compose_identity (Γ.obj a)
    = ((CoconeCategory (Discrete Unit) C a).compose_identity { c := Γ.obj a, data := h.τ ₐ a }).c := by rfl
  have compose_lift :
    C.compose ((h.uni a).mor (TrivialCocone _ a)).c ((h.τ.data a).data ())
    = map_composed.c := by rfl
  simp only [CoconeFromUnit] at cone_Γ_identity

  -- rw [identity_lift, ←cone_Γ_identity, compose_lift, uniqueness]
  rw [identity_lift]
  clear identity_lift
  simp_all [CoconeCategory]
  rfl

@[reducible]
def SwitchObj {J Domain Codomain : Category} (x : (J∶(Domain∶Codomain)).Obj) : ((Domain∶(J∶Codomain)).Obj) := {
    obj a := {
      obj b := (x.obj b).obj a,
      mor f := (x.mor f).data a
      mor_compose := by
        intro q w f e g
        rw [x.mor_compose]
        -- rfl
      mor_identity := by
        intro q
        rw [x.mor_identity]
        -- rfl
    }
    mor f := {
      data b := (x.obj b).mor f
      naturality := by
        intro q w s
        dsimp
        exact Eq.symm ((x ↻ s).naturality f)
    }
    mor_compose := by
      intro a b f_ab c f_bc
      simp [FunctorCategory, TransformationCompose]
      funext j
      exact (x.obj j).mor_compose
    mor_identity := by
      intro obj
      simp [FunctorCategory, TransformationIdentity]
  }

def Switch
  {J  : Category.{u, v}}
  {Domain  : Category.{u', v'}}
  {Codomain : Category.{u'', v''}}
  : ( J∶(Domain∶Codomain)) ⥤ (Domain∶(J∶Codomain))
where
  obj x := SwitchObj x
  mor {a b} ε  := {
    data q := {
      data i := (ε.data i).data q
      naturality := by
        intro i j s
        have ε_nat := ε.naturality s
        unfold FunctorCategory at ε_nat
        have ε_nat_eq := Transformation.if_eq _ _ ε_nat
        unfold SwitchObj
        rw [TransformationCompose.apply (a.mor s) (ε.data j) q]
        rw [TransformationCompose.apply (ε.data i) (b.mor s) q]
        apply ε_nat_eq
    }
    naturality := by
      intro i j s
      ext k
      exact (ε ₐ k).naturality s
  }
  mor_compose := by
    intro a b f c h
    rfl
  mor_identity := by
    intro a
    rfl

-- structure Switch2 : StrictFunctor2

-- def ExtendFunctor
--   (J Domain Codomain : Category)
--   (Γ : Functor (FunctorCategory J Codomain) Codomain)
--   :
--   Functor (FunctorCategory J (FunctorCategory Domain Codomain)) (FunctorCategory Domain Codomain)
-- where
--   obj x := FunctorCompose (Switch.obj x) Γ
--   mor ε := FunctorActionOnTransformation (Switch.mor ε) Γ
--   mor_compose := by
--     intro a b f c h
--     apply FunctorActionOnTransformation.compose (Switch.mor f) (Switch.mor h) Γ
--   mor_identity := by
--     intro a
--     apply FunctorActionOnTransformation.identity

-- def Extend''
--   (J D C : Category)
--   :
--   Functor
--   (D∶(J∶C))
--   (FunctorCategory ((J∶C)∶C) (D∶C))
--   := FunctorComposition D (J∶C) C
-- def Extend'''
--   (J D C : Category)
--   :
--   Functor
--   (J∶(D∶C))
--   (FunctorCategory ((J∶C)∶C) (D∶C))
--   := FunctorCompose Switch (FunctorComposition D (J∶C) C)
-- def Extend'
--   (J D C : Category)
--   :
--   Functor
--   ((J∶C)∶C)
--   (FunctorCategory (D∶(J∶C)) (D∶C))
--   := Switch.obj (FunctorComposition D (J∶C) C)

-- def FunctorExtension
--   (J D C : Category)
--   :
--   Functor
--   ((J∶C)∶C)
--   (FunctorCategory (J∶(D∶C)) (D∶C))
-- := Switch.obj (FunctorCompose Switch (FunctorComposition D (J∶C) C))

-- def EndoExtension
--   (D C : Category)
--   : (C∶C) ⥤ (FunctorCategory (D∶C) (D∶C))
-- := Switch.obj (FunctorComposition D C C)

-- def EndoSwitch
--   (A B C : Category)
--   : ((A∶(B∶C))∶(A∶(B∶C))) ⥤ ((B∶(A∶C))∶(B∶(A∶C)))
-- := sorry

-- def ColimitExtension
--   (J Domain Codomain : Category)
--   (Γ : Functor (FunctorCategory J Codomain) Codomain)
--   (h : IsColimit  J Codomain Γ)
--   :
--   IsColimit J (FunctorCategory Domain Codomain) ((FunctorExtension J Domain Codomain).obj Γ)
-- where
--   τ := cast _ ((FunctorCompose (EndoExtension (Domain) (J∶Codomain)) (EndoSwitch Domain J Codomain)).mor h.τ)



-- #check Switch.mor

-- def ExtendColimit
--   (J Domain Codomain : Category)
--   (Γ : Functor (FunctorCategory J Codomain) Codomain)
--   (h : IsColimit  J Codomain Γ)
--   :
--   IsColimit J (FunctorCategory Domain Codomain) (ExtendFunctor J Domain Codomain Γ)
-- where
--   τ := {
--     data x := Switch.mor (TransformationConsumeFunctor (Switch.obj x) (h.τ))
--     naturality := by
--       intro a b f
--       apply Transformation.ext
--       funext q
--       apply Transformation.ext
--       funext w

--   }

-- def test  (J D C : Category)
--   (F G : Functor (J∶C) (J∶C))
--   (τ : Transformation F G)
--   (x : Functor D (J∶C))
--   : Transformation (FunctorCompose x F) (FunctorCompose x G)
--   := TransformationConsumeFunctor x τ

-- def test2 (J D C : Category)
--   (F G : Functor (J∶C) (J∶C))
--   (x : Functor J (D∶C))
--   (τ : Transformation (FunctorCompose (Switch.obj x) F) (FunctorCompose (Switch.obj x) G))
--   :

macro "catsimp_extended" : tactic => `(tactic|
  (simp only [
      Switch, Δ, ConstantTranformation, ConstantFunctor, FunctorPostComposition, Hom2, CoconeFromUnit
  ] <;> try rfl)
)

macro "catsimp_all_extended" : tactic => `(tactic|
  (simp_all only [
      Switch, Δ, ConstantTranformation, ConstantFunctor, FunctorPostComposition, Hom2, CoconeFromUnit
  ] <;> try rfl)
)

macro "catdsimp_extended" : tactic => `(tactic|
  (dsimp only [
      Switch, Δ, ConstantTranformation, ConstantFunctor, FunctorPostComposition, Hom2, CoconeFromUnit
  ] <;> try rfl)
)


def ApplyCocone
  (J D C : Category)
  (jdc : Functor J (D∶C))
  (d : D.Obj)
  :
  Functor (CoconeCategory J (D ∶ C) jdc) (CoconeCategory J C ((Switch.obj jdc).obj d))
  := {
    obj jdc_cocone := {
      c := jdc_cocone.c.obj d
      data := (Switch.mor jdc_cocone.data).data d
    }
    mor jdc_mor := {
      c := jdc_mor.c.data d
      valid := by
        catsimp_extended;
        catsimp;
        ext x
        -- simp
        have big_valid := jdc_mor.valid
        simp [Δ, ConstantTranformation, FunctorCategory, TransformationCompose] at big_valid
        rw [← big_valid]
        -- rfl
    }
    mor_compose := by
      intros;
      catsimp_extended;
    mor_identity := by
      intros;
      catsimp_extended;
  }

#print Cocone

-- def ExtendColimitInternal
--   (J D C : Category)
--   (Γ : Functor (FunctorCategory J C) C)
--   (h : IsColimit  J C Γ)
--   (jdc : (J∶(D∶C)).Obj)
--   :
--   (a : (CoconeCategory J (D∶C) jdc).Obj)
--   :=
-- max u v u' v', max u v u' v'

def ColimitExtension_internal_extension.{D_OBJ, D_MOR}
  (D : Category.{D_OBJ, D_MOR})
  :=
  Hom2.{D_OBJ, D_MOR} (Cat2.C.Obj.of D)

def ColimitExtension_internal.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE}
  (J : Category.{J_OBJ, J_MOR})
  (D : Category.{max J_OBJ D_OBJ, max J_MOR D_MOR})
  (C : Category.{max J_OBJ J_MOR JC_SIZE , max J_OBJ J_MOR JC_SIZE})
  (Γ : Functor (FunctorCategory J C) C)
  :
  (D∶(J∶C))⥤(D∶C)
  :=
    (@((Hom2 D)).functor1.mor (FunctorCategory J C) (Cat2.C.Obj.of C) (Γ))
    -- sorry
    -- (@(Hom2_functor.{D_OBJ, D_MOR} (Cat2.C.Obj.of D)).mor JC_lifted C_lifted (Γ_lifted))

def ColimitExtension.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE}
  (J : Category.{J_OBJ, J_MOR})
  (D : Category.{max J_OBJ D_OBJ, max J_MOR D_MOR})
  (C : Category.{max J_OBJ J_MOR JC_SIZE , max J_OBJ J_MOR JC_SIZE})
  (Γ : Functor (FunctorCategory J C) C)
  : Functor (FunctorCategory J (D∶C)) (D∶C)
  := FunctorCompose Switch ( ColimitExtension_internal.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE} J D C Γ )

def ExtendColimitNaturality.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE}
  (J : Category.{J_OBJ, J_MOR})
  (D : Category.{max J_OBJ D_OBJ, max J_MOR D_MOR})
  (C : Category.{max J_OBJ J_MOR JC_SIZE , max J_OBJ J_MOR JC_SIZE})
  (Γ : Functor (FunctorCategory J C) C)
  (h : IsColimit J C Γ)
  (jdc : (J∶(D∶C)).Obj)
  (a : (CoconeCategory J (D∶C) jdc).Obj)
  : Transformation (ColimitExtension.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE} J D C Γ jdc) a.c
:= {
  data d := (((h.uni ((Switch.obj jdc).obj d)).mor) ((ApplyCocone J D C jdc d).obj a)).c
  naturality := by
    intro d' d'' f
    rcases h with ⟨ hτ, huni ⟩
    let djc := Switch.obj jdc
    let diag_d' := (djc.obj d')
    let apex_d' := Γ.obj diag_d'
    let diag_d'' := (djc.obj d'')
    let apex_d'' := Γ.obj diag_d''
    let diag_d'_to_d'' := djc.mor f
    let apex_d'_to_d'' := Γ.mor (djc.mor f)
    let d'_cocone_a := ((ApplyCocone J D C jdc d').obj a)
    let d''_cocone_a := ((ApplyCocone J D C jdc d'').obj a)
    have tmp := (huni diag_d').unique
    let start'_cocone := CoconeFromUnit J C diag_d' Γ hτ
    let start''_cocone := CoconeFromUnit J C diag_d'' Γ hτ
    let to_d'_cocone_a := hτ.data diag_d'
    let to_d''_cocone_a := hτ.data diag_d''
    let data_d' : CoconeMor J C diag_d' start'_cocone d'_cocone_a := ((huni diag_d').mor d'_cocone_a)
    let data_d'' : CoconeMor J C diag_d'' start''_cocone d''_cocone_a := ((huni diag_d'').mor d''_cocone_a)
    let d'_to_ad''  := ExtendCocone J C diag_d' d'_cocone_a d''_cocone_a.c (a.c.mor f)
    let d'_to_ad''_mor  := ExtendCoconeMor J C diag_d' d'_cocone_a d''_cocone_a.c (a.c.mor f)
    let rhs_cocone := ExtendCocone J C diag_d' d'_cocone_a d''_cocone_a.c (a.c.mor f )
    let rhs_cocone_mor := (CoconeCategory J C diag_d').compose data_d' d'_to_ad''_mor
    let lhs_1_mor := ExtendCoconeMor J C diag_d' start'_cocone _ apex_d'_to_d''
    let lhs_middle := ExtendCocone J C diag_d' start'_cocone _ apex_d'_to_d''
    let lhs_2_mor := ExtendCoconeMor J C diag_d' lhs_middle d''_cocone_a.c (data_d''.c)
    let lhs_cocone := ExtendCocone J C diag_d' lhs_middle d''_cocone_a.c data_d''.c
    let lhs_cocone_mor := (CoconeCategory J C diag_d').compose lhs_1_mor lhs_2_mor

    have actually : lhs_cocone = rhs_cocone := by
      ext
      rfl
      unfold lhs_cocone rhs_cocone lhs_middle ExtendCocone
      dsimp only [Cocone.data]
      apply Transformation.heq_ext' <;> try rfl
      intro j
      dsimp only [Transformation.data]
      unfold start'_cocone d'_cocone_a data_d'' CoconeFromUnit ApplyCocone Switch SwitchObj IdentityFunctor
      dsimp only [Cocone.data]

      have naturality_of_cone := hτ.naturality (djc.mor f)
      have naturality_data := (Transformation.if_eq _ _ naturality_of_cone) j
      unfold IdentityFunctor FunctorCategory at naturality_data
      -- rw [←TransformationCompose.apply, ←TransformationCompose.apply] at naturality_data
      unfold  FunctorCompose at naturality_data
      -- ConstantTranformation ConstantFunctor TransformationCompose at naturality_data
      dsimp at naturality_data
      have equality := FunctorCompose.action Γ (Δ J C) (djc.mor f)
      have equality_consequences := Transformation.if_eq _ _ equality j
      unfold FunctorCategory at diag_d'
      unfold CoconeCategory Switch SwitchObj at d''_cocone_a
      unfold IdentityFunctor End FunctorCategory TransformationCompose at hτ
      unfold FunctorCategory TransformationCompose
      unfold diag_d'
      -- rw [Cat2.vcomp_id_left]
      -- unfold djc at apex_d'_to_d''
      -- unfold Δ
      rw [←naturality_data]
      clear naturality_data

      let data_d''_mor := data_d''.c
      have data_d''_valid := data_d''.valid
      have data_d''_valid_j := (Transformation.if_eq _ _ data_d''_valid) j
      dsimp [TransformationCompose,  start''_cocone, CoconeFromUnit, data_d''] at data_d''_valid_j
      rw [C.compose_assoc]
      rw [data_d''_valid_j]
      unfold djc d''_cocone_a ApplyCocone Switch Δ

      have final_naturality := (a.data ₐ j).naturality f
      unfold Δ at final_naturality
      dsimp at final_naturality

      dsimp only [Functor.obj]
      exact heq_of_eq final_naturality

    let to_lhs_unique := (huni diag_d').mor lhs_cocone
    let to_rhs_unique := (huni diag_d').mor rhs_cocone
    let to_lhs_is_unique := (huni diag_d').unique lhs_cocone lhs_cocone_mor
    let to_rhs_is_unique := (huni diag_d').unique rhs_cocone rhs_cocone_mor

    have to_lhs_eq_unique : lhs_cocone_mor.c = to_lhs_unique.c := by congr
    have to_rhs_eq_unique : rhs_cocone_mor.c = to_rhs_unique.c := by congr

    have unique_are_equal : to_lhs_unique.c = to_rhs_unique.c := by
      simp [to_lhs_unique, to_rhs_unique]
      congr

    apply Eq.trans
    apply to_lhs_eq_unique
    apply Eq.trans
    apply unique_are_equal
    symm
    apply to_rhs_eq_unique
}


def helper_cocone.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE}
  (J : Category.{J_OBJ, J_MOR})
  (D : Category.{max J_OBJ D_OBJ, max J_MOR D_MOR})
  (C : Category.{max J_OBJ J_MOR JC_SIZE , max J_OBJ J_MOR JC_SIZE})
  (Γ : Functor (FunctorCategory J C) C)
  (h : IsColimit  J C Γ)
  (jdc : (J∶(D∶C)).Obj)
  (d : D.Obj)
  (a : (CoconeCategory J (D∶C) jdc).Obj)
  (f_to_a :
    (CoconeCategory J (D∶C) jdc).Mor
    (CoconeFromUnit J (D∶C) jdc (Switch ∘ᶠ ((Hom2 D).functor1 ↻ Γ))
    (FunctorActionOnTransformation (TransformationConsumeFunctor Switch ((Hom2 D).cell h.τ)) Switch))
    a
  )
:
  CoconeMor J C ((Switch.obj jdc).obj d) (CoconeFromUnit J C ((Switch.obj jdc).obj d) Γ h.τ) ((ApplyCocone J D C jdc d).obj a)
:= {
  c := (f_to_a.c ₐ d)
  valid := by
    apply Transformation.ext
    dsimp only [Transformation.data]
    funext j
    have valid_f := Transformation.if_eq _ _ (Transformation.if_eq _ _ f_to_a.valid j) d
    apply valid_f
}

def ExtendColimit.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE}
  (J : Category.{J_OBJ, J_MOR})
  (D : Category.{max J_OBJ D_OBJ, max J_MOR D_MOR})
  (C : Category.{max J_OBJ J_MOR JC_SIZE , max J_OBJ J_MOR JC_SIZE})
  (Γ : Functor (FunctorCategory J C) C)
  (h : IsColimit  J C Γ)
  :
  IsColimit J (FunctorCategory D C) (FunctorCompose Switch ((Hom2 D).functor1.mor Γ))
where
  τ := FunctorActionOnTransformation (TransformationConsumeFunctor Switch ((Hom2 D).cell h.τ)) Switch
  uni jdc := {
    mor a := {
      c := ExtendColimitNaturality.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE} J D C Γ h jdc a
      valid := by
        unfold ExtendColimitNaturality
        ext j d
        -- dsimp [CoconeFromUnit, FunctorActionOnTransformation, Switch, TransformationConsumeFunctor, ApplyCocone,]
        -- ext _ _
        let h_τ := h.τ
        let h_uni := h.uni
        let uni_djc := h_uni (((Switch.obj jdc).obj d))
        let h_uni_mor := uni_djc.mor
        have h_uni_unique := uni_djc.unique
        let h_uni_mor_d_a := h_uni_mor ((ApplyCocone J D C jdc d).obj a)
        let h_uni_mor_valid := h_uni_mor_d_a.valid
        let h_uni_mor_data := h_uni_mor_d_a.c
        have h_uni_mor_valid_j := Transformation.if_eq _ _ h_uni_mor_valid j
        clear h_uni_mor_valid
        apply h_uni_mor_valid_j
    }
    unique := by
      intro a f_to_a
      unfold CoconeCategory
      ext d
      dsimp only [CoconeMor.mk]
      let djc := (Switch.obj jdc)
      let diag_d := (djc.obj d)
      let start_cocone := CoconeFromUnit J C diag_d Γ h.τ
      let from_start_to_a : CoconeMor J C diag_d start_cocone ((ApplyCocone J D C jdc d).obj a)
        := helper_cocone.{J_OBJ, J_MOR, D_OBJ, D_MOR, JC_SIZE} J D C Γ h jdc d a f_to_a
      have h_uni_unique := (h.uni diag_d).unique ((ApplyCocone J D C jdc d).obj a) from_start_to_a
      have h_uni_unique_data := CoconeMor.ext_iff.mp h_uni_unique
      apply h_uni_unique_data
  }



-- def Hom2Δ (J D C : Cat2.C.Obj) (Γ : Functor (FunctorCategory J C) C) :
--   Transformation
--     ((Hom2 D).functor1 ↻ (Γ ∘ᶠ Δ J C))
--     ((Switch ∘ᶠ ((Hom2 D).functor1 ↻ Γ)) ∘ᶠ Δ J (D∶C))
--   := sorry

end Category

namespace CategoryExample

open Category

def DNat := (Discrete Nat)


-- def SumIndexedFunctors
--   (T : Category)
--   (F : DNat ⥤ (T ∶ T))
--   (Γ : (DNat ∶ (T ∶ T)) ⥤ (T ∶ T))
--   -- (h : IsColimit DNat (T ∶ T) Γ )
--   : (T ⥤ T)
--   :=
--   Γ.obj F

-- def TestInclusion
--   (T : Category)
--   (F : DNat ⥤ (T ∶ T))
--   (Γ : (DNat ∶ (T ∶ T)) ⥤ (T ∶ T))
--   (h : IsColimit DNat (T ∶ T) Γ )
--   (i : Nat)
-- :
--   Transformation (F.obj i) (Γ.obj F)
-- :=
--   (h.uni F).mor



structure NaturalFamily (T : Category) where
  F : Nat → (End T).Obj
  f : (i : Nat) → (End T).Mor (F i) (F (i + 1))


structure GoodNaturalFamily (T : Category) extends NaturalFamily T where
  θ (i j : Nat) : (End T).Mor (FunctorCompose (F (i + 1)) (F (j))) (FunctorCompose (F (i)) (F (j + 1)))
  χ (i j : Nat) : (End T).Mor (FunctorCompose (F i) (F j)) (FunctorCompose (F i) (F j))
  χ' (i j : Nat) : (End T).Mor (FunctorCompose (F i) (F j)) (FunctorCompose (F i) (F j))

  good (i j : Nat) :
    (End T).compose (θ i j) (FunctorActionOnTransformation (f i) (F (j + 1)))
    = (End T).compose (TransformationConsumeFunctor (F (i + 1)) (f j)) (χ (i + 1) (j + 1))

  χ_inverse (i j : Nat) : (End T).compose (χ i j) (χ' i j) = (End T).compose_identity _
  χ'_inverse (i j : Nat) : (End T).compose (χ' i j) (χ i j) = (End T).compose_identity _

variable {T : Category}
@[reducible]
def T' := End T
variable (ι : NaturalFamily T)
variable (ι' : GoodNaturalFamily T)

-- variable (Γ : Functor (FunctorCategory Unit T) T) (hΓ : IsCoproduct Unit T Γ)

def Start := ι.f

theorem ImportantEquality (i j : Nat)  :
  T'.compose (T'.compose (ι'.χ' (i +1) j) (TransformationConsumeFunctor (ι'.F (i + 1)) (ι'.f j))) (ι'.χ (i + 1) (j + 1))
  =
  T'.compose (T'.compose (ι'.χ' (i+1) j) (ι'.θ i j)) (FunctorActionOnTransformation (ι'.f i) (ι'.F (j + 1)))
  := by
    rw [T'.compose_assoc]
    rw [T'.compose_assoc]
    rw [ι'.good]

-- def NaturalFamilyFunctor : (FunctorCategory Nat (End T)).Obj := ι.F
-- def NaturalFamilyShift

end CategoryExample
