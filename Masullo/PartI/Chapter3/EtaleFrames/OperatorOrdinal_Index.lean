module

public import Mathlib.CategoryTheory.WithTerminal.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Adjoining the common cone point

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. A diagram of ordinary cones has a single indexing cone with the correct object and arrow maps on every parameter.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits

attribute [local instance] CategoryTheory.uliftCategory

variable {J : Type} [Category.{0} J]
variable {A B : Type 1} [Category.{0} A] [Category.{0} B]

/-- Index the legs, leaving space for their common vertex. -/
@[expose] def index (J : Type) [Category.{0} J] : J ⥤ ULift.{1} (WithInitial J) :=
  WithInitial.incl ⋙ ULift.upFunctor

/-- The common cone, with vertex the adjoined initial object. -/
@[expose] def indexCone (J : Type) [Category.{0} J] : Cone (index J) where
  pt := ULift.up WithInitial.star
  π :=
    { app := fun _ => PUnit.unit
      naturality := by intros; rfl }

variable {U : A ⥤ B} {V : A ⥤ J ⥤ B}
  (t : U ⋙ Functor.const J ⟶ V)

@[expose] def asComma : A ⥤ Comma (Functor.const J) (𝟭 (J ⥤ B)) where
  obj a := ⟨U.obj a, V.obj a, t.app a⟩
  map {a b} f := ⟨U.map f, V.map f, t.naturality f⟩
  map_id a := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The extended family before realization. -/
@[expose] def extendFamily : A ⥤ ULift.{1} (WithInitial J) ⥤ B :=
  asComma t ⋙ WithInitial.equivComma.inverse ⋙
    (Functor.whiskeringLeft _ _ B).obj ULift.downFunctor

theorem at_star :
    (extendFamily t).flip.obj (indexCone J).pt = U := rfl

theorem at_objects (a : A) :
    index J ⋙ (extendFamily t).obj a = V.obj a := rfl

theorem at_arrows (a : A) (j : J) :
    (((extendFamily t).obj a).mapCone (indexCone J)).π.app j = (t.app a).app j := rfl

end Masullo.Complete.EInfinity.OperatorOrdinal
