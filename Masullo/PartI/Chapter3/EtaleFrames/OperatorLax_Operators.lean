module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Compose

/-!
# The functor on categories of operators

Apply a lax symmetric monoidal functor to each simultaneous operation, multiplying the inputs along each fibre.
-/

public section
noncomputable section

universe u v u' v' w w'

namespace Masullo.Complete.EInfinity.OperatorLax

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {I : Type w} {J : Type w'}

variable [SymmetricCategory C] [SymmetricCategory D] (F : C ⥤ D) [F.LaxBraided]
open CategoryOfOperators
variable {X Y Z : CategoryOfOperators.{w} C}

/-- Apply a functor at each position of a tuple. -/
@[expose] def tuple (X : CategoryOfOperators.{w} C) : CategoryOfOperators.{w} D :=
  ⟨X.base,fun i => F.obj (X.obj i)⟩

/-- The image of a family of simultaneous operations. -/
@[expose] def send (f : X ⟶ Y) : tuple F X ⟶ tuple F Y :=
  ⟨f.base,fun j => collect F X.obj (f.base.fiber j) ≫ F.map (f.app j)⟩

theorem send_app (f : X ⟶ Y) (j : Fin Y.base.len) :
    (send F f).app j = collect F X.obj (f.base.fiber j) ≫ F.map (f.app j) := rfl

theorem send_id (X : CategoryOfOperators.{w} C) : send F (𝟙 X) = 𝟙 (tuple F X) := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self,Iso.refl_hom,Category.id_comp,send_app,id_app,
    id_app (tuple F X), F.map_comp, ← Category.assoc, reorder, Category.assoc, collect_single]
  rfl

theorem send_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    send F (f ≫ g) = send F f ≫ send F g := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self,Iso.refl_hom,Category.id_comp,send_app,comp_app f g j,
    comp_app (send F f) (send F g) j, F.map_comp, ← Category.assoc, reorder, Category.assoc,
    ← Category.assoc (listTensorFlatMapIso _ _ _).hom, F.map_comp, ← Category.assoc (collect _ _ _),
    groups,Category.assoc, Category.assoc]
  rfl

/-- The induced functor over finite pointed sets. -/
@[expose] def operators : CategoryOfOperators.{w} C ⥤ CategoryOfOperators.{w} D where
  obj := tuple F
  map := send F
  map_id := send_id F
  map_comp := send_comp F

end Masullo.Complete.EInfinity.OperatorLax
