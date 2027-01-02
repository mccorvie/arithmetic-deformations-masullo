module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Invert

/-!
# Testing a map through the individual factors

Paper: Complete I.3.5.3.1, pp. 102–103. The projection to a single factor after collecting
the cochain degrees is the original projection in that degree.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

variable {C : Type} [SmallCategory C] (P : Cᵒᵖ ⥤ Type)

variable (R : Type) [CommRing R]

local notation "I" => P.Elementsᵒᵖ
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "B" => push P (D := (ModuleCat R : Type 2))
local notation "V" => Restriction.along R (projection P)
local notation "T(" J ")" => Restriction.total R J

attribute [local instance] additive limits
open Restriction

variable {P R} {D : P.Elementsᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ}
  {X Y : C ⥤ CochainComplex (ModuleCat.{1} R) ℤ}

namespace Presentation

variable (a : Presentation P D Y)

/-- Collect the specified product projections degree by degree. -/
@[expose] def assembly : collectQ.obj Y ⟶ (gatherDegrees P R).obj (collectQ.obj D) where
  f n := (a.term n).hom
  comm' n m _ := a.term_comm n m

theorem assembly_inv : IsIso a.assembly := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  exact Iso.isIso_hom (a.term n)

/-- The map from a test diagram to the individual factors. -/
@[expose] def individual (f : X ⟶ Y) : (V).obj (collectQ.obj X) ⟶ collectQ.obj D :=
  (V).map (collectQ.map f ≫ a.assembly) ≫ (select P R).app (collectQ.obj D)

theorem individual_app (f : X ⟶ Y) (n : ℤ) (i : C) (x : P.obj (op i)) :
    ((a.individual f).f n).app (node P i x) = (f.app i).f n ≫ (a.π i x).f n := by
  change ((f.app i).f n ≫ (a.term n).hom.app i) ≫ proj P ((collectQ.obj D).X n) i x = _
  erw [Category.assoc, a.term_proj]
  rfl

theorem individual_compare (f : X ⟶ Y) :
    (T(C)).map (collectQ.map f ≫ a.assembly) ≫ compare P R (collectQ.obj D) =
      Restriction.pull R (projection P) (collectQ.obj X) ≫ (T(I)).map (a.individual f) := by
  erw [compare, ← Category.assoc, pull_natural, Category.assoc, ← Functor.map_comp]
  rfl

theorem individual_iff (hf : ∀ i, Finite (P.obj (op i))) (f : X ⟶ Y) :
    IsIso ((coverDerivedLimit C R).map (DerivedCategory.Q.map (collectQ.map f))) ↔
    IsIso (Restriction.pull R (projection P) (collectQ.obj X) ≫ (T(I)).map (a.individual f)) := by
  have := a.assembly_inv
  have := compare_inv P R hf (collectQ.obj D)
  erw [← total_map_iff, ← individual_compare, isIso_comp_right_iff,
    Functor.map_comp, isIso_comp_right_iff]

end Presentation

end Labelled

end Masullo.Complete.EInfinity.CechLimit
