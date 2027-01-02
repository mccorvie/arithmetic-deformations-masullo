module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Change

/-!
# Testing the augmentation on the actual indexing functor

Paper: Complete I.3.5.3.1, pp. 102–103. The map of product diagrams computes descent exactly
when restriction to the label category does.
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

variable {L : Type} [SmallCategory L] (F : L ⥤ CochainComplex (ModuleCat.{1} R) ℤ)
  (u : C ⥤ L) (v : P.Elementsᵒᵖ ⥤ L) (e : projection P ⋙ u ⟶ v)
  (a : Presentation P (v ⋙ F) Y) (f : u ⋙ F ⟶ Y)

theorem test_individual (hf : ∀ i, Finite (P.obj (op i)))
    (hu : IsIso (Restriction.pull R u (collectQ.obj F)))
    (h : ∀ i x, f.app i ≫ a.π i x = F.map (e.app (node P i x))) :
    IsIso ((coverDerivedLimit C R).map (DerivedCategory.Q.map (collectQ.map f))) ↔
      IsIso (Restriction.pull R v (collectQ.obj F)) := by
  refine (a.individual_iff hf f).trans ?_
  rw [← individual_pull F u v e a f h]
  exact (@isIso_comp_left_iff _ _ _ _ _ _ _ hu).symm

end Labelled

end Masullo.Complete.EInfinity.CechLimit
