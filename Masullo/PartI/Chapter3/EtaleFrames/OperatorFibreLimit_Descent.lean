module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Test

/-!
# Finite support descent criterion

Paper: Complete I.3.5.3.1, pp. 102–103. The original augmentation is tested by a single map
out of the derived limit over the enlarged index category.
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

theorem test_support {J : Type} [SmallCategory J] (s : P.Elementsᵒᵖ ⥤ J) (j : J ⥤ L)
    (e : projection P ⋙ u ⟶ s ⋙ j) (a : Presentation P ((s ⋙ j) ⋙ F) Y)
    (hf : ∀ i, Finite (P.obj (op i))) (hu : IsIso (Restriction.pull R u (collectQ.obj F)))
    (hs : Retraction s)
    (h : ∀ i x, f.app i ≫ a.π i x = F.map (e.app (node P i x))) :
    IsIso ((coverDerivedLimit C R).map (DerivedCategory.Q.map (collectQ.map f))) ↔
      IsIso ((coverDerivedLimitPull R j).app (DerivedCategory.Q.obj (collectQ.obj F))) := by
  refine (test_individual F u (s ⋙ j) e a f hf hu h).trans ?_
  have h₁ := pull_inv R hs ((Restriction.along R j).obj (collectQ.obj F))
  rw [← pull_comp R j s (collectQ.obj F)]
  exact (isIso_comp_right_iff (Restriction.pull R j (collectQ.obj F))
    (Restriction.pull R s ((Restriction.along R j).obj (collectQ.obj F)))).trans
      (pull_iff R j (collectQ.obj F))

end Labelled

end Masullo.Complete.EInfinity.CechLimit
