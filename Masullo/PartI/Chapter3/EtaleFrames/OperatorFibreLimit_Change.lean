module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Factors

/-!
# Recognizing the augmentation on each factor

Paper: Complete I.3.5.3.1, pp. 102–103. A transformation of indexing functors induces the
required map as soon as it agrees after projection to each factor.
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

theorem individual_eq (h : ∀ i x, f.app i ≫ a.π i x = F.map (e.app (node P i x))) :
    a.individual f = (Restriction.change R e).app (collectQ.obj F) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply NatTrans.ext
  funext j
  exact (a.individual_app f n j.unop.obj.unop j.unop.val).trans
    (congrArg (fun t => t.f n) (h j.unop.obj.unop j.unop.val))

theorem individual_pull (h : ∀ i x, f.app i ≫ a.π i x = F.map (e.app (node P i x))) :
    Restriction.pull R u (collectQ.obj F) ≫
      Restriction.pull R (projection P) (collectQ.obj (u ⋙ F)) ≫ (T(I)).map (a.individual f) =
    Restriction.pull R v (collectQ.obj F) := by
  erw [individual_eq F u v e a f h, ← Category.assoc]
  exact (congrArg (· ≫ _) (pull_comp R u (projection P) (collectQ.obj F))).trans
    (pull_change R e (collectQ.obj F))

end Labelled

end Masullo.Complete.EInfinity.CechLimit
