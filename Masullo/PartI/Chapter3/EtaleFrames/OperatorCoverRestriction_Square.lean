module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Change
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Constant

/-!
# Changing both legs of a refinement

Paper: Complete I.3.5.3.1, pp. 102–103. Compute a map into a family indexed by tuples using refinement on the finite intersections.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction

variable (R : Type) [CommRing R]
  {I J L : Type} [SmallCategory I] [SmallCategory J] [SmallCategory L]

local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "q(" I ")" => HomotopyCategory.quotient (I ⥤ (ModuleCat R : Type 2)) (ComplexShape.up ℤ)
local notation "T(" I ")" => coverDerivedLimit I R


variable {C : Type} [SmallCategory C] (u : C ⥤ L) (π : I ⥤ C)
  (v : I ⥤ J) (w : J ⥤ L)

/-- The termwise map down the left side and across the bottom of an index square. -/
@[expose] def across (a : π ⋙ u ⟶ v ⋙ w) {K : CochainComplex (L ⥤ N) ℤ}
    {D : CochainComplex (J ⥤ N) ℤ} (t : (along R w).obj K ⟶ D) :
    (along R π).obj ((along R u).obj K) ⟶ (along R v).obj D :=
  (change R a).app K ≫ (along R v).map t

theorem across_app (a : π ⋙ u ⟶ v ⋙ w) {K : CochainComplex (L ⥤ N) ℤ}
    {D : CochainComplex (J ⥤ N) ℤ} (t : (along R w).obj K ⟶ D) (n : ℤ) (i : I) :
    ((across R u π v w a t).f n).app i =
      (K.X n).map (a.app i) ≫ (t.f n).app (v.obj i) := rfl

theorem across_square (a : π ⋙ u ⟶ v ⋙ w) {K : CochainComplex (L ⥤ N) ℤ}
    {D : CochainComplex (J ⥤ N) ℤ} (t : (along R w).obj K ⟶ D) :
    pull R u K ≫ pull R π ((along R u).obj K) ≫ (total R I).map (across R u π v w a t) =
    (pull R w K ≫ (total R J).map t) ≫ pull R v D := by
  erw [← Category.assoc, pull_comp, across, Functor.map_comp,
    ← Category.assoc, pull_change, ← pull_comp, Category.assoc, ← pull_natural]
  exact (Category.assoc (pull R w K) ((total R J).map t) (pull R v D)).symm

end Restriction

end Masullo.Complete.EInfinity.CechLimit
