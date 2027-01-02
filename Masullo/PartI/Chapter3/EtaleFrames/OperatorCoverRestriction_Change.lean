module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Quotient

/-!
# Testing a refinement on the localized diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Translate a restriction followed by a map on the individual terms to the site convention.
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


variable (w : J ⥤ I) {K : CochainComplex (I ⥤ ModuleCat.{1} R) ℤ} {D : CochainComplex (J ⥤ ModuleCat.{1} R) ℤ}

theorem direct_square (t : (along R w).obj K ⟶ D) :
    (pull R w K ≫ (total R J).map t) ≫ (direct R D).hom =
    (direct R K).hom ≫ (coverDerivedLimitPull R w).app (Q.obj K) ≫
      (T(J)).map ((pre(w)).mapDerivedCategoryFactors.hom.app K ≫ Q.map t) := by
  erw [Category.assoc, direct_map, ← Category.assoc, pull_quotient,
    Category.assoc, Category.assoc, Functor.map_comp]
  rfl

theorem direct_iff (t : (along R w).obj K ⟶ D) :
    IsIso (pull R w K ≫ (total R J).map t) ↔
    IsIso ((coverDerivedLimitPull R w).app (Q.obj K) ≫
      (T(J)).map ((pre(w)).mapDerivedCategoryFactors.hom.app K ≫ Q.map t)) :=
  Holim.Detection.move_test (𝟭 _) (direct_square R w t)
    (Iso.isIso_hom (direct R K)) (Iso.isIso_hom (direct R D))

end Restriction

end Masullo.Complete.EInfinity.CechLimit
