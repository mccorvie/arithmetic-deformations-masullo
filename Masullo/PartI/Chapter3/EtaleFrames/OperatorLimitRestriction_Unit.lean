module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Total

/-!
# Naturality and restriction of the limit unit

Paper: Complete I.3.5.3.1, pp. 102–103. Compute pullback by restriction of ordinary limit cones
before applying the derived unit.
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

variable {K E : CochainComplex (I ⥤ ModuleCat.{1} R) ℤ}

/-- Ordinary restriction. -/
@[expose] def restrict (w : J ⥤ I) (K : CochainComplex (I ⥤ N) ℤ) :
    (ordinary R I).obj K ⟶ (ordinary R J).obj ((along R w).obj K) :=
  (NatTrans.mapHomologicalComplex (coverRestrict w) Z).app K

theorem pull_natural (w : J ⥤ I) (f : K ⟶ E) :
    (total R I).map f ≫ pull R w E = pull R w K ≫ (total R J).map ((along R w).map f) := by
  unfold pull
  have h := (coverDerivedLimitPull R w).naturality (Qh.map ((q(I)).map f))
  have e := (pre(w)).mapDerivedCategoryFactorsh.hom.naturality ((q(I)).map f)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h).trans ?_
  erw [Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (((T(J)).map_comp _ _).symm.trans
    ((congrArg (T(J)).map e).trans ((T(J)).map_comp _ _)))

theorem unit_pull (w : J ⥤ I) (K : CochainComplex (I ⥤ N) ℤ) :
    unit R K ≫ pull R w K = (localize R).map (restrict R w K) ≫ unit R ((along R w).obj K) := by
  unfold unit pull
  erw [← Category.assoc, limitUnitAt_pull, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem unit_natural (f : K ⟶ E) :
    unit R K ≫ (total R I).map f =
      (localize R).map ((ordinary R I).map f) ≫ unit R E :=
  (((homotopyMap (lim : (I ⥤ N) ⥤ N)).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ Z)).naturality ((q(I)).map f)).symm

end Restriction

end Masullo.Complete.EInfinity.CechLimit
