module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Descent

/-!
# Two localization conventions for the restriction map

Paper: Complete I.3.5.3.1, pp. 102–103. Relate the comparison in the homotopy category to
the one formed directly on complexes.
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

theorem factors (w : J ⥤ I) (K : CochainComplex (I ⥤ N) ℤ) :
    (pre(w)).mapDerivedCategoryFactorsh.hom.app ((q(I)).obj K) ≫
      (quotientCompQhIso (J ⥤ N)).hom.app ((along R w).obj K) =
    (pre(w)).mapDerivedCategory.map ((quotientCompQhIso (I ⥤ N)).hom.app K) ≫
      (pre(w)).mapDerivedCategoryFactors.hom.app K := by
  have h₀ : (((pre(w)).mapHomotopyCategoryFactors Z).inv.app K) = 𝟙 _ := rfl
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, h₀]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.comp_id, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id]
  rfl

/-- Re-express a totalized complex through localization on complexes. -/
@[expose] def direct (K : CochainComplex (I ⥤ N) ℤ) :
    (total R I).obj K ≅ (T(I)).obj (Q.obj K) :=
  (T(I)).mapIso ((quotientCompQhIso (I ⥤ N)).app K)

theorem direct_map {K K' : CochainComplex (I ⥤ N) ℤ} (f : K ⟶ K') :
    (total R I).map f ≫ (direct R K').hom = (direct R K).hom ≫ (T(I)).map (Q.map f) :=
  ((T(I)).map_comp _ _).symm.trans
    ((congrArg (T(I)).map (quotientCompQhIso_hom_naturality f)).trans ((T(I)).map_comp _ _))

theorem pull_quotient (w : J ⥤ I) (K : CochainComplex (I ⥤ N) ℤ) :
    pull R w K ≫ (direct R ((along R w).obj K)).hom =
    (direct R K).hom ≫ (coverDerivedLimitPull R w).app (Q.obj K) ≫
      (T(J)).map ((pre(w)).mapDerivedCategoryFactors.hom.app K) := by
  let a := (quotientCompQhIso (I ⥤ N)).hom.app K
  let b := (quotientCompQhIso (J ⥤ N)).hom.app ((along R w).obj K)
  have h := (coverDerivedLimitPull R w).naturality a
  change (_ ≫ (T(J)).map ((pre(w)).mapDerivedCategoryFactorsh.hom.app ((q(I)).obj K))) ≫
    (T(J)).map b = (T(I)).map a ≫ _
  erw [Category.assoc, ← Functor.map_comp, factors, Functor.map_comp,
    ← Category.assoc, ← h, Category.assoc]
  rfl

end Restriction

end Masullo.Complete.EInfinity.CechLimit
