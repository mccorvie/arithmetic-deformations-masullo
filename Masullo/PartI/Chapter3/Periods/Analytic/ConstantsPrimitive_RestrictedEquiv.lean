module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_SiteFrobenius
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundaryOrdinary

/-!
# The additive comparison on the restricted period sheaf

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The underlying cohomology identification intertwines all scalar
multiplications and the difference of Frobenius with a scalar.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso


attribute [local instance] restrict_additive restrict_lex restrict_rex

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

local notation "G" => global S R
local notation "P" => directImage S R
local notation "U" => (directImage S R ⋙ global S R)
local notation "H" => (directImage S A ⋙ global S A)
local notation "X" => Sheaf (EtaleSite S) (ModuleCat R : Type 2)
local notation "Y" => Sheaf (ProEtaleSite S) (ModuleCat A : Type 2)
local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "B" => sheafCompose (ProEtaleSite S) W


local notation "Z" => Sheaf (ProEtaleSite S) (ModuleCat R : Type 2)
local notation "β(" N "," r ")" => CategoryTheory.Functor.map B ((r : A) • 𝟙 (N : Y))
local notation "π" => acyclic_projection (R := R) S


/-- Restriction of scalars on the cohomology of the period side. -/
@[expose] def restrictedEquiv (hf : f.Flat) (N : Y) (i : ℤ) :
    (ordinaryGroups U i).obj ((B).obj N) ≃+ (ordinaryGroups H i).obj N :=
  (underlyingIso S f hf N i).toLinearEquiv.toAddEquiv

theorem restrictedEquiv_smul (hf : f.Flat) (N : Y) (i : ℤ) (r : A)
    (x : (ordinaryGroups U i).obj ((B).obj N)) :
    restrictedEquiv S f hf N i ((ordinaryGroups U i).map (β(N,r)) x) =
      r • restrictedEquiv S f hf N i x := by
  have := sections_linear S A
  exact ordinaryBaseIso_smul_apply f B U H (Iso.refl _) (acyclic_restrict S f hf) N i r x

theorem restrictedEquiv_sub (hf : f.Flat) (N : Y) (i : ℤ) (r : A)
    (u : (B).obj N ⟶ (B).obj N) (x : (ordinaryGroups U i).obj ((B).obj N)) :
    restrictedEquiv S f hf N i ((ordinaryGroups U i).map (u - β(N,r)) x) =
      siteAction S f hf N u i (restrictedEquiv S f hf N i x) -
        r • restrictedEquiv S f hf N i x := by
  have := ordinaryGroups_additive U i
  rw [Functor.map_sub]
  change restrictedEquiv S f hf N i ((ordinaryGroups U i).map u x -
    (ordinaryGroups U i).map (β(N,r)) x) = _
  rw [map_sub, restrictedEquiv_smul]
  exact congrArg (· - r • restrictedEquiv S f hf N i x)
    (ordinaryAction_hom f B U H (Iso.refl _) (acyclic_restrict S f hf) N i u x).symm

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
