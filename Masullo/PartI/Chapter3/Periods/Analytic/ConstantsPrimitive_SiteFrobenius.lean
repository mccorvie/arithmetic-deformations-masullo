module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_SiteFactors
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FixedComparison

/-!
# Semilinear actions on the actual coefficient map

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The isomorphism on cohomology is the one induced by the given functor
of scalar restriction. Fixedness is asserted on the comparison before
extending scalars.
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


theorem onConstants_ordinary (hf : f.Flat) {M : X} {N : Y}
    (a : M ⟶ (push S f).obj N) (i : ℤ) (x : (ordinaryGroups G i).obj M) :
    onConstants f (ordinarySections S f hf a i) x =
      (underlyingArrow S f hf a i x : (ordinaryGroups H i).obj N) :=
  transpose_unitAdd f (underlyingArrow S f hf a i) x

/-- Action on cohomology through restriction of scalars. -/
@[expose] def siteAction (hf : f.Flat) (N : Y) (u : (B).obj N ⟶ (B).obj N) (i : ℤ) :
    (ordinaryGroups H i).obj N →+ (ordinaryGroups H i).obj N :=
  ordinaryAction f B U H (Iso.refl _) (acyclic_restrict S f hf) N i u

theorem siteAction_injective (hf : f.Flat) (N : Y) (u : (B).obj N ⟶ (B).obj N)
    [IsIso u] (i : ℤ) : Function.Injective (siteAction S f hf N u i) :=
  ordinaryAction_injective f B U H (Iso.refl _) (acyclic_restrict S f hf) N i u

theorem siteAction_smul (hf : f.Flat) (N : Y) (u : (B).obj N ⟶ (B).obj N)
    (σ : A →+* A) (hu : ∀ r : A, (B).map (r • 𝟙 N) ≫ u = u ≫ (B).map (σ r • 𝟙 N))
    (i : ℤ) (r : A) (y : (ordinaryGroups H i).obj N) :
    siteAction S f hf N u i (r • y) = σ r • siteAction S f hf N u i y := by
  have := sections_linear S A
  exact ordinaryAction_smul f B U H (Iso.refl _) (acyclic_restrict S f hf) N i u σ hu r y

theorem siteAction_fixed (hf : f.Flat) {M : X} {N : Y}
    (a : M ⟶ (push S f).obj N) (u : (B).obj N ⟶ (B).obj N)
    (hu : a ≫ (P).map u = a) (i : ℤ) (x : (ordinaryGroups G i).obj M) :
    siteAction S f hf N u i (onConstants f (ordinarySections S f hf a i) x) =
      onConstants f (ordinarySections S f hf a i) x := by
  rw [onConstants_ordinary]
  exact ordinaryMap_fixed f P B G H (Iso.refl _) (acyclic_composite S f hf)
    (acyclic_projection (R := R) S) (acyclic_restrict S f hf) a i u hu x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
