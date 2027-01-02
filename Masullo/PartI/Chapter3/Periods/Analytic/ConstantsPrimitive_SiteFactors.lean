module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_SheafRestriction
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySemilinear
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryFixed
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySections

/-!
# The projection and restriction on the analytic site

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The restricted direct image can equally be computed by first restricting
coefficients. Flatness of the coefficient algebra supplies preservation
of injectives in restriction.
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


theorem acyclic_restrict (hf : f.Flat) : AcyclicImage B U := by
  have := restrict_injective f (ProEtaleSite S) hf
  exact acyclicImage_inj _ _

theorem acyclic_projection : AcyclicImage P G := acyclicImage_inj _ _

theorem acyclic_composite (hf : f.Flat) : AcyclicImage (B ⋙ P) G := by
  have := restrict_injective f (ProEtaleSite S) hf
  exact acyclicImage_inj _ _

/-- The comparison after restriction on the pro-étale site. -/
@[expose] def underlyingIso (hf : f.Flat) (N : Y) (i : ℤ) :
    (ordinaryGroups U i).obj ((B).obj N) ≅ (W).obj ((ordinaryGroups H i).obj N) :=
  ordinaryBaseIso f B U H (Iso.refl _) (acyclic_restrict S f hf) N i

/-- The actual map on the small coefficient group with scalar restriction
on the target. -/
@[expose] def underlyingArrow (hf : f.Flat) {M : X} {N : Y}
    (a : M ⟶ (push S f).obj N) (i : ℤ) :
    (ordinaryGroups G i).obj M ⟶ (W).obj ((ordinaryGroups H i).obj N) :=
  ordinaryMap f (B ⋙ P) G H (Iso.refl _) (acyclic_composite S f hf) a i

theorem underlyingArrow_eq (hf : f.Flat) {M : X} {N : Y}
    (a : M ⟶ (push S f).obj N) (i : ℤ) :
    underlyingArrow S f hf a i =
      ordinarySite P G (acyclic_projection (R := R) S) («Y» := (B).obj N) a i ≫
        (underlyingIso S f hf N i).hom :=
  ordinaryMap_base f P B G H (Iso.refl _) (acyclic_composite S f hf)
    (acyclic_projection (R := R) S) (acyclic_restrict S f hf) a i

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
