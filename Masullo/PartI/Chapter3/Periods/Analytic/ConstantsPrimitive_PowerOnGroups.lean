module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerOneConstants
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_SiteFrobenius

/-!
# Frobenius on the prime comparison groups

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Work with the cohomology of the actual two coefficient objects.
Restriction only serves to define the additive action on the target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow TiltedCech

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)
    (f : ULift.{1} ℤ_[p] →+* A)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "W" => periodTrunc p F a b 1

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers enoughModuleTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "φ" => firstFrobenius S p F a b f
local notation "H" => (directImage S A ⋙ global S A)
local notation "K" => constantSheaf (EtaleSite S) (ModuleCat R : Type 2)


/-- Cohomology of the étale constants in length one. -/
@[expose] def etalePrimeGroup (i : ℤ) : ModuleCat.{1} R :=
  (ordinaryGroups (global S R) i).obj ((K).obj (via (modPower p 1)))

/-- Cohomology of the period sheaf of Witt length one. -/
@[expose] def periodPrimeGroup (i : ℤ) : ModuleCat.{1} A :=
  (ordinaryGroups H i).obj W

/-- The ordinary prime comparison itself. -/
@[expose] def primeArrow (hf : f.Flat) (i : ℤ) :
    (ModuleCat.extendScalars.{1,1,1} f).obj (etalePrimeGroup S p i) ⟶
      periodPrimeGroup S p F a b i :=
  ordinarySections S f hf (restrictedFinite S p F a b f 1) i

/-- The endomorphism induced by p-power Frobenius on sections. -/
@[expose] def cohomologyPower (hf : f.Flat) (i : ℤ) :
    periodPrimeGroup S p F a b i →+ periodPrimeGroup S p F a b i :=
  siteAction S f hf W φ i

theorem cohomologyPower_injective (hf : f.Flat) (hF : ∀ V, PerfectRing (F.obj.obj V) p)
    (i : ℤ) : Function.Injective (cohomologyPower S p F a b f hf i) := by
  have := firstFrobenius_iso S p F a b f hF
  exact siteAction_injective S f hf W φ i

theorem cohomologyPower_smul (hf : f.Flat) (σ : A →+* A)
    (hσ : ∀ V (r : A), periodAction p F b 1 V (σ r) = (periodAction p F b 1 V r) ^ p)
    (i : ℤ) (r : A) (y : periodPrimeGroup S p F a b i) :
    cohomologyPower S p F a b f hf i (r • y) = σ r • cohomologyPower S p F a b f hf i y :=
  siteAction_smul S f hf W φ σ (firstFrobenius_smul S p F a b f σ hσ) i r y

theorem cohomologyPower_fixed (hf : f.Flat) (i : ℤ) (x : etalePrimeGroup S p i) :
    cohomologyPower S p F a b f hf i (onConstants f (primeArrow S p F a b f hf i) x) =
      onConstants f (primeArrow S p F a b f hf i) x :=
  siteAction_fixed S f hf (restrictedFinite S p F a b f 1) φ
    (firstFrobenius_fixed S p F a b f) i x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
