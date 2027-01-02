module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralTest
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerOnGroups
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralASTilt
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryPrime

/-!
# Prime comparison from integral tests on the actual groups

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Combine the p-torsion and Frobenius calculations with the integral
boundary criterion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat TauCeti
open Masullo.Complete.BettiLattices.FormalGluing
open AnalyticASRoot
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

local notation "p" => l.val
local notation "O" => PreTilt 𝒪[c.C] l.val
local notation "A" => (ULift (WittVector p O) : Type 1)
local notation "τ" => WittVector.teichmuller p
local notation "s" => primeFlat c


open CategoryTheory.Limits ProEtale ConstantsArrow TiltedCech

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (F : Sheaf (ProEtaleSite S) CommRingCat.{1})


attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers enoughModuleTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso


theorem prime_integral
    (a : ∀ V, ZMod p →+* F.obj.obj V)
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)
    (f : ULift.{1} ℤ_[p] →+* A)
    (hf : f.Flat) (hF : ∀ V, PerfectRing (F.obj.obj V) p)
    (fin : ∀ i, finiteApproximation (ULift.up (τ s) : A) (periodPrimeGroup S p F a b i))
    (hseq : integralTest p f (primeArrow S p F a b f hf) (cohomologyPower S p F a b f hf)
      (fun n => ULift.up (τ (s ^ n))))
    (i : ℤ) (x : O) (hx : ¬ IsUnit x) :
    killsDefect (ULift.up (τ x) : A) (primeArrow S p F a b f hf i) := by
  obtain ⟨δ,ht,hw,he,hk⟩ := hseq
  exact prime_family_tilt c f (primeArrow S p F a b f hf)
    (ordinary_prime_nsmul S p F a b hF) fin (cohomologyPower S p F a b f hf)
    (cohomologyPower_injective S p F a b f hf hF)
    (cohomologyPower_smul S p F a b f hf (wittPhi O)
      (fun V r => (onePower_wittPhi p (a V) O (periodAction p F b 1 V) r).symm))
    (cohomologyPower_fixed S p F a b f hf) δ ht hw he hk i x hx

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
