module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeIntegral
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimitivePrime

/-!
# Two geometric tests for the integral primitive comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
State the remaining finite approximation and integral exactness tests
on a geometric model. The comparison itself is the specified ordinary
coefficient arrow.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory DerivedCategory
open TauCeti Primitive
attribute [local instance] HasDerivedCategory.standard

open CochainComplex ProEtale ConstantsArrow Analytification AnalyticSite AnalyticEtale InvertMu
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open DerivedCategory.Plus
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers enoughModuleTowers levelLex levelRex

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "R" => (ULift ℤ_[l.val] : Type 1)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "V" => PreTilt 𝒪[c.C] l.val
local notation "τ(" x ")" => (ULift.up (WittVector.teichmuller l.val (x : V)) : A)


open Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot

local notation "s" => primeFlat c


/-- Finite approximation of the cohomology of the integral analytic tilt. -/
@[expose] def PrimeBound : Prop :=
  letI := finiteLimits (rigid_analytic D)
  ∀ i, finiteApproximation τ(s) (periodPrimeGroup S l.val F a (modelWittBase c D) i)

/-- The integral Artin–Schreier boundary identities for the actual
coefficient comparison, with transition powers of the chosen tilt of p. -/
@[expose] def PrimeSequence : Prop :=
  letI := finiteLimits (rigid_analytic D)
  integralTest l.val (liftedScalars c)
    (primeArrow S l.val F a (modelWittBase c D) (liftedScalars c) (liftedScalars_flat c))
    (cohomologyPower S l.val F a (modelWittBase c D) (liftedScalars c) (liftedScalars_flat c))
    (fun n => τ(s ^ n))

theorem prime_of_integral_tests (hf : PrimeBound c D) (hs : PrimeSequence c D) :
    PrimitivePrime c D := by
  let := finiteLimits (rigid_analytic D)
  have hF := TiltedCech.analyticTilted_perfect c (Specialization.scalars D) (rigid_analytic D)
  exact prime_integral c S F a (modelWittBase c D) (liftedScalars c)
    (liftedScalars_flat c) hF hf hs

/-- Paper: Complete I.3.5.3.2, p. 103. The two geometric tests suffice
for the mod-p cone criterion of the integral primitive comparison. -/
theorem primitive_of_integral_tests (hf : PrimeBound c D) (hs : PrimeSequence c D) :
    PrimitiveConeModP c D :=
  primitive_of_prime c D (prime_of_integral_tests c D hf hs)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
