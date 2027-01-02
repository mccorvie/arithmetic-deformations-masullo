module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralSequence
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwistLocal
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_SheafTest

/-!
# Integral Artin–Schreier exactness on the formal generic fibre

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the given rigid structure map and the same scalar
homomorphism that defines the period module. All denominator
levels are obtained on the actual coefficient sheaf.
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


/-- All integral twists of the Artin–Schreier sequence are short
exact on the geometric model. -/
theorem prime_shortExact : PrimeShortExact c D := by
  let := finiteLimits (rigid_analytic D)
  let b := analyticScalars c (Specialization.scalars D) (rigid_analytic D)
  let u := Specialization.rigidBase D
  have G := ground_geometry c (rigid_analytic D) u b
  exact fun n => artin_exact S (analyticPlus D.rigid) c b a (liftedScalars c) G n
    (fun _ y => twist_local c (rigid_analytic D) u b a n y)

/-- The integral connecting maps and their compatibility on the
specified prime coefficient arrow. -/
theorem prime_sequence : PrimeSequence c D :=
  sequence_of_shortExact c D (prime_shortExact c D)

/-- Paper: Complete I.3.5.3.2, p. 103. Finite approximation on the
period side suffices for the integral mod-p cone test. -/
theorem primitive_of_bound (hf : PrimeBound c D) : PrimitiveConeModP c D :=
  primitive_of_sheaf_tests c D hf (prime_shortExact c D)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
