module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_AnalyticConstants
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ArtinComplex
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeCriteria

/-!
# The integral sheaf test on the geometric model

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The comparison for étale constants has now been supplied. Exactness
of the integral Artin–Schreier sequences on this model suffices for
the required boundary identities.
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


/-- Exactness of the integral sequences with the chosen tilt of p. -/
@[expose] def PrimeShortExact : Prop :=
  letI := finiteLimits (rigid_analytic D)
  ∀ n, (artinComplex S l.val F a (modelWittBase c D) (liftedScalars c) τ(s) n).ShortExact

theorem sequence_of_shortExact (he : PrimeShortExact c D) : PrimeSequence c D := by
  let := finiteLimits (rigid_analytic D)
  have hj := analytic_constants D.rigid R (rigid_analytic D) (via (modPower l.val 1))
  have ht : (fun n : ℕ => τ(s ^ n)) = (fun n : ℕ => τ(s) ^ n) := by
    funext n
    rw [map_pow]
    rfl
  change integralTest _ _ _ _ (fun n : ℕ => τ(s ^ n))
  rw [ht]
  exact prime_boundary S l.val F a (modelWittBase c D) (liftedScalars c)
    (liftedScalars_flat c) hj τ(s) ((primeExact_iff _ _ _ _ _ _ _).mpr he)

/-- Paper: Complete I.3.5.3.2, p. 103. Integral sheaf exactness and
finite approximation imply the mod-p cone criterion for the actual
integral comparison. -/
theorem primitive_of_sheaf_tests (hf : PrimeBound c D) (he : PrimeShortExact c D) :
    PrimitiveConeModP c D :=
  primitive_of_integral_tests c D hf (sequence_of_shortExact c D he)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
