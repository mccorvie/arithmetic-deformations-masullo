module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ChangeBound
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeCriteria

/-!
# A uniform bound from the cyclotomic parameter

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Pass from powers of [ε] − 1 to powers of the Teichmüller lift of the
chosen tilt of p on the group of Witt length one.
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



theorem cyclotomic_dvd_mod_prime :
    ∃ m : ℕ, ∃ r : A, (l.val : A) ∣ τ(s) ^ m - periodMu c * r := by
  have he : c.ε - 1 ≠ 0 := by
    intro h
    exact c.roots.2 (by rw [sub_eq_zero.mp h, map_one, map_one])
  have hs : ¬ IsUnit s := Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection.primeFlat_nonunit c
  obtain ⟨n,x,hx⟩ := PreTilt.exists_dvd_pow_of_not_isUnit hs he
  refine ⟨n,τ(x),reduction_kernel V _ ?_⟩
  have hμ : periodMu c = τ(c.ε) - 1 := rfl
  erw [map_sub,map_pow,map_mul,hμ,map_sub,map_one,reduction_tau,reduction_tau,
    reduction_tau,hx,sub_self]

/-- A finite approximation for the cyclotomic parameter suffices for
the prime cohomology bound. -/
theorem primeBound_of_cyclotomic
    (h : letI := finiteLimits (rigid_analytic D)
         ∀ i, finiteApproximation (periodMu c)
           (periodPrimeGroup S l.val F a (modelWittBase c D) i)) :
    PrimeBound c D := by
  let := finiteLimits (rigid_analytic D)
  have hF := TiltedCech.analyticTilted_perfect c (Specialization.scalars D) (rigid_analytic D)
  intro i
  refine finiteApproximation_change _ _ _ ?_ (cyclotomic_dvd_mod_prime c) (h i)
  intro x
  rw [Nat.cast_smul_eq_nsmul]
  exact ordinary_prime_nsmul S l.val F a (modelWittBase c D) hF i x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
