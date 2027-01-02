module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralASFamily
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TiltClosure
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimitivePrime

/-!
# Integral Artin–Schreier reduction over the period ring

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use compatible roots of p as the common denominator. Over the tilt of
the given geometric field, every nonzero element divides a power of any
nonunit, and its fraction field is algebraically closed.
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


theorem prime_family_tilt {R : Type 1} [CommRing R] (f : R →+* A)
    {X : ℤ → ModuleCat.{1} R} {Y : ℤ → ModuleCat.{1} A}
    (q : ∀ i, (extendScalars f).obj (X i) ⟶ Y i)
    (hy : ∀ i (y : Y i), p • y = 0)
    (hf : ∀ i, finiteApproximation (ULift.up (τ s) : A) (Y i))
    (F : ∀ i, Y i →+ Y i) (hF : ∀ i, Function.Injective (F i))
    (h : ∀ i (a : A) y, F i (a • y) = wittPhi O a • F i y)
    (hfix : ∀ i x, F i (onConstants f (q i) x) = onConstants f (q i) x)
    (δ : ∀ i, ℕ → Y (i - 1) → X i)
    (ht : ∀ i n m z, δ i (n + m) ((ULift.up (τ (s ^ (m * p))) : A) • z) = δ i n z)
    (hw : ∀ i n z, δ i n (F (i - 1) z - (ULift.up (τ (s ^ (n * (p - 1)))) : A) • z) = 0)
    (he : ∀ i (n : ℕ) x, (ULift.up (τ (s ^ n)) : A) • onConstants f (q i) x = 0 →
      ∃ z, δ i n z = x)
    (hk : ∀ i (n : ℕ) y, F i y - (ULift.up (τ (s ^ (n * (p - 1)))) : A) • y = 0 →
      ∃ x, (ULift.up (τ (s ^ n)) : A) • onConstants f (q i) x = y)
    (i : ℤ) (x : O) (hx : ¬ IsUnit x) :
    killsDefect (ULift.up (τ x) : A) (q i) := by
  have : IsAlgClosed (FractionRing O) := prime_fraction_closed c
  have h₀ : s ≠ 0 := AnalyticSurjection.primeFlat_ne_zero c
  have hs : ¬ IsUnit s := AnalyticSurjection.primeFlat_nonunit c
  exact prime_family O f q s h₀ (fun _ hz => PreTilt.exists_dvd_pow_of_not_isUnit hs hz)
    hy hf F hF h hfix δ ht hw he hk i x (PreTilt.exists_dvd_pow_of_not_isUnit hx h₀)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
