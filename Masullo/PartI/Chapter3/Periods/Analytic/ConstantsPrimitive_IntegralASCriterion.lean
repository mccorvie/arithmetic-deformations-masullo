module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralASFixed
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralASBoundary
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeFixed

/-!
# Comparison from integral Artin–Schreier sequences

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The current degree and its predecessor suffice. Exactness and naturality
are tested entirely on integral classes. No commutation of cohomology
with passage to the fraction field is assumed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TauCeti

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [CharP O p] [PerfectRing O p]

local notation "W" => WittVector p O
local notation "A" => (ULift W : Type 1)
local notation "τ" => WittVector.teichmuller p

open scoped TensorProduct

variable [IsDomain O]
local notation "K" => FractionRing O
local notation "π" => fieldReduction (p := p) O
local notation "ι" => toGeneric (O := O) K

open CategoryTheory ModuleCat

variable [IsAlgClosed (FractionRing O)] {R : Type 1} [CommRing R]


/-- Constants generate the first coefficient module up to almost zero,
assuming finite approximations in two degrees and the connecting maps
of the integral Artin–Schreier sequences in those degrees. -/
theorem prime_of_integral {X : ModuleCat.{1} R} {Y : ModuleCat.{1} A} (f : R →+* A)
    (q : (extendScalars f).obj X ⟶ Y)
    {Z : ModuleCat.{1} A}
    (s : O) (hs : s ≠ 0)
    (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n) (hy : ∀ y : Y, p • y = 0)
    (hf : finiteApproximation (ULift.up (τ s) : A) Y)
    (F : Y →+ Y) (hF : Function.Injective F)
    (h : ∀ (a : A) y, F (a • y) = wittPhi O a • F y)
    (hz : ∀ z : Z, p • z = 0)
    (hg : finiteApproximation (ULift.up (τ s) : A) Z)
    (G : Z →+ Z) (hG : Function.Injective G)
    (hg' : ∀ (a : A) z, G (a • z) = wittPhi O a • G z)
    (hfix : ∀ x, F (onConstants f q x) = onConstants f q x)
    (δ : ℕ → Z → X)
    (ht : ∀ n m z, δ (n + m) ((ULift.up (τ (s ^ (m * p))) : A) • z) = δ n z)
    (hw : ∀ n z, δ n (G z - (ULift.up (τ (s ^ (n * (p - 1)))) : A) • z) = 0)
    (he : ∀ (n : ℕ) x, (ULift.up (τ (s ^ n)) : A) • onConstants f q x = 0 →
      ∃ z, δ n z = x)
    (hk : ∀ (n : ℕ) y, F y - (ULift.up (τ (s ^ (n * (p - 1)))) : A) • y = 0 →
      ∃ x, (ULift.up (τ (s ^ n)) : A) • onConstants f q x = y)
    (x : O) (hx : ∃ k : ℕ, s ∣ x ^ k) : killsDefect (ULift.up (τ x) : A) q := by
  let _ := primeModule O Y hy
  let _ := primeModule O Z hz
  have hs' := prime_sub_surjective O s hs hd hz hg G hG hg'
  refine prime_of_fixed O f q s hs hd hy hf F hF h hfix ?_ ?_ x hx
  · exact artinSchreierAt_injective s (primeFrobenius O Z hz G hg') K hs hd hs'
      (onConstants f q) δ ht hw he
  · exact artinSchreierAt_fixed s (primeFrobenius O Y hy F h) K hs hd (onConstants f q) hk

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
