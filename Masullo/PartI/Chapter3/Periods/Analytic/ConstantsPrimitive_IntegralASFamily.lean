module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralASCriterion

/-!
# The comparison in every degree

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The scalar in the finite approximation is also the denominator of
the integral Artin–Schreier sequences.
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


theorem prime_family (f : R →+* A)
    {X : ℤ → ModuleCat.{1} R} {Y : ℤ → ModuleCat.{1} A}
    (q : ∀ i, (extendScalars f).obj (X i) ⟶ Y i) (s : O)
    (hs : s ≠ 0) (hd : ∀ z : O, z ≠ 0 → ∃ n : ℕ, z ∣ s ^ n)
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
    (i : ℤ) (x : O) (hx : ∃ k : ℕ, s ∣ x ^ k) :
    killsDefect (ULift.up (τ x) : A) (q i) :=
  prime_of_integral O f (q i) (Z := Y (i - 1)) s hs hd (hy i) (hf i) (F i) (hF i)
    (h i) (hy _) (hf _) (F _) (hF _) (h _) (hfix i) (δ i) (ht i) (hw i) (he i) (hk i) x hx

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
