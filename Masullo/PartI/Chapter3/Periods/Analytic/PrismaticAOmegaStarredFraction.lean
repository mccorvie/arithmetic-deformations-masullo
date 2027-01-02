module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredDensity
import Mathlib.RingTheory.AdicCompletion.RingHom
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic

/-!
# Extending a fractional evaluation to all Taylor coefficients

Paper: Complete, I.3.3.2.1, p. 90, and I.3.5.3.1, p. 102.
Extend at finite precision, use uniqueness on the p-factor and
pass to the prescribed complete target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Scholze Masullo.ADII.Scholze.PrimeAction
open MvPolynomial AdicCompletion

local notation "S" => Polynomial ℤ
variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)
  (p : Nat.Primes) {M : Type} [CommRing M] (I : Ideal M) [IsAdicComplete I M]

local notation "A" => coefficient U
local notation "P" => MvPolynomial (Fin r) S
local notation "B" => U.Ef U.J p
local notation "J" => primeIdeal p (coefficient U)
local notation "H" => algebraMap P B (C h)

private theorem nil (n : ℕ) {x : M} (hx : x ∈ I) :
    IsNilpotent (Ideal.Quotient.mk (I ^ n) x) := by
  exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hx n⟩

private theorem nil_prime (hp : (p.val : M) ∈ I) (n : ℕ) :
    IsNilpotent (p.val : M ⧸ I ^ n) := by
  rw [← map_natCast (Ideal.Quotient.mk (I ^ n))]
  exact nil I n hp

/-- Extension from the p-factor evaluated in an adically complete ring. -/
theorem extend_fraction (f : B →+* M) (hp : (p.val : M) ∈ I) (hh : f H ∈ I) :
    ∃ g : A →+* M, ∀ x, g (includeAt U p x) = f x := by
  choose g hg using fun n : ℕ => extendAt U p ((Ideal.Quotient.mk (I ^ n)).comp f)
    (nil_prime p I hp n) (nil I n hh)
  have hg' (n : ℕ) (x : B) : g n (includeAt U p x) = Ideal.Quotient.mk (I ^ n) (f x) :=
    hg n x
  have compat {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow I hmn).comp (g n) = g m := by
    refine ext_at U p (nil_prime p I hp m) ?_ ?_
    · have ht : parameter A = includeAt U p H := (includeAt_scalar U p h).symm
      rw [ht, RingHom.comp_apply, hg']
      exact nil I m hh
    · intro x
      rw [RingHom.comp_apply, hg', hg']
      rfl
  refine ⟨IsAdicComplete.liftRingHom I g compat, fun x => sub_eq_zero.mp ?_⟩
  apply IsHausdorff.haus' (I := I)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    IsAdicComplete.mk_liftRingHom, hg']

/-- Polynomial values are preserved by the extension. -/
theorem extend_polynomial (f : B →+* M) (hp : (p.val : M) ∈ I) (hh : f H ∈ I) :
    ∃ g : U.coeff →+* M, ∀ x : P, g (U.polynomial x) = f (algebraMap P B x) := by
  obtain ⟨g, hg⟩ := extend_fraction U p I f hp hh
  have hh' : g (U.polynomial (C h)) ∈ I := by
    have e : includeAt U p H = U.polynomial (C h) :=
      (includeAt_scalar U p h).trans (toric_scalar U h)
    erw [← e, hg]
    exact hh
  refine ⟨g, fun x => ?_⟩
  exact (includeAt_poly U p I g hp hh' x).symm.trans (hg _)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
