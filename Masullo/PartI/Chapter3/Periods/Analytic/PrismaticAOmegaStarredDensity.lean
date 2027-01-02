module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction.Coordinates
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic

/-!
# Determination of period evaluations by polynomial coordinates

Paper: Complete, I.3.3.2.1, p. 90, and I.3.5.3.1, p. 102.
No global equations for the kernel of the presentation are needed.
Use the fractional factor at p modulo every power of the joint ideal,
clearing the scalar denominator only before reduction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Scholze Masullo.ADII.Scholze.PrimeAction
open MvPolynomial

local notation "S" => Polynomial ℤ

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)
  (p : Nat.Primes) {M : Type} [CommRing M] (I : Ideal M) [IsHausdorff I M]

local notation "A" => coefficient U
local notation "P" => MvPolynomial (Fin r) S
local notation "J" => primeIdeal p (coefficient U)

private theorem prime_le (f : A →+* M) (hp : (p.val : M) ∈ I)
    (hh : f (U.polynomial (C h)) ∈ I) : J ≤ Ideal.comap f I := by
  rw [primeIdeal, Ideal.span_le]
  intro x hx
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · change f (p.val : A) ∈ I
    rw [map_natCast]
    exact hp
  · change f (parameter A) ∈ I
    have e : parameter A = U.polynomial (C h) := toric_scalar U h
    rwa [e]

private theorem factorization (f : A →+* M) (hp : (p.val : M) ∈ I)
    (hh : f (U.polynomial (C h)) ∈ I) (n : ℕ) :
    ∃ F : AdicCompletion J A →+* (M ⧸ I ^ n),
      ∀ x, F (toricUnit U p x) = Ideal.Quotient.mk (I ^ n) (f x) := by
  refine extend_quotient J ((Ideal.Quotient.mk (I ^ n)).comp f) (n := n) ?_
  intro x hx
  change Ideal.Quotient.mk (I ^ n) (f x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hm := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow] at hm
  exact (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (prime_le U p I f hp hh)) n) hm

/-- A separated evaluation identifies the two inclusions of the polynomial ring. -/
theorem includeAt_poly (f : A →+* M) (hp : (p.val : M) ∈ I)
    (hh : f (U.polynomial (C h)) ∈ I) (x : P) :
    f (includeAt U p (algebraMap P (U.Ef U.J p) x)) = f (U.polynomial x) := by
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I := I)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
  obtain ⟨F, hf⟩ := factorization U p I f hp hh n
  erw [← hf, ← hf, toricUnit_includeAt_polynomial, toricPolynomial_apply]

private theorem fraction_eq (f g : A →+* M) (hp : (p.val : M) ∈ I)
    (hh : f (U.polynomial (C h)) ∈ I)
    (hr : ∀ s : S, s.eval 1 ≠ 0 → IsRegular (f (U.polynomial (C s))))
    (hfg : ∀ b : P, f (U.polynomial b) = g (U.polynomial b)) (x : U.Ef U.J p) :
    f (includeAt U p x) = g (includeAt U p x) := by
  obtain ⟨⟨b, d⟩, hd⟩ := IsLocalization.surj (U.denoms p) x.val
  obtain ⟨s, hs, h1⟩ := toric_denominator p U.toAmbient d
  have he : algebraMap P (U.Ef U.J p) (C s) * x = algebraMap P _ b := by
    rw [mul_comm, ← hs]
    exact Subtype.ext hd
  have h' : g (U.polynomial (C h)) ∈ I := (hfg (C h)) ▸ hh
  apply (hr s h1).left
  change f _ * f _ = f _ * g _
  erw [← includeAt_poly U p I f hp hh (C s), ← map_mul f, ← map_mul, he, includeAt_poly U p I f hp hh b, includeAt_poly U p I f hp hh (C s)]
  erw [hfg b, hfg (C s), ← includeAt_poly U p I g hp h' (C s), ← map_mul, ← map_mul,
    he, includeAt_poly U p I g hp h']

/-- Continuous period-ring evaluations are determined by the variables.
The torsion condition is imposed only for scalar polynomials nonzero at 1. -/
theorem coefficient_ext (f g : A →+* M) (hp : (p.val : M) ∈ I)
    (hh : f (U.polynomial (C h)) ∈ I)
    (hr : ∀ s : S, s.eval 1 ≠ 0 → IsRegular (f (U.polynomial (C s))))
    (hc : ∀ s : S, f (U.polynomial (C s)) = g (U.polynomial (C s)))
    (hx : ∀ i, f (U.polynomial (X i)) = g (U.polynomial (X i))) : f = g := by
  have hfg : f.comp U.polynomial = g.comp U.polynomial :=
    MvPolynomial.ringHom_ext' (RingHom.ext hc) hx
  have h' : g (U.polynomial (C h)) ∈ I := (hc h) ▸ hh
  ext1 x
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I := I)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
  obtain ⟨y, hy⟩ := represent_pow U p n x
  have eq (m : A →+* M) (hm : m (U.polynomial (C h)) ∈ I) :
      Ideal.Quotient.mk (I ^ n) (m x) =
        Ideal.Quotient.mk (I ^ n) (m (includeAt U p y)) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    have e := Ideal.mem_map_of_mem m hy
    rw [Ideal.map_pow] at e
    exact (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (prime_le U p I m hp hm)) n) e
  rw [eq f hh, eq g h', fraction_eq U p I f g hp hh hr (RingHom.congr_fun hfg) y]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
