module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredDensity

/-!
# The completed Jackson difference formula under specialization

Paper: Complete, I.1.5.1.1, p. 40, and I.3.5.3.1, p. 102.
Compare any two evaluations agreeing on scalars and changing one
polynomial coordinate by q. The proof never divides by q − 1.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII Masullo.ADII.Affine
open MvPolynomial

local notation "S" => Polynomial ℤ

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)
  (i : Fin r)

local notation "P" => MvPolynomial (Fin r) S
local notation "H" => U.polynomial (C h * X i)

private theorem partial_polynomial (b : P) :
    U.partialOp i (U.polynomial b) = U.polynomial (jacksonPolynomial i b) := by
  let c := CompletionPair.localPolynomial U.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD U.toPresentation ⟨r, ⟨AlgEquiv.refl⟩⟩
  let B := U.toAmbient.Bf U.J
  change c.jacksonCcD U.toric i (Y.HSystem.of (algebraMap P (completed B) b)) =
    Y.HSystem.of (algebraMap P (completed B) (jacksonPolynomial i b))
  rw [c.jacksonCcD_of, c.jacksonD_coeff]

private theorem dilate_poly (b : P) :
    U.polynomial b + H * U.partialOp i (U.polynomial b) = U.polynomial (jacksonShift i b) := by
  rw [partial_polynomial, ← map_mul, jacksonPolynomial_difference, map_sub, add_sub_cancel]

/-- Dilation in one coordinate of the full coefficient ring. -/
def dilate : U.coeff →+* U.coeff where
  toFun x := x + H * U.partialOp i x
  map_zero' := by rw [map_zero, mul_zero, add_zero]
  map_one' := by simpa only [map_one] using dilate_poly U i 1
  map_add' := by intros; rw [map_add, mul_add, add_add_add_comm]
  map_mul' x y := by
    have hm : U.partialOp i (x * y) =
        U.partialOp i x * y + (x + H * U.partialOp i x) * U.partialOp i y :=
      (CompletionPair.localPolynomial U.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩).jacksonCcD_mul
        U.toric i x y
    rw [hm, mul_add, ← add_assoc, ← mul_assoc, ← add_mul, mul_left_comm H, ← mul_add]

theorem dilate_C (s : S) : dilate U i (U.polynomial (C s)) = U.polynomial (C s) :=
  (dilate_poly U i (C s)).trans (congrArg U.polynomial ((jacksonShift i).commutes s))

theorem dilate_X (j : Fin r) : dilate U i (U.polynomial (X j)) =
    if j = i then U.polynomial (C Polynomial.X) * U.polynomial (X j) else U.polynomial (X j) := by
  have hX : jacksonShift i (X j) =
      if j = i then C Polynomial.X * X j else X j := MvPolynomial.aeval_X _ _
  exact (dilate_poly U i (X j)).trans (by rw [hX, apply_ite U.polynomial, map_mul])

variable (p : Nat.Primes) {M : Type} [CommRing M] (I : Ideal M) [IsHausdorff I M]

/-- A coordinate calculation suffices to recover the difference on every
coefficient, with no assumptions on the ideal of equations. -/
theorem coordinate_difference (f g : U.coeff →+* M) (hp : (p.val : M) ∈ I)
    (hh : f (U.polynomial (C h)) ∈ I)
    (hr : ∀ s : S, s.eval 1 ≠ 0 → IsRegular (f (U.polynomial (C s))))
    (hc : ∀ s : S, f (U.polynomial (C s)) = g (U.polynomial (C s)))
    (hx : ∀ j, g (U.polynomial (X j)) =
      if j = i then f (U.polynomial (C Polynomial.X)) * f (U.polynomial (X j))
      else f (U.polynomial (X j))) (x : U.coeff) :
    f (U.polynomial (C h)) * f (U.polynomial (X i)) * f (U.partialOp i x) = g x - f x := by
  have eq : f.comp (dilate U i) = g := by
    refine coefficient_ext U p I _ _ hp ?_ ?_ ?_ ?_
    · erw [RingHom.comp_apply, dilate_C]
      exact hh
    · intro s hs
      erw [RingHom.comp_apply, dilate_C]
      exact hr s hs
    · intro s
      erw [RingHom.comp_apply, dilate_C]
      exact hc s
    · intro j
      erw [RingHom.comp_apply, dilate_X, apply_ite f, map_mul, hx]
  have hv : f (x + H * U.partialOp i x) = g x := RingHom.congr_fun eq x
  rw [← hv, map_add, map_mul, map_mul, map_mul, add_sub_cancel_left]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
