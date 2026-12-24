module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Gaussian
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.FieldTransfer
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Root_Imports

/-!
# The Gaussian coordinate at 3

Paper: Complete Theorem I.3.5.3.2, p. 104. Transport i along the same field
isomorphism as the comparison. Its compatible cube roots alternate between
i and −i, so their Teichmüller representative is a square root of −1.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open Masullo.ADII.Scholze EtaleComparison AlgebraicGeometry TauCeti
open scoped Valued NormedField TensorProduct

local notation "p₃" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "O" => valuationRing ℂ_[3]

section

private def sequence (x : O) : ℕ → O
  | 0 => x
  | n+1 => -sequence x n

private theorem sequence_sq (x : O) (hx : x ^ 2 = -1) (n : ℕ) :
    sequence x n ^ 2 = -1 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [sequence, neg_sq, ih]

private def compatibleRoot (x : O) (hx : x ^ 2 = -1) : PreTilt O 3 :=
  (⟨fun n => Ideal.Quotient.mk _ (sequence x n), fun n => by
    rw [← map_pow, pow_succ, sequence_sq x hx, sequence, neg_one_mul, neg_neg]⟩ :
      Perfection (ModP O 3) 3)

private theorem compatibleRoot_sq (x : O) (hx : x ^ 2 = -1) :
    compatibleRoot x hx ^ 2 = -1 := by
  apply Perfection.ext (R := ModP O 3) (p := 3)
  intro n
  change PreTilt.coeff n ((compatibleRoot x hx) ^ 2) = PreTilt.coeff n (-1 : PreTilt O 3)
  rw [map_pow, map_neg, map_one]
  exact (map_pow (Ideal.Quotient.mk (Ideal.span {(3 : O)})) (sequence x n) 2).symm.trans
    (by rw [sequence_sq x hx, map_neg, map_one])

end

variable (e : Embeddings p₃)

/-- The p-adic coordinate of the complex point i, via the fixed field comparison. -/
def padicI : O :=
  let z := (Spec.preimage e.specIso.inv).hom Complex.I
  have hz : z ^ 2 = -1 := by
    unfold z
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  ⟨z, by
    change ‖z‖ ≤ 1
    have he := congrArg norm hz
    rw [norm_pow, norm_neg, norm_one] at he
    nlinarith⟩

theorem padicI_sq : padicI e ^ 2 = -1 := by
  apply Subtype.ext
  rw [Subring.coe_pow, Subring.coe_neg, Subring.coe_one]
  change ((Spec.preimage e.specIso.inv).hom Complex.I) ^ 2 = -1
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

/-- Witt evaluation of the generator with the sign fixed by the first complex point. -/
def wittI : WittVector 3 (PreTilt O 3) :=
  WittVector.teichmuller 3 (compatibleRoot (padicI e) (padicI_sq e))

section
open WittVector

private theorem sign (R : Type) [CommRing R] : teichmuller 3 (-1 : R) = -1 := by
  have hi : teichmuller 3 (-1 : ℤ) = -1 := by
    refine WittVector.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    simp only [map_teichmuller, map_neg, map_one]
    apply (ghostMap.bijective_of_invertible 3 ℚ).1
    funext n
    rw [ghostMap_apply, ghostComponent_teichmuller, ghostMap_apply, map_neg, map_one]
    exact ((show Odd 3 from ⟨1, rfl⟩).pow (n := n)).neg_one_pow
  simpa only [map_teichmuller, map_neg, map_one] using
    congrArg (WittVector.map (p := 3) (Int.castRingHom R)) hi

end

theorem wittI_sq : wittI e ^ 2 = -1 := by
  unfold wittI
  rw [← map_pow, compatibleRoot_sq, sign]

end Masullo.Complete.BettiLattices.ProperBetaMaster
