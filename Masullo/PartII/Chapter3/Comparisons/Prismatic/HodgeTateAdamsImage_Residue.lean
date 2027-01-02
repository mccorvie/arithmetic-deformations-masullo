module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateAdamsImage_ModP
public import Masullo.PartII.Chapter3.PrimewiseComparison

/-!
# The Adams residue on the special fibre

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The pth power of each residue is in the image, without a factorization condition on the ideal.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {D : Type*} [CommRing D]

local notation "Q" => A ⧸ G.J p
local notation "Qₚ" => AdicCompletion (Ideal.span {(p.val : Q)}) Q

/-- The image property for maps out of the completion of A/Jₚ. -/
theorem residuePower (g : Qₚ →+* D) (hp : (p.val : D) = 0) (t : Qₚ) :
    ∃ x : A ⧸ G.I, g (algebraMap Q Qₚ (G.residuePhi p x)) = (g t) ^ p.val := by
  obtain ⟨x,hx⟩ := modP_representative p.val g hp t
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk G.I a,?_⟩
  rw [G.residuePhi_mk, adams_eq_pow_add_delta G.lambda G.special p a, ← hx]
  simp only [map_add, map_pow, map_mul, map_natCast, hp, zero_mul, add_zero]

end Masullo.ADIV.PrimeComparison.HodgeTateChart
