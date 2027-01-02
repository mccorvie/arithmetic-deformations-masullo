module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateAdamsImage_Residue

/-!
# The image of the completed Adams homomorphism

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Transport the power calculation through the specified completed quotient isomorphism.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {D : Type*} [CommRing D]

local notation "Q" => A ⧸ G.J p
local notation "Qₚ" => AdicCompletion (Ideal.span {(p.val : Q)}) Q

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J

variable (N : Normalization G)

include N in
/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. After reduction
to a ring of characteristic p, the image of the completed Adams map
contains the pth powers of all elements coming from C. -/
theorem completedResiduePower (g : C →+* D) (hp : (p.val : D) = 0) (t : C) :
    ∃ x : A ⧸ G.I, g (completedResidue G p x) = (g t) ^ p.val := by
  let e := completedBaseEquiv G p
  let B₀ := AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A
  let u := Ideal.quotientEquivAlg J ((G.J p).map (algebraMap A B₀)) e (by
    rw [Ideal.map_map]
    exact congrArg (fun f => (G.J p).map f) e.toAlgHom.comp_algebraMap.symm)
  let w := (G.comparison_quotient p (N.bounded p)).choose
  let E : Qₚ ≃+* C := w.trans u.toRingEquiv.symm
  obtain ⟨x,hx⟩ := residuePower (G := G) p (g.comp E.toRingHom) hp (E.symm t)
  have he : E (algebraMap Q Qₚ (G.residuePhi p x)) = completedResidue G p x := by
    have h : u (completedResidue G p x) = w (algebraMap Q Qₚ (G.residuePhi p x)) :=
      DFunLike.congr_fun (completedResidue_comparison G N p) x
    change u.symm (w _) = _
    rw [← h, AlgEquiv.symm_apply_apply]
  refine ⟨x,?_⟩
  change g (E (algebraMap Q Qₚ (G.residuePhi p x))) = (g (E (E.symm t))) ^ p.val at hx
  rwa [he, RingEquiv.apply_symm_apply] at hx

end Masullo.ADIV.PrimeComparison.HodgeTateChart
