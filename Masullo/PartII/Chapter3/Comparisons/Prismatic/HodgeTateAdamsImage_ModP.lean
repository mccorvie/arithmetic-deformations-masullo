module

public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Elements modulo p of the completed coefficient ring

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. For any map from the p-adic completion to a ring killed by p, every value has a representative before completion.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

variable {A : Type u} [CommRing A] {D : Type*} [CommRing D]

theorem modP_representative (p : ℕ)
    (g : AdicCompletion (Ideal.span {(p : A)}) A →+* D) (hp : (p : D) = 0)
    (t : AdicCompletion (Ideal.span {(p : A)}) A) :
    ∃ x : A, g (algebraMap A _ x) = g t := by
  let I := Ideal.span {(p : A)}
  let i := algebraMap A (AdicCompletion I A)
  let q := (AdicCompletion.evalOneₐ I).toRingHom
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (q t)
  have e : q (i x) = q t := hx
  have hm : i x - t ∈ RingHom.ker q := by
    rw [RingHom.mem_ker, map_sub, e, sub_self]
  have hm' : i x - t ∈ I.map i := by
    erw [← AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton (p : A))]
    exact hm
  have h : I.map i ≤ RingHom.ker g := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
      RingHom.mem_ker, map_natCast, map_natCast, hp]
  refine ⟨x, sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact h hm'

end Masullo.ADIV.PrimeComparison.HodgeTateChart
