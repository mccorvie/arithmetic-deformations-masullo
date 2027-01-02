module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPartition
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# The plane equation of an integral standard étale chart

Using the minimal polynomial discards extraneous components of the
presentation before specializing at complex parameters.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Polynomial Filter Topology Set

variable {A : Type*} [CommRing A] [Algebra ℂ[X] A] [IsDomain A]
    [Module.IsTorsionFree ℂ[X] A]

section
private theorem good_parameters {x : A} (hx : IsIntegral ℂ[X] x)
    (g : ℂ[X][X]) (hg : aeval x g ≠ 0) :
    ∃ s : Set ℂ, s.Finite ∧ ∀ z ∉ s, ∀ w : ℂ,
      ((minpoly ℂ[X] x).map (evalRingHom z)).IsRoot w →
        eval w (g.map (evalRingHom z)) ≠ 0 := by
  have ht (p : ℂ[X][X]) : IsIntegral ℂ[X] (aeval x p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
      exact (isIntegral_algebraMap).mul (hx.pow _)
  obtain ⟨p, hp, he⟩ := (ht g).isAlgebraic.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hg)
  rw [← aeval_comp] at he
  obtain ⟨d, hd⟩ := minpoly.isIntegrallyClosed_dvd hx he
  refine ⟨_, finite_setOfPred_isRoot hp, ?_⟩
  intro z hz w hw e
  apply hz
  have h : eval w ((p.comp g).map (evalRingHom z)) = 0 := by
    rw [hd, Polynomial.map_mul, eval_mul, hw.eq_zero, zero_mul]
  rw [Polynomial.map_comp, eval_comp, e, ← coeff_zero_eq_eval_zero, coeff_map] at h
  exact h
end

/-- Outside a finite set all roots of the minimal polynomial are simple
and lie in the prescribed principal open of the plane equation. -/
theorem plane_equation (P : StandardEtalePresentation ℂ[X] A) :
    ∃ (Q : ℂ[X][X]) (s : Set ℂ), Q.Monic ∧ aeval P.x Q = 0 ∧ s.Finite ∧
      ∀ z ∉ s, (Q.map (evalRingHom z)).Separable ∧
        ∀ w : ℂ, (Q.map (evalRingHom z)).IsRoot w →
          (P.f.map (evalRingHom z)).IsRoot w ∧ eval w (P.g.map (evalRingHom z)) ≠ 0 := by
  have hx : IsIntegral ℂ[X] P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  let Q := minpoly ℂ[X] P.x
  have hQ : aeval P.x Q = 0 := minpoly.aeval _ _
  obtain ⟨d, hd⟩ := minpoly.isIntegrallyClosed_dvd hx P.hasMap.1
  change P.f = Q * d at hd
  have he : aeval P.x (derivative Q) ≠ 0 := by
    intro h
    apply P.hasMap.isUnit_derivative_f.ne_zero
    rw [hd, derivative_mul, map_add, map_mul, map_mul, h, hQ, zero_mul, zero_mul, add_zero]
  obtain ⟨s, hs, hg⟩ := good_parameters hx P.g P.hasMap.2.ne_zero
  obtain ⟨t, ht, hu⟩ := good_parameters hx _ he
  refine ⟨Q, s ∪ t, minpoly.monic hx, hQ, hs.union ht, ?_⟩
  intro z hz
  rw [mem_union, not_or] at hz
  constructor
  · rw [separable_def, derivative_map, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro w
    rw [aeval_def, aeval_def]
    exact or_iff_not_imp_left.mpr fun h => hu z hz.2 w (not_not.mp h)
  · intro w hw
    refine ⟨?_, hg z hz.1 w hw⟩
    rw [hd, Polynomial.map_mul, IsRoot, eval_mul, hw.eq_zero, zero_mul]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
