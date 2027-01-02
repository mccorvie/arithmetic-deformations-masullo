module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TestPoint
import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Adic points give separated tests in the same universe
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum

variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {P : Huber.Pair R}

private theorem valuation_test {K : Type u} [Field K] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] (B : Subring K)
    (hb : B = (Valued.v (R := K)).valuationSubring.toSubring) :
    ValuationRing B ∧ IsBounded (B : Set K) ∧
      ∀ a b : B, Valued.v (a : K) ≤ Valued.v (b : K) ↔ b ∣ a := by
  subst B
  refine ⟨inferInstanceAs (ValuationRing (Valued.v (R := K)).valuationSubring),
    isBounded_valuationSubring K, fun a b => ?_⟩
  exact (Valuation.integer.integers (Valued.v (R := K))).le_iff_dvd (x := a) (y := b)

/-- Use the true completed residue pair to test a point, with p
nonzero and not invertible and with its full valuation retained. -/
theorem exists_point_test (p : ℕ) (hp : IsPseudoUniformizer (p : R)) (x : spa P.plus) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
      (t : P.plus →+* V), (p : V) ≠ 0 ∧ ¬ IsUnit (p : V) ∧
      IsHausdorff (Ideal.span {(p : V)}) V ∧ TestPoint (P := P) x t := by
  have : IsTateRing R := { exists_isPseudoUniformizer := ⟨p, hp⟩ }
  have hv := ((mem_spa_iff _ _).mp x.property).1
  have := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion hv
  let K := (residueFieldValuation x.val).Completion
  let Q : Huber.Pair K := residueFieldCompletionPair x.val
  let g : P.Hom Q := residueFieldCompletionHom P x
  obtain ⟨hV, hb, hd⟩ := valuation_test Q.plus (residueFieldCompletionPair_plus x.val)
  have hq : IsPseudoUniformizer (p : K) := by
    simpa only [map_natCast] using hp.map g.continuous_toRingHom
  have hl : IsPseudoUniformizer ((p : Q.plus) : K) := by
    simpa only [Subring.coe_natCast] using hq
  have := Q.plus.isAdicComplete_span_singleton Q.isRingOfIntegralElements.isOpen hb _ hl
  have hr : TestPoint (P := Q) (residueFieldCompletionPoint x.val) (RingHom.id Q.plus) := by
    intro a b
    rw [coe_residueFieldCompletionPoint, vle_ofValuation]
    exact hd a b
  refine ⟨Q.plus, inferInstance, inferInstance, inferInstance, onPlus g,
    ?_, ?_, inferInstance, ?_⟩
  · intro h
    exact hl.isUnit.ne_zero (by rw [h, Subring.coe_zero])
  · intro h
    exact one_ne_zero (IsHausdorff.eq_zero_of_forall_pow_dvd (p : Q.plus)
      (x := 1) fun n => (h.pow n).dvd)
  · have e := hr.comap g
    rw [show g.spaComap _ = x from residueFieldCompletionHom_spaComap_point P x] at e
    exact e

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
