module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TestField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.ValuedField

/-!
# Representing an arbitrary separated valuation test by an adic point
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    (p : ℕ) [IsHausdorff (Ideal.span {(p : V)}) V]

private theorem valued_test {K : Type u} [Field K] {Γ : Type u}
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] [Algebra V K]
    (h : (Valued.v (R := K)).Integers V) (hp : (p : V) ≠ 0) (hn : ¬ IsUnit (p : V)) :
    ∃ (K : Type u) (_ : Field K) (_ : TopologicalSpace K) (_ : IsTopologicalRing K)
      (_ : IsHuberRing K) (Q : Huber.Pair K) (w : spa Q.plus) (d : V →+* Q.plus),
      IsPseudoUniformizer (p : K) ∧ IsBounded (Q.plus : Set K) ∧
      ∀ a b : V, w.val.toValuativeRel.vle (d a : K) (d b : K) ↔ b ∣ a := by
  have ht := test_pseudo p h hp hn
  have := IsTateRing.of_valued K ht.isTopologicallyNilpotent ht.isUnit.ne_zero
  let Q : Huber.Pair K := ⟨(Valued.v (R := K)).valuationSubring.toSubring,
    isRingOfIntegralElements_valuationSubring K⟩
  let d : V →+* Q.plus := (algebraMap V K).codRestrict _ (fun x =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (h.map_le_one x))
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, Q,
    valuedSpaPoint K, d, ht, isBounded_valuationSubring K, ?_⟩
  intro a b
  rw [coe_valuedSpaPoint, vle_ofValuation]
  exact h.le_iff_dvd (x := a) (y := b)

/-- A test with any separated valuation ring, realized in the same
universe with its original divisibility relation. -/
theorem test_field (hp : (p : V) ≠ 0) (hn : ¬ IsUnit (p : V)) :
    ∃ (K : Type u) (_ : Field K) (_ : TopologicalSpace K) (_ : IsTopologicalRing K)
      (_ : IsHuberRing K) (Q : Huber.Pair K) (w : spa Q.plus) (d : V →+* Q.plus),
      IsPseudoUniformizer (p : K) ∧ IsBounded (Q.plus : Set K) ∧
      ∀ a b : V, w.val.toValuativeRel.vle (d a : K) (d b : K) ↔ b ∣ a := by
  let F := FractionRing V
  let v := ValuationRing.valuation V F
  let K := WithVal v
  let f : V →+* K := (WithVal.equiv v).symm.toRingHom.comp (algebraMap V F)
  let : Algebra V K := f.toAlgebra
  have h := ValuationRing.integers V F
  have hK : (Valued.v (R := K)).Integers V := by
    refine ⟨(WithVal.equiv v).symm.injective.comp h.hom_inj, h.map_le_one, ?_⟩
    intro x hx
    obtain ⟨a, ha⟩ := h.exists_of_le_one (r := (WithVal.equiv v) x) hx
    exact ⟨a, (WithVal.equiv v).injective (by
      change (WithVal.equiv v) ((WithVal.equiv v).symm (algebraMap V F a)) = _
      rw [RingEquiv.apply_symm_apply, ha])⟩
  exact valued_test p hK hp hn

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
