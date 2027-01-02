module

public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Spanning persists on a principal open, universally
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct

universe u
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem quotient_trivial (P : Submodule R M) (K : Type*) [Field K] [Algebra R K]
    (h : P.baseChange K = ⊤) : Subsingleton (K ⊗[R] (M ⧸ P)) := by
  let f := P.mkQ.baseChange K
  have H : P.baseChange K ≤ LinearMap.ker f := by
    rw [Submodule.baseChange_le_iff_le_comap]
    intro x hx
    change f ((1 : K) ⊗ₜ[R] x) = 0
    rw [show f = P.mkQ.baseChange K from rfl, LinearMap.baseChange_tmul,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx,
      TensorProduct.tmul_zero]
  have hz : ∀ y, f y = 0 := fun y => H (h.symm ▸ Submodule.mem_top)
  have hs : Function.Surjective f := LinearMap.baseChange_surjective K P.mkQ_surjective
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  exact (hz a).trans (hz b).symm

private theorem spans_of_invert (P : Submodule R M) {s : R}
    (hs : s ∈ Module.annihilator R (M ⧸ P))
    (D : Type*) [CommRing D] [Algebra R D] (hu : IsUnit (algebraMap R D s)) :
    P.baseChange D = ⊤ := by
  rw [eq_top_iff, ← Submodule.baseChange_top (R := R) (M := M) D,
    Submodule.baseChange_le_iff_le_comap]
  intro x _
  change (1 : D) ⊗ₜ[R] x ∈ P.baseChange D
  rw [← Submodule.smul_mem_iff_of_isUnit _ hu, IsScalarTower.algebraMap_smul,
    ← TensorProduct.tmul_smul]
  apply Submodule.tmul_mem_baseChange_of_mem
  exact (Submodule.Quotient.mk_eq_zero P).mp (Module.mem_annihilator.mp hs (P.mkQ x))

/-- If a family in a finite module spans at q, some single s outside q
makes its scalar extension span over *every* algebra inverting s. -/
theorem span_on_open [Module.Finite R M] {ι : Type*} (v : ι → M) (q : PrimeSpectrum R)
    (h : Submodule.span q.asIdeal.ResidueField (Set.range fun i =>
      (1 : q.asIdeal.ResidueField) ⊗ₜ[R] v i) = ⊤) :
    ∃ s : R, s ∉ q.asIdeal ∧ ∀ (D : Type u) [CommRing D] [Algebra R D],
      IsUnit (algebraMap R D s) →
      Submodule.span D (Set.range fun i => (1 : D) ⊗ₜ[R] v i) = ⊤ := by
  let P := Submodule.span R (Set.range v)
  have H : P.baseChange q.asIdeal.ResidueField = ⊤ := by
    rw [Submodule.baseChange_span, ← Set.range_comp]
    exact h
  have hq : ¬ Module.annihilator R (M ⧸ P) ≤ q.asIdeal := by
    intro hq
    have ht := (Module.mem_support_iff_nontrivial_residueField_tensorProduct q).mp
      (Module.mem_support_iff_of_finite.mpr hq)
    exact (not_nontrivial_iff_subsingleton.mpr (quotient_trivial P _ H)) ht
  obtain ⟨s, hs, hn⟩ := Set.not_subset.mp hq
  refine ⟨s, hn, fun D _ _ hu => ?_⟩
  have H' := spans_of_invert P hs D hu
  rw [Submodule.baseChange_span, ← Set.range_comp] at H'
  exact H'

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
