module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Simultaneous separation over a field with infinite scalar image
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct

universe u
variable {R B Ω : Type*} [CommRing R] [CommRing B] [Algebra R B] [Field Ω] [Algebra R Ω]

private theorem avoid_linear {ι : Type*} (f : ι → B →ₗ[R] Ω)
    (hf : ∀ i, ∃ b, f i b ≠ 0) (hR : (Set.range (algebraMap R Ω)).Infinite)
    (s : Finset ι) : ∃ b : B, ∀ i ∈ s, f i b ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf j
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hR.exists_notMem_finset
      ((insert j s).image fun i => -(f i a) / f i b)
    refine ⟨a + r • b, fun i hi h => hr (Finset.mem_image.mpr ⟨i, hi, ?_⟩)⟩
    rw [map_add, map_smul, Algebra.smul_def] at h
    have hbi : f i b ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at h
      rcases Finset.mem_insert.mp hi with rfl | hs
      · exact hb h0
      · exact ha _ hs h
    exact ((eq_div_iff hbi).mpr (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h))).symm

/-- One element of the original algebra separates all the geometric
points in a finite family, even if the base is not itself a field. -/
theorem separate_homs {ι : Type*} [Finite ι] (f : ι → B →ₐ[R] Ω)
    (hf : Function.Injective f) (hR : (Set.range (algebraMap R Ω)).Infinite) :
    ∃ b : B, Function.Injective (fun i => f i b) := by
  classical
  let := Fintype.ofFinite ι
  let D := {d : ι × ι // d.1 ≠ d.2}
  let g : D → B →ₗ[R] Ω := fun d => (f d.val.1).toLinearMap - (f d.val.2).toLinearMap
  have hg (d : D) : ∃ b, g d b ≠ 0 := by
    by_contra! h
    exact d.property (hf (AlgHom.ext fun b => sub_eq_zero.mp (h b)))
  have : Finite D := Finite.of_injective (@Subtype.val (ι × ι) _) Subtype.val_injective
  let := Fintype.ofFinite D
  obtain ⟨b, hb⟩ := avoid_linear g hg hR Finset.univ
  refine ⟨b, fun i j he => Classical.byContradiction fun hn => ?_⟩
  exact hb ⟨(i, j), hn⟩ (Finset.mem_univ _) (sub_eq_zero.mpr he)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
