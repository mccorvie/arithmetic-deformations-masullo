module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.OrzechProperty

/-!
# Rescaling a power basis by an invertible scalar
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct
open Polynomial AdjoinRoot

universe u
variable {U E : Type u} [CommRing U] [CommRing E] [Algebra U E]

/-- The scaled relation still presents the algebra, also in rank zero. -/
theorem scaled_model [Nontrivial U] (b : PowerBasis U E) {s : U} (hs : IsUnit s) :
    ∃ e : AdjoinRoot (b.minpolyGen.scaleRoots s) ≃ₐ[U] E,
      e (root _) = algebraMap U E s * b.gen := by
  let F := b.minpolyGen.scaleRoots s
  have hF : F.Monic := by
    unfold F
    rw [monic_scaleRoots_iff]
    exact b.minpolyGen_monic
  have hn : F.natDegree = b.dim := (natDegree_scaleRoots _ _).trans b.natDegree_minpolyGen
  let y := algebraMap U E s * b.gen
  have hy : aeval y F = 0 := scaleRoots_eval₂_eq_zero (algebraMap U E) b.aeval_minpolyGen
  let f := liftAlgHom F (Algebra.ofId U E) y hy
  have hfy : f (root F) = y := liftAlgHom_root _ _ _ _
  have hs' : Function.Surjective f := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← b.adjoin_gen_eq_top, Algebra.adjoin_le_iff]
    refine Set.singleton_subset_iff.mpr ?_
    obtain ⟨t, ht⟩ := hs.exists_left_inv
    refine ⟨algebraMap U (AdjoinRoot F) t * root F, ?_⟩
    change f (algebraMap U (AdjoinRoot F) t * root F) = b.gen
    rw [map_mul, f.commutes, hfy, show y = algebraMap U E s * b.gen from rfl,
      ← mul_assoc, ← map_mul, ht, map_one, one_mul]
  have : Module.Finite U E := .of_basis b.basis
  let L := (powerBasis' hF).basis.equiv b.basis (finCongr hn)
  have hi := OrzechProperty.injective_of_surjective_of_injective
    L.toLinearMap f.toLinearMap L.injective hs'
  exact ⟨AlgEquiv.ofBijective f ⟨hi, hs'⟩, hfy⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
