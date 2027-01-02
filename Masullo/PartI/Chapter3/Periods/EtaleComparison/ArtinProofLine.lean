module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPlane
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Topology.Algebra.PointTopology.Smooth.Basic

/-!
# Projection of a smooth affine chart to the complex line
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Polynomial Filter Topology Set
open scoped TauCeti.PointTopology

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A]

/-- The parameter of a complex point under the projection to the line. -/
@[expose] def parameter (x : A →ₐ[ℂ] ℂ) : ℂ := x (algebraMap ℂ[X] A X)

theorem parameter_comp (x : A →ₐ[ℂ] ℂ) :
    x.toRingHom.comp (algebraMap ℂ[X] A) = evalRingHom (parameter x) := by
  apply Polynomial.ringHom_ext
  · intro a
    change x (algebraMap ℂ[X] A (algebraMap ℂ ℂ[X] a)) = eval _ (C a)
    rw [← IsScalarTower.algebraMap_apply, x.commutes, eval_C]
    rfl
  · exact (eval_X (x := parameter x)).symm

/-- Every nonempty classical open meets points away from any finite
set of parameters. -/
theorem exists_parameter [Algebra.Smooth ℂ[X] A] {U : Set (A →ₐ[ℂ] ℂ)} (h : IsOpen U)
    (hu : U.Nonempty) {s : Set ℂ} (hs : s.Finite) : ∃ x ∈ U, parameter x ∉ s := by
  have hop : IsOpenMap (parameter (A := A)) := by
    let φ := IsScalarTower.toAlgHom ℂ ℂ[X] A
    have he : φ.toRingHom.Smooth := RingHom.smooth_algebraMap.mpr inferInstance
    convert (TauCeti.PointTopology.polynomialHomeomorph ℂ ℂ).isOpenMap.comp
      (AlgHom.isOpenMap_comap_of_smooth φ he) using 1
    funext x
    rw [Function.comp_apply, TauCeti.PointTopology.polynomialHomeomorph_apply]
    rfl
  by_contra! hf
  obtain ⟨z, hz⟩ := hu.image parameter
  exact infinite_of_mem_nhds z ((hop U h).mem_nhds hz) (hs.subset (Set.image_subset_iff.mpr hf))

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
