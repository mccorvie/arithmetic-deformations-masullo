module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Scalars
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms_Maps
import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Smooth.Flat

/-!
# The scalar test for the actual pullback on affine de Rham cochains
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits KaehlerDifferential
open scoped TensorProduct
universe u

variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra S C]

/-- Smooth affine forms are flat over the base in each degree. -/
theorem forms_flat (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Smooth R B] (n : ℕ) : Module.Flat R ((deRhamComplex R B).X n) := by
  have : Module.Projective B (⋀[B]^n (KaehlerDifferential R B)) := exteriorPower.instProjective n
  have : Module.Flat B (⋀[B]^n (KaehlerDifferential R B)) := Module.Flat.of_projective
  exact Module.Flat.trans R B (⋀[B]^n (KaehlerDifferential R B))

/-- The number of generators of the differentials bounds the complex. -/
theorem forms_bound (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Smooth R B] : ∃ d, ∀ n : ℕ, d < n → IsZero ((deRhamComplex R B).X n) := by
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := B) (M := KaehlerDifferential R B)
  exact ⟨d, fun n hn ↦ ModuleCat.isZero_iff_subsingleton.mpr
    (exteriorPower.subsingleton_of_span_eq_top_of_card_lt v hv n (by rw [Nat.card_fin]; exact hn))⟩

/-- Paper: Complete II.3.5.2.2, p. 190. In a pushout of coefficient algebras,
the transpose of the stated pullback is the exterior-power base change. -/
theorem pull_mate (σ : R →+* S) (f : B →+* C)
    (hf : f.comp (algebraMap R B) = (algebraMap S C).comp σ)
    (hp : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom (algebraMap R B))
      (CommRingCat.ofHom (algebraMap S C)) (CommRingCat.ofHom f)) (k : ℕ) :
    IsIso (mate σ ((AmbientForms.pull σ f hf).f k)) := by
  let := σ.toAlgebra
  let := f.toAlgebra
  let := ((algebraMap S C).comp σ).toAlgebra
  have : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' hf.symm
  have : Algebra.IsPushout R S B C := CommRingCat.isPushout_iff_isPushout.mp hp
  let ψ := IsLocalization.exteriorPowerMap C (KaehlerDifferential.map R S B C)
  have h := KaehlerDifferential.isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := R) (A' := S) (B := B) (B' := C) ψ
    (IsLocalization.exteriorPowerMap_ιMulti C (KaehlerDifferential.map R S B C))
  let i : (ModuleCat.extendScalars σ).obj ((deRhamComplex R B).X k) ≅
      (deRhamComplex S C).X k := (h.1 k).equiv.toModuleIso
  suffices mate σ ((AmbientForms.pull σ f hf).f k) = i.hom by rw [this]; infer_instance
  let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} σ
  refine (Equiv.symm_apply_eq (a.homEquiv _ _)).mpr ?_
  refine Eq.trans ?_ (a.homEquiv_unit _ _ i.hom).symm
  refine AmbientForms.deRham_ext fun m w ↦ ?_
  refine (AmbientForms.pull_apply σ f hf m w).trans ?_
  change _ = (h.1 k).equiv (1 ⊗ₜ[R] (m • exteriorPower.ιMulti B k (fun j ↦ D R B (w j))))
  rw [IsBaseChange.equiv_tmul, one_smul, LinearMap.restrictScalars_apply, map_smul]
  dsimp only [ψ]
  rw [IsLocalization.exteriorPowerMap_ιMulti, ← IsScalarTower.algebraMap_smul C]
  simp only [KaehlerDifferential.map_D]
  rfl

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
