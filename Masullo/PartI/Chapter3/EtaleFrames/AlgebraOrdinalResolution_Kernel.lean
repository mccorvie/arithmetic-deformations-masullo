module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Normalized
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Normalize
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Acyclic

/-!
# Normalization on cosimplicial modules

Paper: Complete I.3.5.5.1, pp. 107–108. The two descriptions of the kernel complex
have the same coefficients and the same differential.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Masullo.Foundations.ChartSite Masullo.ADII.Scholze
open Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "Alt" => alternatingCofaceMapComplex M
variable (F : CosimplicialObject (ModuleCat.{0} R))

private def kernels (n : ℕ) :
    RelativeTotal.term F n ≃ₗ[R] cosimplicialNormSubmodule F n :=
  LinearEquiv.ofEq _ _ (by cases n <;> rfl)

private theorem kernels_d (n : ℕ) (x : RelativeTotal.term F n) :
    ((moduleNormalization F).d n (n+1)).hom (kernels F n x) =
      kernels F (n+1) (RelativeTotal.step F n x) := by
  rw [moduleNormalization_d]
  apply Subtype.ext
  change cosimplicialCofaceSum F n x.val = (RelativeTotal.step F n x).val
  rw [RelativeTotal.step_val]
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

private def fromKernel : RelativeTotal.normalized F ⟶ moduleNormalization F :=
  CochainComplex.ofHom (fun n => (kernels F n).toModuleIso.hom) (fun n => by
    rw [RelativeTotal.normalized_d]
    exact ModuleCat.hom_ext (LinearMap.ext (fun x => (kernels_d F n x).symm)))

private theorem fromKernel_iso : IsIso (fromKernel F) := by
  have (n : ℕ) : IsIso ((fromKernel F).f n) :=
    inferInstanceAs (IsIso (kernels F n).toModuleIso.hom)
  exact HomologicalComplex.Hom.isIso_of_components _

theorem normalized_exact (n : ℕ) :
    ((Alt).obj F).ExactAt n ↔ (moduleNormalization F).ExactAt n := by
  have := RelativeTotal.inclusion_quasiIso F
  have := fromKernel_iso F
  exact (exactAt_iff_of_quasiIsoAt ((RelativeTotal.inclusion R).app F) n).symm.trans
    (exactAt_iff_of_quasiIsoAt (fromKernel F) n)

theorem strings_is_roos : strings F = cosimp F := by rfl

theorem roos_of_strings (h : ∀ n : ℕ, (moduleNormalization (strings F)).ExactAt (n+1)) :
    RoAcyclic F := by
  intro n x hx
  have he := (normalized_exact (strings F) (n+1)).mpr (h n)
  rw [strings_is_roos] at he
  change (Masullo.Roos.complexFunctor.obj F).ExactAt (n+1) at he
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at he
  exact he x hx

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
