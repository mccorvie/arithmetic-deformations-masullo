module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Chart

/-!
# One point at infinity

The affine line in the normalization theorem is the complement of one
closed point in a smooth proper genus-zero curve over the ground field.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Stacks.AlgebraicGeometry.ProjPolyChart
open CategoryTheory.Limits
open Stacks.ProjectiveLine Stacks.ProjectiveChart
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Masullo.PlaneMap

local notation "pt(" k ")" => Spec (CommRingCat.of k)
local notation "line(" k ")" => 𝔸(ULift (Fin 1); pt(k))

/-- The standard line compactification over an arbitrary field. -/
theorem infinity (k : Type u) [Field k] :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ pt(k)) (a : line(k) ⟶ Y) (o : closedPoints Y),
      IsCurve k q ∧ Smooth q ∧ IsProper q ∧ genus q = 0 ∧
      IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop) ∧
      IsOpenImmersion a ∧ a ≫ q = line(k) ↘ pt(k) ∧ (Set.range a)ᶜ = {o.val} := by
  let q := projToSpecCoeff k 1
  let V := Proj.basicOpen (polyGrading k 1) (MvPolynomial.X (0 : Fin 2))
  let e := chartIsoAffineSpace k 1 0 (Equiv.ulift : ULift (Fin 1) ≃ Fin 1)
  let a := e.inv ≫ V.ι
  have hr : (Set.range a)ᶜ = {pointOfCoord k 0} := by
    have he : Function.Surjective e.inv := (Scheme.homeoOfIso e.symm).surjective
    change (Set.range (V.ι ∘ e.inv))ᶜ = _
    rw [he.range_comp]
    exact compl_range_ι_basicOpen_X_eq_singleton k 0
  have hc : IsClosed ({pointOfCoord k 0} : Set (AlgebraicGeometry.Proj (polyGrading k 1))) := by
    rw [← hr]
    exact a.isOpenEmbedding.isOpen_range.isClosed_compl
  refine ⟨_, q, a, ⟨_, hc⟩, isCurve_of_iso_projectiveLine q (Iso.refl _) (Category.id_comp _),
    smooth_projToSpecCoeff k 1, isProper_of_iso_projectiveLine q (Iso.refl _) (Category.id_comp _),
    Stacks.Curves.genus_projToSpecCoeff_one k, isIso_globalSections_projToSpecCoeff 1,
    inferInstance, ?_, hr⟩
  change (e.inv ≫ V.ι) ≫ q = _
  rw [Category.assoc]
  exact (Iso.inv_comp_eq e).mpr (chart_over k 1 0 Equiv.ulift).symm

end Masullo.PlaneMap
