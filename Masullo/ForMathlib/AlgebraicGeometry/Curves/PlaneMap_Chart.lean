module

public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.Complement
public import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineProperties
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.CoefficientAlgebra

/-!
# The affine chart and its point at infinity

The projective line is taken in the polynomial Proj model. The chart is
over the given field, with the same coordinates as Noether normalization.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Stacks.AlgebraicGeometry.ProjPolyChart
open CategoryTheory.Limits
open Stacks.ProjectiveLine Stacks.ProjectiveChart
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Masullo.PlaneMap

variable (k : Type u) [Field k]

/-- The affine chart respects the two structure morphisms to the field. -/
theorem chart_over (n : ℕ) (i : Fin (n + 1)) {ι : Type u} (e : ι ≃ Fin n) :
    (chartIsoAffineSpace k n i e).hom ≫ 𝔸(ι; Spec (.of k)) ↘ Spec (.of k) =
      (Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)).ι ≫ projToSpecCoeff k n := by
  let E := Proj.basicOpenIsoSpec (polyGrading k n) (MvPolynomial.X i)
    (X_mem_one k n i) Nat.one_pos
  apply (cancel_epi E.inv).mp
  rw [← Category.assoc E.inv (Proj.basicOpen _ _).ι]
  have h : E.inv ≫ (Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)).ι ≫
      projToSpecCoeff k n = Spec.map (CommRingCat.ofHom (coeffToAway k n i)) :=
    (Category.assoc _ _ _).symm.trans
      (Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff k n i)
  rw [Category.assoc, h]
  let a := (MvPolynomial.renameEquiv k e).toRingEquiv.trans (chartRingEquiv k i)
  change E.inv ≫ (E.hom ≫ Spec.map a.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso ι (.of k)).inv) ≫ _ = _
  rw [Category.assoc, E.inv_hom_id_assoc, Category.assoc, AffineSpace.SpecIso_inv_over,
    ← Spec.map_comp]
  congr 1
  ext r : 2
  change chartRingEquiv k i ((MvPolynomial.rename e) (MvPolynomial.C r)) = coeffToAway k n i r
  rw [MvPolynomial.rename_C, chartRingEquiv_C]
  rfl

end Masullo.PlaneMap
