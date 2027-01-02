module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Compactification
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The normalization coordinate as a single polynomial variable

Identify the coordinate on affine one-space with the ordinary
polynomial variable over the same field.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PlaneMap

namespace Masullo.CurveProjection

local notation "pt(" k ")" => Spec (CommRingCat.of k)
local notation "line(" k ")" => 𝔸(ULift (Fin 1); pt(k))
local notation "poly(" k ")" => Spec (CommRingCat.of (Polynomial k))

/-- A change of affine-line presentation, including its structure map. -/
theorem coordinate (k : Type u) [Field k] :
    ∃ e : poly(k) ≅ line(k), e.hom ≫ line(k) ↘ pt(k) = Spec.algebraMap k (Polynomial k) := by
  let t := MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))
  let a := t.toRingEquiv.toCommRingCatIso
  refine ⟨(Scheme.Spec.mapIso a.op) ≪≫ (AffineSpace.SpecIso _ (.of k)).symm, ?_⟩
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, AffineSpace.SpecIso_inv_over]
  change Spec.map a.hom ≫ _ = _
  rw [← Spec.map_comp]
  change Spec.map _ = Spec.map _
  congr 1
  ext x : 2
  exact t.commutes x

end Masullo.CurveProjection
