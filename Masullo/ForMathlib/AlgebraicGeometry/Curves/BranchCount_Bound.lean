module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.BranchCount_Counting
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.BranchCount_Lengths
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.BranchCount_Fibre
public import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzFormula
public import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch

/-!
# Riemann–Hurwitz for the projection of a punctured curve

The fibre at infinity is exactly the deleted set. Its cardinality
therefore enters the rank of the open curve. Only affine branch values
remain in the resulting inequality.
-/

public section
noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Discriminant

namespace Masullo.BranchCount

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
  [IsCurve k p] [IsCurve k q] [Smooth p] [Smooth q] [IsProper p] [IsProper q]
  (f : X ⟶ Y)

/-- On a smooth proper curve over an algebraically closed field the affine
fibres of a generically étale map to a genus-zero curve satisfy the bound
for a two-open partition of the punctured curve. -/
theorem affine_bound (hf : f ≫ q = p) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y)
    (hq : genus q = 0) (hdf : Scheme.Hom.relativeDifferentialsMap f q p (𝟙 (Spec (.of k)))
      (by simpa using hf) ≠ 0)
    {ι : Type*} [Fintype ι] (s : Option ι → closedPoints Y) (hs : Function.Injective s)
    {n : ℕ} (hn : n + 1 = 2 * genus p + Nat.card ↥(f ⁻¹' {(s none).val})) :
    letI := locallyOfFiniteType_of_isCurve_comp k p q f hf
    letI : IsDominant f := isDominant_of_not_constant k p q f hnc
    Fintype.card ι * degreeOver f + 1 ≤
      n + degreeOver f + ∑ i, Nat.card ↥(f ⁻¹' {(s (some i)).val}) := by
  let := locallyOfFiniteType_of_isCurve_comp k p q f hf
  let : IsDominant f := isDominant_of_not_constant k p q f hnc
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := k) (f := p)
  have : IsIntegral Y := IsCurve.toIsVariety.toIsIntegral (k := k) (f := q)
  have := isIso_globalSections_of_isAlgClosed k p
  have := isIso_globalSections_of_isAlgClosed k q
  have := isFinite_kaehlerDifferent_subscheme p q f hf hdf
  have hgen := ((genericallyEtale_tfae p q f hf).out 1 4).mp hdf
  have hr : 2 * (genus p : ℤ) - 2 =
      -2 * (degreeOver f : ℤ) + (↑(∑ᶠ x : closedPoints X, weight p f x) : ℤ) := by
    have h := two_mul_genus_sub_two_eq_degreeOver_mul_add_finsum p q f hf hdf
    simp only [hq, Nat.cast_zero, mul_zero, zero_sub] at h
    exact h
  simp_rw [← count_closed p q f hf hnc] at hn ⊢
  refine rank_bound (fun i => ↥(curveClosedPointFibre p q f hf hnc (s i)))
    (fun a => a.2.val) (distinct p q f hf hnc s hs) (weight p f)
    (weight_finite p f) hr hn ?_
  intro i
  rw [← fibre_degree p q f hf hnc (s i)]
  exact Finset.sum_le_sum fun a _ => length_le_weight p q f hf hgen a.val

end Masullo.BranchCount
