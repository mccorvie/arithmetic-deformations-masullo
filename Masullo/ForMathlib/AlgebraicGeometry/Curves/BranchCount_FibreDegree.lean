module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.SecondCohomologyPullbackDegree

/-!
# Degree of a fibre over an algebraically closed field

Compute the degree of the pullback of a closed point on the divisor class
group, retaining the multiplicity of each distinct point in its fibre.
-/

public section
noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace Masullo.BranchCount

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
  [IsCurve k p] [IsCurve k q] [Smooth p] [Smooth q] [IsProper p] [IsProper q]
  (f : X ⟶ Y)

/-- The sum of the lengths of the local fibres is the degree of the map. -/
theorem fibre_degree (hf : f ≫ q = p) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y)
    (y : closedPoints Y) :
    letI := locallyOfFiniteType_of_isCurve_comp k p q f hf
    letI : IsDominant f := isDominant_of_not_constant k p q f hnc
    (∑ x : ↥(curveClosedPointFibre p q f hf hnc y), f.ramificationLength x.val.val) =
      degreeOver f := by
  let := locallyOfFiniteType_of_isCurve_comp k p q f hf
  let : IsDominant f := isDominant_of_not_constant k p q f hnc
  have e := curveClassGroupDegree_curveClassGroupRamifiedPullback p q f hf hnc
    (QuotientAddGroup.mk (Finsupp.single y (1 : ℤ)) : curveClassGroup q)
  rw [curveClassGroupRamifiedPullback_single p q f hf hnc, curveClassGroupDegree_mk,
    curveClassGroupDegree_mk, ← Finsupp.sum_finsetSum_index (fun _ => rfl)
      (fun _ _ _ => rfl)] at e
  simp only [Finsupp.sum_single_index (h := fun _ n => n) rfl, mul_one] at e
  exact_mod_cast e

end Masullo.BranchCount
