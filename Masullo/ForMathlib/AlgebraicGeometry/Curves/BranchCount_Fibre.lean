module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.BranchCount_FibreDegree

/-!
# Fibre counts in terms of geometric points

Over a closed value of a finite map all the points are closed. This
relates the support of the pullback divisor to the set-theoretic fibre.
-/

public section
noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace Masullo.BranchCount

/-- A finite map has only closed points over a closed value. -/
theorem closed_of_fibre {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (y : closedPoints Y) (x : ↥(f ⁻¹' {y.val})) : IsClosed ({x.val} : Set X) := by
  have hs : IsClosed (f ⁻¹' {y.val}) := (show IsClosed ({y.val} : Set Y) from y.property).preimage
    f.continuous
  have : DiscreteTopology ↥(f ⁻¹' {y.val}) :=
    isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton _)
  simpa only [Set.image_singleton] using hs.isClosedMap_subtypeVal {x} (isClosed_discrete _)

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
  [IsCurve k p] [IsCurve k q] [Smooth p] [Smooth q] [IsProper p] [IsProper q]
  (f : X ⟶ Y)

omit [IsAlgClosed k] [Smooth p] [Smooth q] in
/-- The closed-point fibre finset has exactly the cardinality of the point fibre. -/
theorem count_closed (hf : f ≫ q = p) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y)
    (y : closedPoints Y) :
    Nat.card ↥(curveClosedPointFibre p q f hf hnc y) = Nat.card ↥(f ⁻¹' {y.val}) := by
  have := isFinite_of_not_constant k p q f hf hnc
  refine Nat.card_congr
    { toFun := fun x => ⟨x.val.val, (mem_curveClosedPointFibre p q f hf hnc y x.val).mp
        x.property⟩
      invFun := fun x => ⟨⟨x.val, closed_of_fibre f y x⟩,
        (mem_curveClosedPointFibre p q f hf hnc y _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [IsAlgClosed k] [Smooth p] [Smooth q] in
/-- Distinct target values index disjoint fibres. -/
theorem distinct (hf : f ≫ q = p) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y)
    {ι : Type*} (s : ι → closedPoints Y) (hs : Function.Injective s) :
    Function.Injective (fun a : (Σ i, ↥(curveClosedPointFibre p q f hf hnc (s i))) =>
      a.2.val) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ (h : a.val = b.val)
  have hi := (mem_curveClosedPointFibre p q f hf hnc (s i) a.val).mp a.property
  have hj := (mem_curveClosedPointFibre p q f hf hnc (s j) b.val).mp b.property
  rw [h, hj] at hi
  obtain rfl := hs (Subtype.ext hi)
  rw [Subtype.ext h]

end Masullo.BranchCount
