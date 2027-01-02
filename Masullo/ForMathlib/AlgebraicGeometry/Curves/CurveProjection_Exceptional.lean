module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.CurveProjection_Deficit
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Generic
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.BranchCount_Open

/-!
# A single exceptional set for the projection

The same finite set works for étaleness, the generic cardinality and
the sum of the affine deficits.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PlaneMap

namespace Masullo.CurveProjection

variable {k : Type u} [Field k] [IsAlgClosed k] {U X V Y : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
  [IsCurve k p] [IsCurve k q] [Smooth p] [Smooth q] [IsProper p] [IsProper q]
  (j : U ⟶ X) [IsOpenImmersion j] (g : U ⟶ V)
  (f : X ⟶ Y) (a : V ⟶ Y) [IsOpenImmersion a]

/-- Establish all of the geometric and numerical properties of the exceptional set
for the restriction of a map of compact curves to the affine chart. -/
theorem exceptional [CharZero k] (sq : IsPullback j g f a)
    (hf : f ≫ q = p) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y)
    (hq : genus q = 0)
    (o : closedPoints Y) (ho : (Set.range a)ᶜ = {o.val})
    {n : ℕ} (hn : n + 1 = 2 * genus p + Nat.card ↥(f ⁻¹' {o.val})) :
    ∃ (S : Finset V) (W : V.Opens) (d : ℕ),
      Surjective g ∧ (∀ b ∈ S, IsClosed ({b} : Set V)) ∧ (∀ b ∉ S, b ∈ W) ∧
      Etale (g ∣_ W) ∧
      (∀ b ∉ S, IsClosed ({b} : Set V) → Nat.card ↥(g ⁻¹' {b}) = d) ∧
      (∑ b ∈ S, ((d : ℤ) - Nat.card ↥(g ⁻¹' {b}))) + 1 ≤ (n : ℤ) + d := by
  classical
  let : LocallyOfFiniteType f := locallyOfFiniteType_of_isCurve_comp k p q f hf
  have := isFinite_of_not_constant k p q f hf hnc
  have := isDominant_of_not_constant k p q f hnc
  have : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace q
  have hdf := differential_ne_zero p q f hf hnc
  obtain ⟨B, hB, het⟩ := ((genericallyEtale_tfae p q f hf).out 1 4).mp hdf
  obtain ⟨W, hs, hc, hw⟩ := BranchCount.good_chart p f a B
  let S := hs.toFinset
  have hc' (b) (hb : b ∈ S) : IsClosed ({b} : Set V) := hc b (hs.mem_toFinset.mp hb)
  have hw' (b) (hb : b ∉ S) : b ∈ W :=
    of_not_not fun h => hb (hs.mem_toFinset.mpr h)
  refine ⟨S, W, degreeOver f, pullback_surjective j g f a sq, hc', hw',
    restrict_etale j g f a sq B W hw, ?_, deficit p q j g f a sq hf hnc hq hdf o ho hn S hc'⟩
  intro b hb he
  rw [point_count j g f a sq]
  exact BranchCount.regular p q f hf hnc B ⟨a b, a.closedPoints_subset_preimage_closedPoints he⟩
    (hw b (hw' b hb))

end Masullo.CurveProjection
