module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.CurveProjection_Fibre
public import Masullo.ForMathlib.AlgebraicGeometry.Curves.BranchCount_Regular

/-!
# The affine deficit in integer form

Label the closed exceptional set of the affine projection, then add
the point at infinity before using the projective degree calculation.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Masullo.CurveProjection

/-- Convert the natural-number bound on distinct fibres to the sum of deficits. -/
theorem integer_bound {V : Type u} (S : Finset V) (m : V → ℕ) {n d : ℕ}
    (h : Fintype.card ↥S * d + 1 ≤ n + d + ∑ y : S, m y.val) :
    (∑ y ∈ S, ((d : ℤ) - m y)) + 1 ≤ (n : ℤ) + d := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have ha : (∑ y : S, m y.val) = ∑ y ∈ S, m y := Finset.sum_attach S m
  rw [Fintype.card_coe, ha] at h
  have he : (S.card : ℤ) * d + 1 ≤ (n : ℤ) + d + ∑ y ∈ S, (m y : ℤ) := by
    exact_mod_cast h
  omega

variable {k : Type u} [Field k] [IsAlgClosed k] {U X V Y : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
  [IsCurve k p] [IsCurve k q] [Smooth p] [Smooth q] [IsProper p] [IsProper q]
  (j : U ⟶ X) [IsOpenImmersion j] (g : U ⟶ V)
  (f : X ⟶ Y) (a : V ⟶ Y) [IsOpenImmersion a]

/-- The total affine deficit, for an arbitrary finite closed exceptional set. -/
theorem deficit (sq : IsPullback j g f a)
    (hf : f ≫ q = p) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y)
    (hq : genus q = 0) (hdf : Scheme.Hom.relativeDifferentialsMap f q p (𝟙 (Spec (.of k)))
      (by simpa using hf) ≠ 0)
    (o : closedPoints Y) (ho : (Set.range a)ᶜ = {o.val})
    {n : ℕ} (hn : n + 1 = 2 * genus p + Nat.card ↥(f ⁻¹' {o.val}))
    (S : Finset V) (hc : ∀ y ∈ S, IsClosed ({y} : Set V)) :
    letI := locallyOfFiniteType_of_isCurve_comp k p q f hf
    letI : IsDominant f := isDominant_of_not_constant k p q f hnc
    (∑ y ∈ S, ((degreeOver f : ℤ) - Nat.card ↥(g ⁻¹' {y}))) + 1 ≤
      (n : ℤ) + degreeOver f := by
  let := locallyOfFiniteType_of_isCurve_comp k p q f hf
  let : IsDominant f := isDominant_of_not_constant k p q f hnc
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace q
  let s : Option ↥S → closedPoints Y
    | none => o
    | some y => ⟨a y.val, a.closedPoints_subset_preimage_closedPoints (hc _ y.property)⟩
  have hnmem : o.val ∉ Set.range a := by
    change o.val ∈ (Set.range a)ᶜ
    rw [ho]
    exact Set.mem_singleton _
  have hs : Function.Injective s := by
    rintro (_ | i) (_ | l) he
    · rfl
    · exact (hnmem ⟨l.val, (congrArg Subtype.val he).symm⟩).elim
    · exact (hnmem ⟨i.val, congrArg Subtype.val he⟩).elim
    · exact congrArg some (Subtype.ext (a.isOpenEmbedding.injective (congrArg Subtype.val he)))
  apply integer_bound S (fun y => Nat.card ↥(g ⁻¹' {y}))
  simp_rw [point_count j g f a sq]
  exact BranchCount.affine_bound p q f hf hnc hq hdf s hs hn

end Masullo.CurveProjection
