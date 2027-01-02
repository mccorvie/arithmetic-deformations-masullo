module

public import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzLocal
public import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzGenus
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Variety.BaseFieldResidueField

/-!
# The local term of the different

Keep the residue degree in the local contribution, so that it is
literally the term of the Riemann–Hurwitz formula.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Stacks.Discriminant
open Stacks.DiscreteValuationRing.Ramification

namespace Masullo.BranchCount

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
  [IsCurve k p] [IsCurve k q] [Smooth p] [Smooth q]
  (f : X ⟶ Y)

/-- A closed point's contribution to the degree of the different. -/
@[expose] def weight [LocallyOfFiniteType f] (x : closedPoints X) : ℕ :=
  letI : Algebra k (X.presheaf.stalk x.val) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x.val (by simp)).hom.toAlgebra
  (Module.length (X.presheaf.stalk x.val)
      (X.presheaf.stalk x.val ⧸ IdealSheafData.stalk (kaehlerDifferent f) x.val)).toNat *
    Module.finrank k (IsLocalRing.ResidueField (X.presheaf.stalk x.val))

omit [Smooth p] in
/-- The residue field at a closed point has positive degree over the ground field. -/
theorem residue_positive (x : closedPoints X) :
    letI : Algebra k (X.presheaf.stalk x.val) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x.val (by simp)).hom.toAlgebra
    0 < Module.finrank k (IsLocalRing.ResidueField (X.presheaf.stalk x.val)) := by
  let : Algebra k (X.presheaf.stalk x.val) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x.val (by simp)).hom.toAlgebra
  have : Module.Finite k (IsLocalRing.ResidueField (X.presheaf.stalk x.val)) :=
    (finite_residueField_base_iff k p x.val).mp (finite_residueField_of_isClosed p x.property)
  exact Module.finrank_pos

/-- Finiteness of the length permits passing the ramification inequality to natural numbers. -/
theorem different_length_ne_top (hf : f ≫ q = p)
    (hgen : ∃ U : X.Opens, Nonempty U ∧ Etale (U.ι ≫ f))
    (x : closedPoints X) :
    letI := locallyOfFiniteType_of_isCurve_comp k p q f hf
    Module.length (X.presheaf.stalk x.val)
      (X.presheaf.stalk x.val ⧸ IdealSheafData.stalk (kaehlerDifferent f) x.val) ≠ ⊤ := by
  let := locallyOfFiniteType_of_isCurve_comp k p q f hf
  have h := isEffectiveCartierDivisor_kaehlerDifferent_of_exists_etale_comp_ι p q f hf hgen
  obtain ⟨g, he, hg⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor h x.val
  have : IsDiscreteValuationRing (X.presheaf.stalk x.val) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k p x.property
  rw [he]
  exact Ring.ord_ne_top hg

/-- The local ramification index costs at most one plus the weighted different. -/
theorem index_le_weight (hf : f ≫ q = p) [IsDominant f]
    (hgen : ∃ U : X.Opens, Nonempty U ∧ Etale (U.ι ≫ f)) (x : closedPoints X) :
    letI := locallyOfFiniteType_of_isCurve_comp k p q f hf
    letI := (f.stalkMap x.val).hom.toAlgebra
    ramificationIdx (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) ≤
      weight p f x + 1 := by
  let := locallyOfFiniteType_of_isCurve_comp k p q f hf
  let := (f.stalkMap x.val).hom.toAlgebra
  have h := ENat.toNat_le_toNat
    (ramificationIdx_sub_one_le_multiplicity_kaehlerDifferent p q f hf x.property)
    (different_length_ne_top p q f hf hgen x)
  rw [ENat.toNat_natCast] at h
  exact (Nat.sub_le_iff_le_add).mp (h.trans (Nat.le_mul_of_pos_right _ (residue_positive p x)))

end Masullo.BranchCount
