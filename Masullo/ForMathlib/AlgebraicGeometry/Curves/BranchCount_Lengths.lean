module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.BranchCount_Local
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.RamifiedDivisorDirectImage

/-!
# Divisor pullback and the different

The length of the fibre at a point is the ramification index. Bound it
using the different, and check that only finitely many points contribute.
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

/-- On a smooth curve the local fibre length is the ramification index. -/
theorem length_eq_index (hf : f ≫ q = p) [IsDominant f] (x : closedPoints X) :
    letI := (f.stalkMap x.val).hom.toAlgebra
    f.ramificationLength x.val =
      ramificationIdx (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) := by
  let := (f.stalkMap x.val).hom.toAlgebra
  obtain ⟨_, _, _, _⟩ := localRings_of_isClosed p q f hf x.property
  rw [Scheme.Hom.ramificationLength_eq]
  have he := map_maximalIdeal_eq_maximalIdeal_pow_ramificationIdx
    (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val)
  change (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x.val))).map (f.stalkMap x.val).hom =
    _ at he
  rw [he,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_natCast]

/-- The multiplicity used in the pullback of a closed point admits a local bound. -/
theorem length_le_weight (hf : f ≫ q = p) [IsDominant f]
    (hgen : ∃ U : X.Opens, Nonempty U ∧ Etale (U.ι ≫ f)) (x : closedPoints X) :
    letI := locallyOfFiniteType_of_isCurve_comp k p q f hf
    f.ramificationLength x.val ≤ weight p f x + 1 := by
  rw [length_eq_index p q f hf x]
  exact index_le_weight p q f hf hgen x

omit [IsCurve k p] [Smooth p] in
/-- A different finite over the ground field has only finitely many nonzero weights. -/
theorem weight_finite [LocallyOfFiniteType f] [IsFinite ((kaehlerDifferent f).subschemeι ≫ p)] :
    (Function.support (weight p f)).Finite := by
  let R := kaehlerDifferent f
  have hR : Set.Finite (Set.univ : Set R.subscheme) := by
    simpa only [Set.preimage_univ] using
      (R.subschemeι ≫ p).finite_preimage (Set.finite_univ (α := Spec (.of k)))
  have hs : (R.support : Set X).Finite := by
    rw [← R.range_subschemeι]
    simpa only [Set.image_univ] using hR.image R.subschemeι
  refine (hs.preimage (f := (Subtype.val : closedPoints X → X)) Subtype.val_injective.injOn).subset ?_
  intro x hx
  by_contra h
  change x.val ∉ (R.support : Set X) at h
  apply hx
  have he : Module.length (X.presheaf.stalk x.val)
      (X.presheaf.stalk x.val ⧸ IdealSheafData.stalk R x.val) = 0 := by
    rw [(Stacks.Divisors.stalk_eq_top_iff_notMem_support R x.val).mpr h]
    exact Module.length_eq_zero_iff.mpr (Ideal.Quotient.subsingleton_iff.mpr rfl)
  unfold weight
  rw [he, ENat.toNat_zero, zero_mul]

end Masullo.BranchCount
