module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.BranchCount_Bound

/-!
# Cardinality of unramified fibres

The degree calculation uses the same local length at every value.
On the étale locus that length is exactly one.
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

omit [IsAlgClosed k] [IsProper p] [IsProper q] in
/-- The local fibre at an étale point has length one. -/
theorem length_one (hf : f ≫ q = p) [IsDominant f] (W : X.Opens) [Etale (W.ι ≫ f)]
    (x : closedPoints X) (hx : x.val ∈ W) :
    f.ramificationLength x.val = 1 := by
  let := locallyOfFiniteType_of_isCurve_comp k p q f hf
  have hW : Nonempty W := ⟨⟨_, hx⟩⟩
  have he : EtaleAt f x.val :=
    Stacks.FundamentalGroup.ExtendedEtaleFold.etaleAt_of_etaleAt_isOpenImmersion_comp W.ι f
      ⟨_, hx⟩ ((etale_iff_forall_etaleAt _).mp inferInstance _)
  have hu := ((etaleAt_iff_smoothAt_and_unramifiedAt f x.val).mp he).2
  have hd := (unramifiedAt_iff_notMem_supp_relativeDifferentials f x.val).mp hu
  rw [mem_supp_relativeDifferentials_iff] at hd
  have hzero : weight p f x = 0 := by
    have hlen : Module.length (X.presheaf.stalk x.val)
        (X.presheaf.stalk x.val ⧸ IdealSheafData.stalk (kaehlerDifferent f) x.val) = 0 := by
      rw [(Stacks.Divisors.stalk_eq_top_iff_notMem_support _ _).mpr hd]
      exact Module.length_eq_zero_iff.mpr (Ideal.Quotient.subsingleton_iff.mpr rfl)
    unfold weight
    rw [hlen, ENat.toNat_zero, zero_mul]
  apply Nat.le_antisymm
  · simpa only [hzero, zero_add] using length_le_weight p q f hf ⟨W, hW, inferInstance⟩ x
  · let := (f.stalkMap x.val).hom.toAlgebra
    have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x.val).hom)
    obtain ⟨_, _, _, _⟩ := localRings_of_isClosed p q f hf x.property
    rw [length_eq_index p q f hf x]
    exact Stacks.DiscreteValuationRing.Ramification.one_le_ramificationIdx _ _

/-- A closed fibre contained in the étale locus has as many points as the degree. -/
theorem regular (hf : f ≫ q = p) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y)
    (W : X.Opens) [Etale (W.ι ≫ f)] (y : closedPoints Y)
    (hy : f ⁻¹' {y.val} ⊆ W) :
    letI := locallyOfFiniteType_of_isCurve_comp k p q f hf
    letI : IsDominant f := isDominant_of_not_constant k p q f hnc
    Nat.card ↥(f ⁻¹' {y.val}) = degreeOver f := by
  let := locallyOfFiniteType_of_isCurve_comp k p q f hf
  let : IsDominant f := isDominant_of_not_constant k p q f hnc
  rw [← count_closed p q f hf hnc, ← fibre_degree p q f hf hnc, Nat.card_eq_fintype_card]
  have he (x : ↥(curveClosedPointFibre p q f hf hnc y)) : f.ramificationLength x.val.val = 1 :=
    length_one p q f hf W x.val (hy ((mem_curveClosedPointFibre p q f hf hnc y _).mp x.property))
  refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ => (he x).symm)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end Masullo.BranchCount
