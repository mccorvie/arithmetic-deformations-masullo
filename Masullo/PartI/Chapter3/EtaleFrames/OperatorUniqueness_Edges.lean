module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Restriction

/-!
# Invertible edges on a product

Paper: Complete I.3.5.3.1, pp. 102–103. The triangle cutting a square along its diagonal shows that pointwise equivalences in both directions suffice for a map of simplicial sets to land in the core.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

variable {K T Q : SSet.{u}}

/-- The ordered pair of two simplicial edges. -/
@[expose] def paired {x y : K _⦋0⦌} {a b : T _⦋0⦌} (e : Edge x y) (d : Edge a b) :
    Edge (X := K ⊗ T) (x,a) (y,b) :=
  Edge.mk (e.edge, d.edge) (Prod.ext e.src_eq d.src_eq) (Prod.ext e.tgt_eq d.tgt_eq)

theorem core_pair [Quasicategory Q] (v : K ⊗ T ⟶ Q)
    (h : ∀ a : T _⦋0⦌, Subcomplex.range (lift (𝟙 K) (SSet.const a) ≫ v) ≤ Q.core)
    (k : ∀ x : K _⦋0⦌, Subcomplex.range (lift (SSet.const x) (𝟙 T) ≫ v) ≤ Q.core) :
    Subcomplex.range v ≤ Q.core := by
  refine (range_le_core_iff v).mpr ?_
  rintro ⟨s,t⟩
  let e := Edge.mk' s
  let d := Edge.mk' t
  let a := T.δ 1 t
  let y := K.δ 0 s
  let l := Edge.CompStruct.compId e
  let r := Edge.CompStruct.idComp d
  let c : Edge.CompStruct (paired e (Edge.id a)) (paired (Edge.id y) d) (paired e d) :=
    Edge.CompStruct.mk (l.simplex, r.simplex) (Prod.ext l.d₂ r.d₂)
      (Prod.ext l.d₀ r.d₀) (Prod.ext l.d₁ r.d₁)
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := (paired e d).map v) ?_).mpr ?_
  · rfl
  apply (c.map v).isEquivalence₀₂
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr ((range_le_core_iff _).mp (h a) s)
    erw [NatTrans.comp_app_apply, lift_id_const_app_one]
    rfl
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr ((range_le_core_iff _).mp (k y) t)
    rw [Edge.mk'_edge, NatTrans.comp_app_apply]
    exact congrArg (fun b => v.app (op ⦋1⦌) b) (Prod.ext (const_app_one y t).symm rfl)

end Masullo.Complete.EInfinity.OperatorDescent
