module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Double

/-!
# Extending the ends of a homotopy

Paper: Complete I.3.5.3.1, pp. 102–103. A homotopy between the two pullbacks determines a single map from the double cylinder. The fold remains a weak homotopy equivalence in each row.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

variable {X Y Z : SimplicialObject SSet.{u}} (p : X ⟶ Y)

theorem fold_weak (hw : ∀ n : ℕ, IsWeakHomotopyEquivalence (p.app (op ⦋n⦌))) (n : ℕ) :
    IsWeakHomotopyEquivalence ((foldCyl p).app (op ⦋n⦌)) := by
  let m := op ⦋n⦌
  let ev := (CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj m
  have : Mono (ev.map (front p)) := cylinder_mono (p.app m)
  have : IsWeakHomotopyEquivalence (ev.map (front p)) := (front_rowwise p hw).weak n
  have : IsWeakHomotopyEquivalence (ev.map (pushout.inr (front p) p)) :=
    weak_push ((IsPushout.of_hasPushout (front p) p).flip.map ev)
  have : IsWeakHomotopyEquivalence (ev.map (pushout.inr (front p) p) ≫ ev.map (foldCyl p)) := by
    rw [← ev.map_comp, left_foldCyl, ev.map_id]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_precomp (ev.map (pushout.inr (front p) p)) (ev.map (foldCyl p))

variable {a b : Y ⟶ Z}

/-- The given homotopy with its second end identified with the second target map. -/
@[expose] def secondEnd (h : Vertical (p ≫ a) (p ≫ b)) : cylinder p ⟶ Z where
  app m := pushout.desc (h.app m) (b.app m) (h.atOne m)
  naturality m n f := by
    change cylinderMap p f ≫ pushout.desc (h.app n) (b.app n) (h.atOne n) =
      pushout.desc (h.app m) (b.app m) (h.atOne m) ≫ Z.map f
    apply pushout.hom_ext
    · rw [← Category.assoc, cylinderMap_inl, Category.assoc, pushout.inl_desc,
        pushout.inl_desc_assoc]
      exact h.natural f
    · rw [← Category.assoc, cylinderMap_inr, Category.assoc, pushout.inr_desc,
        pushout.inr_desc_assoc]
      exact b.naturality f

theorem first_end (h : Vertical (p ≫ a) (p ≫ b)) : front p ≫ secondEnd p h = p ≫ a := by
  refine NatTrans.ext (funext fun m => ?_)
  change (ι₀ ≫ pushout.inl ι₁ (p.app m)) ≫
    pushout.desc (h.app m) (b.app m) (h.atOne m) = _
  rw [Category.assoc, pushout.inl_desc]
  exact h.atZero m

/-- Attach the first copy of the target as well. -/
@[expose] def joinEnds (h : Vertical (p ≫ a) (p ≫ b)) : pushout (front p) p ⟶ Z :=
  pushout.desc (secondEnd p h) a (first_end p h)

theorem join_left (h : Vertical (p ≫ a) (p ≫ b)) : pushout.inr (front p) p ≫ joinEnds p h = a := by
  rw [joinEnds, pushout.inr_desc]

theorem join_right (h : Vertical (p ≫ a) (p ≫ b)) : (back p ≫ pushout.inl (front p) p) ≫ joinEnds p h = b := by
  rw [Category.assoc, joinEnds, pushout.inl_desc]
  refine NatTrans.ext (funext fun m => ?_)
  exact pushout.inr_desc (h.app m) (b.app m) (h.atOne m)

end Masullo.Complete.EInfinity.OperatorDescent
