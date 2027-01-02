module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Natural

/-!
# Detection over a string projection

All base simplices have lifts. Precomposition by the nerve projection is therefore cancellable. Evaluation of a precomposition follows DerivedCAlgCategoricalFibration.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

theorem pre_eval {A : SSet.{u}} (i : A ⟶ K) (x : A _⦋0⦌) :
    (MonoidalClosed.pre i).app X ≫ evalAt x X = evalAt (i.app _ x) X := by
  rw [evalAt_eq, evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp ((MonoidalClosed.pre i).app X), ← lift_whiskerLeft_assoc,
    id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc, const_comp]

theorem epi_projection (h : ∀ k : ℕ, Nonempty (Strings.Contraction P k)) :
    Epi (nerveMap P) := by
  have h' (m : SimplexCategoryᵒᵖ) : Epi ((nerveMap P).app m) := by
    apply (epi_iff_surjective _).mpr
    intro x
    exact ⟨((h m.unop.len).some.lift x).seq,(h m.unop.len).some.section_eq x⟩
  exact NatTrans.epi_of_epi_app _

/-- A section on vertices from a length zero contraction. -/
@[expose] def sectionVertex (a : Strings.Contraction P 0) (y : (nerve D) _⦋0⦌) :
    (nerve C) _⦋0⦌ := nerveEquiv.symm (rep P a (nerveEquiv y))

theorem project_sectionVertex (a : Strings.Contraction P 0) (y : (nerve D) _⦋0⦌) :
    (nerveMap P).app (op ⦋0⦌) (sectionVertex P a y) = y := by
  rw [sectionVertex,nerveMap_app_nerveEquiv_symm,rep_obj]
  exact nerveEquiv.symm_apply_apply y

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
