module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Arrows

/-!
# Determination by the components

An equivalence fixes the target map to an ordinary nerve once its source and its components are specified. The argument follows DerivedCAlgCategoricalFibration.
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

theorem eval_ext {x y z : ((ihom K).obj (nerve B)) _⦋0⦌} (e : Edge x y) (d : Edge x z)
    (he : e.IsEquivalence)
    (h : ∀ v, (e.map (evalAt v (nerve B))).edge = (d.map (evalAt v (nerve B))).edge) :
    e.edge = d.edge := by
  have hh (v) := (components e v).trans
    ((arrowMk_homMk_eq_arrowMk_homMk_iff.mpr (h v)).trans (components d v).symm)
  have := he.isIso_homotopyCategoryHomMk
  have ht : y = z := by
    have ht := target_eq ((ihomHoFunctor K (nerve B)).map (homMk e))
      ((ihomHoFunctor K (nerve B)).map (homMk d)) (by intro w; exact hh (objEquiv w))
    obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective y
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective z
    rw [ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm, ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm] at ht
    rw [ho_injective ht]
  subst z
  apply congrArg Edge.edge
  apply homMk_injective
  apply (ihomHoFunctor K (nerve B)).map_injective
  refine NatTrans.ext (funext ?_)
  intro w
  obtain ⟨v, rfl⟩ := (objEquiv (X := K)).symm.surjective w
  obtain ⟨_, _, hv⟩ := (Arrow.mk_eq_mk_iff _ _).mp (hh (v))
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using! hv

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
