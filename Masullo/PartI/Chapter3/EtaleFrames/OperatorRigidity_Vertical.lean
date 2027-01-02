module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Cancellation

/-!
# Composition with inverse over a strict base

Lift cancellation to a vertical edge using strict Segal uniqueness in the base, as in DerivedCAlgCategoricalFibration.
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

variable {K X : SSet.{u}}

theorem vertical_between {A B : SSet.{u}} [Quasicategory A] [B.IsStrictSegal]
    (p : A ⟶ B) {x y z : A _⦋0⦌} (e : Edge x y) (d : Edge x z)
    (he : e.IsEquivalence) (hd : d.IsEquivalence) (h : p.app _ e.edge = p.app _ d.edge) :
    ∃ c : Edge y z, c.IsEquivalence ∧ p.app _ c.edge = (Edge.id (p.app _ z)).edge := by
  have := he.isIso_homotopyCategoryHomMk
  have := hd.isIso_homotopyCategoryHomMk
  obtain ⟨c, hc⟩ := homMk_surjective (inv (homMk e) ≫ homMk d)
  refine ⟨c, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    (by rw [hc]; infer_instance), ?_⟩
  change (c.map p).edge = _
  apply arrowMk_homMk_eq_arrowMk_homMk_iff.mp
  rw [← mapHomotopyCategory_map_homMk, hc, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_inv]
  have := (he.map p).isIso_homotopyCategoryHomMk
  exact inv_cancel (e.map p) (d.map p) h

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
