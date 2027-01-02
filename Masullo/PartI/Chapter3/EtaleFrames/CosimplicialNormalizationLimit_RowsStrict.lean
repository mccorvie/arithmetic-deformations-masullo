module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsCompare
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice

/-!
# The cone under a strict diagram

Paper: Complete I.2.1.2.1, pp. 55–56. A cone on the ordinary diagram gives a simplicial
cone with the prescribed legs, including higher simplices.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


open TauCeti TauCeti.DGNerve Opposite SSet Simplicial Splice
open CochainComplex CochainComplex.HomComplex
open Limits SectionLimit
attribute [local instance] CategoryTheory.uliftCategory

local notation "Y" => dgNerve R (KInj R)

variable {A : Type 1} [Category.{0} A] (U : J ⥤ A) (B : Cone U)

/-- All the maps from the vertex as a diagram in the under category. -/
@[expose] def under : ULift.{1} J ⥤ Under B.pt where
  obj i := Under.mk (B.π.app i.down)
  map f := Under.homMk (U.map (ULift.downFunctor.map f)) (B.w _)
  map_id _ := by ext; exact U.map_id _
  map_comp _ _ := by ext; exact U.map_comp _ _

/-- Nerve of an ordinary cone. -/
@[expose] def strict : join Δ[0] (nerve (ULift.{1} J)) ⟶ nerve A :=
  (coslice.homEquiv (nerveMap (under U B) ≫ (nerve.cosliceIso B.pt).hom)).val

theorem strict_left :
    join.inl _ _ ≫ strict U B = SSet.const (nerveEquiv.symm B.pt) :=
  (coslice.homEquiv _).property

theorem strict_right :
    join.inr _ _ ≫ strict U B = nerveMap ((ULift.downFunctor : ULift.{1} J ⥤ J) ⋙ U) := by
  rw [strict, ← coslice.comp_π, Category.assoc, nerve.cosliceIso_hom_comp_π]
  rfl

variable {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌)

/-- The simplex of arrows preceded by an extra vertex, indexed as the join. -/
@[expose] def arrows : ComposableArrows A (0+k+1) :=
  SSet.yonedaEquiv ((join.stdSimplexIso 0 k).inv ≫
    join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm κ) ≫ strict U B)

theorem arrows_eq :
    arrows U B κ = SSet.yonedaEquiv (X := nerve A) (eqToHom (show (Δ[0+k+1] : SSet.{1}) = Δ[k+1] by simp) ≫
      SSet.yonedaEquiv.symm (((ComposableArrows.underEquiv B.pt k).symm
        ((show ComposableArrows (ULift.{1} J) k from κ) ⋙ under U B)).val :
          (nerve A) _⦋k+1⦌)) := by
  unfold arrows strict
  rw [← coslice.objEquiv_app_coe, NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [nerve.objEquiv_cosliceIso_hom_app_coe, join.coneIso_hom_eq,
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem transport_arrow {l n : ℕ} (e : l = n) (α : ComposableArrows A n)
    (i j : Fin (l+1)) (hij : i ≤ j) (i' j' : Fin (n+1)) (h : i' ≤ j')
    (hi : i.val = i'.val) (hj : j.val = j'.val) :
    (show ComposableArrows A l from SSet.yonedaEquiv
      (eqToHom (show (Δ[l] : SSet.{1}) = Δ[n] by rw [e]) ≫
        SSet.yonedaEquiv.symm (show (nerve A) _⦋n⦌ from α))).totalArrow i j hij =
      α.totalArrow i' j' h := by
  subst l
  obtain rfl := Fin.ext hi
  obtain rfl := Fin.ext hj
  rw [eqToHom_refl, Category.id_comp, Equiv.apply_symm_apply]

theorem arrows_map (j : Fin (k+1)) :
    (arrows U B κ).totalArrow (lv 0) (rv j) (lv_lt_rv _ _).le =
      ⟨B.pt, U.obj ((Diagram.down κ).obj j), B.π.app ((Diagram.down κ).obj j)⟩ := by
  rw [arrows_eq]
  refine (transport_arrow (show 0+k+1 = k+1 by omega) _ _ _ _ 0 j.succ (Fin.zero_le _) rfl
    (show 0 + 1 + j.val = j.val + 1 by omega)).trans ?_
  exact ComposableArrows.totalArrow_underEquiv_symm_apply_coe_zero_succ B.pt
    ((show ComposableArrows (ULift.{1} J) k from κ) ⋙ under U B) j

end Masullo.Complete.EInfinity.Holim.RowLimit
