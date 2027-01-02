module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsStrict

/-!
# Realization of strict cones in the differential graded nerve

Paper: Complete I.2.1.2.1, pp. 55–56. The simplices that cross the vertex recover
the strict projection in degree zero and vanish in all higher degrees.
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
  (G : A ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "Rpl" => injectiveReplacement (ModuleCat R : Type 1)
local notation "D" => Diagram.ofFunctor (U ⋙ G)
local notation "Z" => replacement (G.obj B.pt)
local notation "H" => G ⋙ replacementFunctor R

/-- The complex associated to a strict cone in the source category. -/
@[expose] def realized : join Δ[0] (nerve (ULift.{1} J)) ⟶ Y :=
  strict U B ≫ nerveMap G ≫ replaced R

theorem realized_left :
    join.inl _ _ ≫ realized U B G = Splice.cell (Simplex.vertex Z) := by
  rw [realized, ← Category.assoc, strict_left]
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_cell, SSet.yonedaEquiv_comp]
  exact Simplex.ext_zero rfl

theorem realized_right :
    join.inr _ _ ≫ realized U B G = (D).toNerve := by
  rw [realized, ← Category.assoc, strict_right, Diagram.toNerve_ofFunctor]
  rfl

variable {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) (j : Fin (k+1))

theorem realized_part :
    part (realized U B G) κ =
      Simplex.ofComposableArrows (arrows U B κ ⋙ H) := by
  rw [part, ofJoin, realized, ← Category.assoc, ← Category.assoc,
    SSet.yonedaEquiv_comp]
  rfl

theorem closed_map {n : ℕ} (α : ComposableArrows A n)
    (i l : Fin (n+1)) (h : i ≤ l) :
    tot (Simplex.ofComposableArrows (α ⋙ H)) i l ∅ 0 =
      (Cochain.ofHom ((Rpl).map (G.map (α.map (homOfLE h)))) :
        DGHom R 0 (replacement (G.obj (α.obj i))) (replacement (G.obj (α.obj l)))) := by
  rw [tot_eq _ h (empty_subset _) (by simp), Simplex.ofComposableArrows_coh_empty]
  exact dgClosedHom_replacementFunctor_map (G.map (α.map (homOfLE h)))

theorem total_closed (a b : Quiver.Total A) (h : a = b) :
    (Cochain.ofHom ((Rpl).map (G.map a.hom)) :
      DGHom R 0 (replacement (G.obj a.left)) (replacement (G.obj a.right))) ≍
    (Cochain.ofHom ((Rpl).map (G.map b.hom)) :
      DGHom R 0 (replacement (G.obj b.left)) (replacement (G.obj b.right))) := by
  subst a
  rfl

theorem total_zero (a b : Quiver.Total A) (h : a = b) (d : ℤ) :
    (0 : DGHom R d (replacement (G.obj a.left)) (replacement (G.obj a.right))) ≍
    (0 : DGHom R d (replacement (G.obj b.left)) (replacement (G.obj b.right))) := by
  subst a
  rfl

theorem realized_empty :
    tot (part (realized U B G) κ) (lv 0) (rv j) (jn ∅ ∅) 0 ≍
      (Cochain.ofHom ((Rpl).map (G.map (B.π.app ((Diagram.down κ).obj j)))) :
        DGHom R 0 Z ((D).X ((Diagram.down κ).obj j))) := by
  have h : jn (∅ : Finset (Fin 1)) (∅ : Finset (Fin (k+1))) = ∅ := by simp [jn]
  rw [realized_part, h, closed_map G _ _ _ (lv_lt_rv _ _).le]
  have e := arrows_map U B κ j
  rw [ComposableArrows.totalArrow_def] at e
  exact total_closed G _ _ e

theorem realized_pos (S : Finset (Fin (k+1))) (hS : S ⊆ Iio j) (hs : S.Nonempty) :
    tot (part (realized U B G) κ) (lv 0) (rv j) (jn ∅ S) (-#S) ≍
      (0 : DGHom R (-#S) Z ((D).X ((Diagram.down κ).obj j))) := by
  have hc : #(jn (∅ : Finset (Fin 1)) S) = #S := by
    rw [card_cut, lp_jn, rp_jn, card_empty, zero_add]
  have hne : jn (∅ : Finset (Fin 1)) S ≠ ∅ := by
    exact nonempty_iff_ne_empty.mp (card_pos.mp (hc.symm ▸ card_pos.mpr hs))
  have hsub : jn (∅ : Finset (Fin 1)) S ⊆ Ioo (lv 0) (rv j) := by
    rw [subset_Ioo_iff, lp_jn, rp_jn]
    exact ⟨empty_subset _, hS⟩
  rw [realized_part, tot_eq _ (lv_lt_rv _ _).le hsub (by omega),
    Simplex.ofComposableArrows_coh_of_ne_empty _ hne]
  have e := arrows_map U B κ j
  rw [ComposableArrows.totalArrow_def] at e
  exact total_zero G _ _ e (-#S)

end Masullo.Complete.EInfinity.Holim.RowLimit
