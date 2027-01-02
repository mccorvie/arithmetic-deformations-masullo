module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsAction

/-!
# Removing the leading row

Paper: Complete I.2.1.2.1, pp. 55–56. A cycle modulo the vertex column can be moved
one row up whenever the leading row is Roos-acyclic.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "P" => System.ofFunctor F
local notation "G" q:max => F ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q
local notation "P₀" q:max => zeroSystem (G q)

variable {m n q : ℤ}

theorem extract_zero (h : q + n = m) (c : (P).total m)
    (hc : ∀ k κ j S, c.val k κ j S q = 0) : extract F q h c = 0 := by
  refine Subtype.ext (funext fun k => funext fun κ => funext fun j =>
    funext fun S => funext fun d => ?_)
  erw [extract_val, hc]
  exact map_zero (zeroAt ((G q).obj (κ.obj j)) d)

theorem eq_at_of_extract (h : q + n = m) (a b : (P).total m)
    (he : extract F q h a = extract F q h b)
    (k : ℕ) (κ : ComposableArrows J k) (j : Fin (k+1)) (S : Finset (Fin (k+1))) :
    a.val k κ j S q = b.val k κ j S q := by
  have e := congrArg (fun z : (P₀ q).total n => back F q (κ.obj j) q (z.val k κ j S 0)) he
  erw [extract_val, extract_val, back_zeroAt, back_zeroAt] at e
  exact e

theorem above_diff (c : (P).total m) (hc : Above F q c) :
    Above F q ((P).diffHom m c) := by
  intro d hd
  have h : d + (m-d) = m := by omega
  have h' : d + (m-d+1) = m+1 := by omega
  have hx := extract_diff F h c (fun a ha => hc a (ha.trans hd))
  have hy := extract_zero F h c (hc d hd)
  apply eq_at_of_extract F h' _ 0
  rw [← hx, hy, map_zero]
  exact (extract_zero F h' 0 (fun _ _ _ _ => rfl)).symm

theorem raise (n : ℕ) (h : q + (n : ℤ) = m) (ha : RoAcyclic (G q))
    (c : (P).total (m+1)) (hc : Above F q c) (hd : Above F (q+1) ((P).diffHom (m+1) c)) :
    ∃ x : (P).total m, Above F (q+1) (c - (P).diffHom m x) := by
  have hit := h
  have h' : q + ((n : ℤ)+1) = m+1 := by omega
  have he := extract_diff F h' c hc
  obtain ⟨x,hx⟩ := row_exact (G q) ha n (extract F q h' c)
    (he.trans (extract_zero F _ _ (hd q (by omega))))
  let y := insertRow F q hit x
  have hy : Above F q y := insert_above F hit x
  have hu := above_diff F y hy
  have hv := extract_diff F hit y hy
  have hw := extract_insert F q hit x
  have hz : extract F q h' c = extract F q h' ((P).diffHom m y) :=
    hx.symm.trans ((congrArg ((P₀ q).diffHom n) hw.symm).trans hv)
  refine ⟨y, ?_⟩
  intro d hd k κ j S
  change c.val k κ j S d - ((P).diffHom m y).val k κ j S d = 0
  apply sub_eq_zero.mpr
  rcases lt_or_eq_of_le (show d ≤ q by omega) with le|rfl
  · exact (hc d le k κ j S).trans (hu d le k κ j S).symm
  · exact eq_at_of_extract F h' _ _ hz k κ j S

end Masullo.Complete.EInfinity.Holim.RowLimit
