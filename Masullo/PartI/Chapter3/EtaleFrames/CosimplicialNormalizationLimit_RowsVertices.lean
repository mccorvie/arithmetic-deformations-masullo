module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsStaircase

/-!
# Recovering a cochain from the vertex column

Paper: Complete I.2.1.2.1, pp. 55–56. Only the vertex column survives after
reduction. In it, compatibility is exactly the kernel of the first Roos
differential.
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

open Limits

variable {m : ℤ}

theorem eval_ext (a b : (P).total m) (ha : Above F m a) (hb : Above F m b)
    (h : ∀ i, (P).evalHom i m a = (P).evalHom i m b) : a = b := by
  apply (P).total_ext_last
  intro k κ
  cases k with
  | succ k =>
    have e : m - (↑(k+1 : ℕ) : ℤ) < m := by omega
    exact (ha _ e _ _ _ _).trans (hb _ e _ _ _ _).symm
  | zero =>
    have e : κ = ComposableArrows.mk₀ (κ.obj 0) := ComposableArrows.ext₀ rfl
    rw [Nat.cast_zero, sub_zero, show Iio (Fin.last 0) = ∅ by decide]
    exact (eq_of_heq ((P).heq_str a.val e 0 ∅ m)).trans
      ((h (κ.obj 0)).trans (eq_of_heq ((P).heq_str b.val e 0 ∅ m)).symm)

theorem vertex_row (c : (P).total m) (x : cosimplicialNormSubmodule (strings (G m)) 0)
    (hx : extract F m (show m + (0:ℕ) = m by simp) c = stringsTotal (G m) 0 x)
    (i : J) : (P).evalHom i m c = x.val (ComposableArrows.mk₀ i) := by
  let κ := ComposableArrows.mk₀ i
  have h := stringsTotal_apply (G m) 0 x κ
  rw [← hx, extract_val, Nat.cast_zero, Int.negOnePow_zero, one_smul,
    show Iio (Fin.last 0) = ∅ by decide] at h
  have he := congrArg (back F m i m) h
  erw [back_zeroAt, back_zeroAt] at he
  exact he

/-- The cochain supported on vertices given by an element of the strict limit. -/
def vertices (m : ℤ) (a : (limit (G m) : ModuleCat.{0} R)) : (P).total m :=
  insertRow F m (show m + (0:ℕ) = m by simp)
    (stringsTotal (G m) 0 ⟨εₗ (G m) a, Submodule.mem_top⟩)

theorem vertices_above (a : (limit (G m) : ModuleCat.{0} R)) :
    Above F m (vertices F m a) := insert_above F _ _

theorem vertices_eval (a : (limit (G m) : ModuleCat.{0} R)) (i : J) :
    (P).evalHom i m (vertices F m a) = (limit.π (G m) i).hom a :=
  vertex_row F _ ⟨εₗ (G m) a, Submodule.mem_top⟩ (extract_insert F m _ _) i

theorem vertices_diff_above (a : (limit (G m) : ModuleCat.{0} R)) :
    Above F (m+1) ((P).diffHom m (vertices F m a)) := by
  let x : cosimplicialNormSubmodule (strings (G m)) 0 := ⟨εₗ (G m) a, Submodule.mem_top⟩
  have hx := extract_diff F (show m + (0:ℕ) = m by simp) _ (vertices_above F a)
  have he : extract F m (show m + (0:ℕ) = m by simp) (vertices F m a) =
      stringsTotal (G m) 0 x := extract_insert F m _ _
  have hz : cosimplicialCofaceSum (strings (G m)) 0 x.val = 0 :=
    (roos_d (G m) 0 x.val).symm.trans (d_εₗ (G m) a)
  have hh : (P₀ m).diffHom 0 (stringsTotal (G m) 0 x) = 0 :=
    (diffHom_stringsTotal (G m) 0 x).trans ((stringsTotal (G m) 1).map_eq_zero_iff.mpr (Subtype.ext hz))
  intro d hd
  rcases lt_or_eq_of_le (show d ≤ m by omega) with l|rfl
  · exact above_diff F _ (vertices_above F a) d l
  · apply eq_at_of_extract F (show d + ((0:ℕ)+1 : ℤ) = d+1 by simp) _ 0
    rw [← hx, he]
    exact hh.trans (extract_zero F _ 0 (fun _ _ _ _ => rfl)).symm

end Masullo.Complete.EInfinity.Holim.RowLimit
