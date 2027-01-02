module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsReduction

/-!
# Cochains reduced to vertices

Paper: Complete I.2.1.2.1, pp. 55–56. In a bounded below complex of Roos-acyclic
diagrams, any total cochain whose differential is supported on vertices can
be made vertex-supported by subtracting a coboundary.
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

variable {m b : ℤ}

theorem lower (c : (P).total m) {d q : ℤ} (h : d ≤ q) (hc : Above F q c) :
    Above F d c := fun _ ha => hc _ (lt_of_lt_of_le ha h)

theorem staircase (ha : ∀ d, RoAcyclic (G d)) (c : (P).total (m+1))
    (hd : Above F (m+1+1) ((P).diffHom (m+1) c))
    (r : ℕ) (hr : m+1 ≤ b+r) (hc : Above F b c) :
    ∃ x : (P).total m, Above F (m+1) (c - (P).diffHom m x) := by
  induction r generalizing b c with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact lower F c (by omega) hc
  | succ r ih =>
    by_cases e : m+1 ≤ b
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact lower F c e hc
    obtain ⟨x, hx⟩ := raise F (m-b).toNat (q := b) (m := m) (by omega)
      (ha b) c hc (lower F _ (by omega) hd)
    have h' : Above F (m+1+1) ((P).diffHom (m+1) (c - (P).diffHom m x)) := by
      rw [map_sub, System.diffHom_diffHom, sub_zero]
      exact hd
    obtain ⟨z, hz⟩ := ih _ h' (b := b+1) (by omega) hx
    exact ⟨x+z, by rw [map_add, ← sub_sub]; exact hz⟩

theorem reduce_to_vertices (ha : ∀ d, RoAcyclic (G d))
    (hb : ∀ d < b, ∀ i, Limits.IsZero ((F.obj i).X d))
    (c : (P).total m) (hd : Above F (m+1) ((P).diffHom m c)) :
    ∃ x : (P).total (m-1),
      Above F m (c - (show (P).total m from ((P).lim.d (m-1) m).hom x)) := by
  obtain ⟨t, rfl⟩ : ∃ t, t + 1 = m := ⟨m-1, by omega⟩
  have hc : Above F b c := fun d h _ _ _ _ =>
    (ModuleCat.subsingleton_of_isZero (hb d h _)).elim _ _
  rw [add_sub_cancel_right, System.lim_d]
  exact staircase F ha c hd (t+1-b).toNat (by omega) hc

end Masullo.Complete.EInfinity.Holim.RowLimit
