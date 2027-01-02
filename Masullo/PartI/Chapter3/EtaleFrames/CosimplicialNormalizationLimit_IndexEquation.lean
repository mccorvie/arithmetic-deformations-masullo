module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Index

/-!
# Differential of a simplex over a parameter string

Paper: Complete I.1.6.4.3, p. 46. Strict naturality allows the two
parameter maps at every cut to combine into the single endpoint map.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}


namespace Indexed

variable (D : Indexed R C n) (σ : ComposableArrows C n)

private theorem pieces {i t j : Fin (n + 1)} (hit : i ≤ t) (htj : t ≤ j)
    (S T : Finset (Fin (n + 1))) (hT : T ⊆ Ioo t j) {d e r : ℤ} (he : e + #T = 0)
    (hr : d + e = r) :
    mul (D.component σ i t S d) (D.component σ t j T e) r =
      mul (mul (tot (D.value (σ.obj i)) i t S d) (tot (D.value (σ.obj i)) t j T e) r)
        (D.edge j (σ.map (homOfLE (hit.trans htj)))) r := by
  rw [component_eq D σ hit, component_eq D σ htj,
    mul_mul _ _ _ (add_zero d) (zero_add e),
    ← mul_mul _ _ _ (zero_add e) (add_zero e),
    D.natural _ htj hT he, mul_mul _ _ _ (add_zero e) (zero_add 0),
    ← D.comp, ← σ.map_comp, ← mul_mul _ _ _ hr (add_zero e)]
  rfl

theorem equation {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    TotalAt (D.component σ) i j S d := by
  have hx := d_tot (D.value (σ.obj i)) hij hS hd
  unfold TotalAt at hx ⊢
  rw [component_eq D σ hij, d_mul _ _ (add_zero _), D.closed, mul_zero_right, zero_add,
    Int.negOnePow_zero, one_smul, hx, mul_sum_left]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_Ioo.mp (hS ht)
  have hc := card_filter_lt_add_card_filter_gt_add_one ht
  have hT : {s ∈ S | t < s} ⊆ Ioo t j := by
    intro s hs
    obtain ⟨hs, hs'⟩ := mem_filter.mp hs
    exact mem_Ioo.mpr ⟨hs', (mem_Ioo.mp (hS hs)).2⟩
  rw [mul_smul_left, mul_sub_left, component_eq D σ hij,
    pieces D σ ht'.1.le ht'.2.le _ _ hT (neg_add_cancel _) (by omega)]

/-- Evaluate the indexed simplex along a simplex of the parameter nerve. -/
@[expose] def diagonal : Simplex R (KInj R) n :=
  ofTotal (D.component σ) (D.component_self σ) (fun _ _ _ _ ↦ D.equation σ)

theorem tot_diagonal {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    tot (D.diagonal σ) i j S d =
      mul (tot (D.value (σ.obj i)) i j S d) (D.edge j (σ.map (homOfLE hij))) d :=
  (tot_eq (D.diagonal σ) hij hS hd).trans (D.component_eq σ hij S d)

end Indexed
end Masullo.Complete.EInfinity.Holim
