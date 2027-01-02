module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Diagram
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Exact
import TauCeti.Data.Finset.Basic

/-!
# The total complex over a category with an initial object

If the index category has an initial object, the projection of the total complex of a coherent
system to the complex at this object is a quasi-isomorphism. The contraction puts the initial
object in front of a string. In particular the total complex of a simplex of the differential
graded nerve is quasi-isomorphic to the complex at the first vertex.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]

section Cones

variable {j₀ : J} (hj : Limits.IsInitial j₀)

/-- A string with the initial object put in front. -/
private def con {k : ℕ} (κ : ComposableArrows J k) : ComposableArrows J (k + 1) :=
  κ.precomp (hj.to _)

/-- A monotone map with a first vertex put in front. -/
private def conMap {l k : ℕ} (α : Fin (l + 1) →o Fin (k + 1)) : Fin (l + 2) →o Fin (k + 2) where
  toFun := Fin.cases 0 fun i ↦ (α i).succ
  monotone' i j h := by
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i => cases j using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
      | succ j => exact Fin.succ_le_succ_iff.2 (α.monotone (Fin.succ_le_succ_iff.1 h))

private theorem pull_con_conMap {l k : ℕ} (κ : ComposableArrows J k)
    (α : Fin (l + 1) →o Fin (k + 1)) :
    pull (con hj κ) (conMap α) = con hj (pull κ α) := by
  refine ComposableArrows.ext (fun i ↦ ?_) fun i hi ↦ ?_
  · cases i using Fin.cases <;> rfl
  · cases i with
    | zero => exact hj.hom_ext _ _
    | succ i =>
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Cones

section Vertices

variable {k : ℕ} (S : Finset (Fin (k + 1)))

/-- The vertices of a string in the string with a new first vertex. -/
private abbrev up (S : Finset (Fin (k + 1))) : Finset (Fin (k + 2)) := S.map (Fin.succEmb (k + 1))

private theorem mem_up {S : Finset (Fin (k + 1))} {i : Fin (k + 1)} : i.succ ∈ up S ↔ i ∈ S :=
  mem_map' (Fin.succEmb (k + 1))

private theorem zero_notMem : 0 ∉ up S := by
  simp [up]

private theorem up_lt (t : Fin (k + 1)) : {s ∈ up S | s < t.succ} = up {s ∈ S | s < t} := by
  rw [filter_map]
  exact congrArg _ (filter_congr fun s _ ↦ Fin.succ_lt_succ_iff)

private theorem up_gt (t : Fin (k + 1)) : {s ∈ up S | t.succ < s} = up {s ∈ S | t < s} := by
  rw [filter_map]
  exact congrArg _ (filter_congr fun s _ ↦ Fin.succ_lt_succ_iff)

private theorem sg_up (t : Fin (k + 1)) : sg (up S) t.succ = sg S t := by
  rw [sg, sg, filter_map, card_map]
  exact congrArg (fun T : Finset (Fin (k + 1)) ↦ (#T : ℤ).negOnePow)
    (filter_congr fun s _ ↦ Fin.succ_le_succ_iff)

private theorem up_subset {S : Finset (Fin (k + 1))} {j : Fin (k + 1)} (hS : S ⊆ Iio j) :
    up S ⊆ Ioo 0 j.succ := fun s hs ↦ by
  obtain ⟨i, hi, rfl⟩ := mem_map.1 hs
  exact mem_Ioo.2 ⟨Fin.succ_pos i, Fin.succ_lt_succ_iff.2 (mem_Iio.1 (hS hi))⟩

private theorem image_conMap {l : ℕ} (α : Fin (k + 1) →o Fin (l + 1)) :
    (up S).image (conMap α) = up (S.image α) := by
  rw [up, up, map_eq_image, map_eq_image, image_image, image_image]
  rfl

private theorem conMap_succ {l : ℕ} (α : Fin (k + 1) →o Fin (l + 1)) (i : Fin (k + 1)) :
    conMap α i.succ = (α i).succ := rfl

private theorem keeps_conMap {l : ℕ} (α : Fin (k + 1) →o Fin (l + 1)) (j : Fin (k + 1)) :
    Keeps (conMap α) 0 j.succ (up S) ↔ KeepsTo α j S := by
  rw [Keeps, KeepsTo, image_conMap, card_map, card_map]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h ↦ up_subset h⟩
  exact mem_Iio.2 (Fin.succ_lt_succ_iff.1 (mem_Ioo.1 (h (mem_up.2 hi))).2)

private theorem keepsTo_conMap {l : ℕ} (α : Fin (k + 1) →o Fin (l + 1)) (j : Fin (k + 1)) :
    KeepsTo (conMap α) j.succ (insert 0 (up S)) ↔ KeepsTo α j S := by
  rw [KeepsTo, KeepsTo, image_insert, image_conMap, show conMap α 0 = 0 from rfl,
    card_insert_of_notMem (zero_notMem _), card_insert_of_notMem (zero_notMem _), card_map,
        card_map]
  refine and_congr Nat.succ_inj ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · exact mem_Iio.2 (Fin.succ_lt_succ_iff.1
      (mem_Iio.1 (h (mem_insert_of_mem (mem_up.2 hi)))))
  · rcases mem_insert.1 hi with rfl | hi
    · exact mem_Iio.2 (Fin.succ_pos _)
    · exact mem_Iio.2 (mem_Ioo.1 (up_subset h hi)).2

private theorem insert_subset_Iio {S : Finset (Fin (k + 1))} {j : Fin (k + 1)} (hS : S ⊆ Iio j) :
    insert 0 (up S) ⊆ Iio j.succ := fun i hi ↦ by
  rcases mem_insert.1 hi with rfl | hi
  · exact mem_Iio.2 (Fin.succ_pos _)
  · exact mem_Iio.2 (mem_Ioo.1 (up_subset hS hi)).2

end Vertices

namespace System

variable (P : System R J)

private theorem heq_act {k : ℕ} {κ κ' : ComposableArrows J k} (h : κ = κ')
    (i j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (p q : ℤ) :
    P.act κ i j S p q ≍ P.act κ' i j S p q := by
  subst h
  rfl

section Contraction

variable {j₀ : J} (hj : Limits.IsInitial j₀)

/-- The contraction of families: put the initial object in front. -/
private def contract (c : P.Family) : P.Family := fun k κ j S d ↦
  c (k + 1) (con hj κ) j.succ (insert 0 (up S)) d

private theorem contract_mem {m : ℤ} {c : P.Family} (hc : c ∈ P.total (m + 1)) :
    P.contract hj c ∈ P.total m := by
  refine ⟨fun κ j S d h ↦ hc.support _ _ _ _ fun h' ↦ h ⟨fun i hi ↦ ?_, ?_⟩,
    fun κ α j S d hS ↦ ?_⟩
  · exact mem_Iio.2 (Fin.succ_lt_succ_iff.1
      (mem_Iio.1 (h'.1 (mem_insert_of_mem (mem_up.2 hi)))))
  · have := h'.2
    rw [card_insert_of_notMem (zero_notMem _), card_map] at this
    push_cast at this
    omega
  · have h := hc.natural (con hj κ) (conMap α) j.succ (insert 0 (up S)) d (insert_subset_Iio hS)
    refine (eq_of_heq (P.heq_str c (pull_con_conMap hj κ α) _ _ d)).symm.trans (h.trans ?_)
    by_cases hk : KeepsTo α j S
    · rw [ite_eq_left ((keepsTo_conMap S α j).2 hk), ite_eq_left hk, image_insert, image_conMap]
      rfl
    · rw [ite_eq_right (mt (keepsTo_conMap S α j).1 hk), ite_eq_right hk]
      rfl

/-- The family generated by an element at the initial object. -/
private def spread (m : ℤ) (y : (P.A j₀).X m) : P.Family := fun _ κ j S d ↦
  if S ⊆ Iio j ∧ d + #S = m then P.act (con hj κ) 0 j.succ (up S) m d y else 0

private theorem spread_mem (m : ℤ) (y : (P.A j₀).X m) : P.spread hj m y ∈ P.total m := by
  refine ⟨fun κ j S d h ↦ ite_eq_right h, fun κ α j S d hS ↦ ?_⟩
  by_cases hd : d + #S = m
  · refine (ite_eq_left ⟨hS, hd⟩).trans ?_
    have h := P.act_pull (con hj κ) (conMap α) 0 j.succ (up S) (Fin.zero_le _) (up_subset hS) m d
      (by rw [card_map, hd])
    refine (eq_of_heq (?_ : _ ≍ P.act (pull (con hj κ) (conMap α)) 0 j.succ (up S) m d y)).trans ?_
    · exact congr_arg_heq (fun f ↦ f y) (eq_of_heq (P.heq_act (pull_con_conMap hj κ α) 0 j.succ
          (up S) m d).symm)
    refine (LinearMap.congr_fun h y).trans ?_
    by_cases hk : KeepsTo α j S
    · rw [ite_eq_left ((keeps_conMap S α j).2 hk), ite_eq_left hk, image_conMap]
      exact (ite_eq_left ⟨hk.2, by rw [hk.1, hd]⟩).symm
    · rw [ite_eq_right (mt (keeps_conMap S α j).1 hk), ite_eq_right hk]
      rfl
  · refine (ite_eq_right fun h ↦ hd h.2).trans ?_
    split_ifs with h
    · exact (ite_eq_right fun h' : _ ∧ _ ↦ hd (by rw [← h.1]; exact h'.2)).symm
    · rfl

private theorem halves' {k : ℕ} {S : Finset (Fin (k + 1))} {t : Fin (k + 1)} (ht : t ∈ S) :
    #S = #{s ∈ S | s < t} + #{s ∈ S | t < s} + 1 :=
  (Finset.card_filter_lt_add_card_filter_gt_add_one ht).symm

private theorem spread_apply (m : ℤ) (y : (P.A j₀).X m) {k : ℕ} (κ : ComposableArrows J k)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) (hS : S ⊆ Iio j) (hd : d + #S = m) :
    P.spread hj m y k κ j S d = P.act (con hj κ) 0 j.succ (up S) m d y := ite_eq_left ⟨hS, hd⟩

private theorem act_con {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (p q : ℤ) (h : q + #S = p) :
    P.act κ i j S p q = P.act (con hj κ) i.succ j.succ (up S) p q := by
  have h₁ := P.act_pull (con hj κ) (Fin.succOrderEmb (k + 1)).toOrderHom i j S hij hS p q h
  have hi : S.image (Fin.succOrderEmb (k + 1)).toOrderHom = up S := (map_eq_image _ _).symm
  rw [ite_eq_left ⟨by rw [hi, card_map], by
    rw [hi]
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hs
    exact mem_Ioo.2 ⟨Fin.succ_lt_succ_iff.2 (mem_Ioo.1 (hS ha)).1,
      Fin.succ_lt_succ_iff.2 (mem_Ioo.1 (hS ha)).2⟩⟩, hi] at h₁
  exact h₁

private theorem val_con {m : ℤ} {c : P.Family} (hc : c ∈ P.total m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (hS : S ⊆ Iio j)
    (d : ℤ) : c k κ j S d = c (k + 1) (con hj κ) j.succ (up S) d := by
  have h₁ := hc.natural (con hj κ) (Fin.succOrderEmb (k + 1)).toOrderHom j S d hS
  have hi : S.image (Fin.succOrderEmb (k + 1)).toOrderHom = up S := (map_eq_image _ _).symm
  rw [ite_eq_left ⟨by rw [hi, card_map], by
    rw [hi]
    exact fun s hs ↦ mem_Iio.2 (mem_Ioo.1 (up_subset hS hs)).2⟩, hi] at h₁
  exact h₁

private theorem comb₁ {M : Type} [AddCommGroup M] (ε : ℤˣ) (a b c : M) (h : a + -ε • b = c) :
    ε • (a - c) = b := by
  rw [← h, sub_add_cancel_left, Units.neg_smul, neg_neg, smul_smul, Int.units_mul_self, one_smul]

private theorem comb₂ {M : Type} [AddCommGroup M] (ε : ℤˣ) (a t z b z' : M) (ht : t = -ε • b)
    (hz : z = z') : -ε • (a - (t + z)) = -(ε • (a - z')) - b := by
  subst ht hz
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> abel

private theorem diffAt_spread (m : ℤ) (y : (P.A j₀).X m) {k : ℕ} (κ : ComposableArrows J k)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (q : ℤ) (hS : S ⊆ Iio j) (hq : q + #S = m + 1) :
    P.diffAt m (P.spread hj m y) κ j S q =
      P.spread hj (m + 1) (((P.A j₀).d m (m + 1)).hom y) k κ j S q := by
  have h := P.act_d (con hj κ) 0 j.succ (up S) (Fin.zero_le _) (up_subset hS) m (m + 1) q (q - 1)
    rfl (by ring) (by rw [card_map]; omega) y
  rw [sum_map, card_map] at h
  have e (t) (ht : t ∈ S) : sg S t • (P.spread hj m y k κ j (S.erase t) q -
      P.act κ t j {s ∈ S | t < s} (m - #{s ∈ S | s < t}) q
        (P.spread hj m y k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t}))) =
      sg (up S) t.succ • (P.act (con hj κ) 0 j.succ ((up S).erase t.succ) m q y -
        P.act (con hj κ) t.succ j.succ {s ∈ up S | t.succ < s}
          (m - #{s ∈ up S | s < t.succ}) q (P.act (con hj κ) 0 t.succ {s ∈ up S | s < t.succ} m
            (m - #{s ∈ up S | s < t.succ}) y)) := by
    have hh := halves' ht
    have he := card_erase_add_one ht
    have hm : (up S).erase t.succ = up (S.erase t) := (map_erase _ _ _).symm
    rw [spread_apply P hj _ _ κ j _ _ ((erase_subset _ _).trans hS) (by omega),
      spread_apply P hj _ _ κ t _ _ (fun s hs ↦ mem_Iio.2 (mem_filter.1 hs).2) (by ring),
      P.act_con hj κ t j {s ∈ S | t < s} (mem_Iio.1 (hS ht)).le (fun s hs ↦ mem_Ioo.2
        ⟨(mem_filter.1 hs).2, mem_Iio.1 (hS (mem_filter.1 hs).1)⟩) _ _ (by omega),
      sg_up, up_lt, up_gt, card_map, hm]
    rfl
  rw [diffAt, spread_apply P hj _ _ κ j S _ hS hq, spread_apply P hj _ _ κ j S _ hS (by omega),
    sum_congr rfl e]
  rw [Int.negOnePow_succ] at h
  exact comb₁ (M := (P.A (κ.obj j)).X q) _ _ _ _ h

private theorem diffAt_contract {m : ℤ} {c : P.Family} (hc : c ∈ P.total (m + 1)) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (q : ℤ)
    (hS : S ⊆ Iio j) (hq : q + #S = m + 1) :
    P.diffAt (m + 1) c (con hj κ) j.succ (insert 0 (up S)) q =
      -P.diffAt m (P.contract hj c) κ j S q - (c k κ j S q -
        P.spread hj (m + 1) (c 0 (ComposableArrows.mk₀ j₀) 0 ∅ (m + 1)) k κ j S q) := by
  have h0 : (0 : Fin (k + 2)) ∉ up S := zero_notMem S
  have hv : c (k + 1) (con hj κ) 0 ∅ (m + 1) = c 0 (ComposableArrows.mk₀ j₀) 0 ∅ (m + 1) := by
    have h := hc.natural (con hj κ) (OrderHom.const (Fin 1) 0) 0 ∅ (m + 1) (empty_subset _)
    rw [ite_eq_left (by simp [KeepsTo])] at h
    refine h.symm.trans (eq_of_heq (P.heq_str c (κ := pull (con hj κ) (OrderHom.const (Fin 1) 0))
      (κ' := ComposableArrows.mk₀ j₀) (ComposableArrows.ext₀ rfl) 0 ∅ (m + 1)))
  have e0 : sg (insert 0 (up S)) 0 • (c (k + 1) (con hj κ) j.succ ((insert 0 (up S)).erase 0) q -
      P.act (con hj κ) 0 j.succ {s ∈ insert 0 (up S) | 0 < s}
        (m + 1 - #{s ∈ insert 0 (up S) | s < 0}) q
        (c (k + 1) (con hj κ) 0 {s ∈ insert 0 (up S) | s < 0}
          (m + 1 - #{s ∈ insert 0 (up S) | s < 0}))) =
      (#S + 1 : ℤ).negOnePow • (c k κ j S q -
        P.spread hj (m + 1) (c 0 (ComposableArrows.mk₀ j₀) 0 ∅ (m + 1)) k κ j S q) := by
    have h₁ : {s ∈ insert 0 (up S) | s < 0} = ∅ :=
      filter_eq_empty_iff.2 fun s _ ↦ Fin.not_lt_zero s
    have h₂ : {s ∈ insert 0 (up S) | 0 < s} = up S := by
      rw [filter_insert, ite_eq_right (lt_irrefl _)]
      exact filter_true_of_mem fun s hs ↦ (mem_Ioo.1 (up_subset hS hs)).1
    have h₃ : sg (insert 0 (up S)) 0 = (#S + 1 : ℤ).negOnePow := by
      rw [sg, filter_true_of_mem fun s _ ↦ Fin.zero_le s, card_insert_of_notMem h0, card_map]
      push_cast
      rfl
    rw [h₁, h₂, h₃, erase_insert h0, card_empty, Nat.cast_zero, sub_zero, hv,
      P.val_con hj hc κ j S hS, spread_apply P hj _ _ κ j S _ hS hq]
    rfl
  have e (t) (ht : t ∈ S) : sg (insert 0 (up S)) t.succ •
      (c (k + 1) (con hj κ) j.succ ((insert 0 (up S)).erase t.succ) q -
        P.act (con hj κ) t.succ j.succ {s ∈ insert 0 (up S) | t.succ < s}
          (m + 1 - #{s ∈ insert 0 (up S) | s < t.succ}) q
          (c (k + 1) (con hj κ) t.succ {s ∈ insert 0 (up S) | s < t.succ}
            (m + 1 - #{s ∈ insert 0 (up S) | s < t.succ}))) =
      sg S t • (P.contract hj c k κ j (S.erase t) q -
        P.act κ t j {s ∈ S | t < s} (m - #{s ∈ S | s < t}) q
          (P.contract hj c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t}))) := by
    have hh := halves' ht
    have h₁ : {s ∈ insert 0 (up S) | s < t.succ} = insert 0 (up {s ∈ S | s < t}) := by
      rw [filter_insert, ite_eq_left (Fin.succ_pos t), up_lt]
    have h₂ : {s ∈ insert 0 (up S) | t.succ < s} = up {s ∈ S | t < s} := by
      rw [filter_insert, ite_eq_right (Fin.not_lt_zero _), up_gt]
    have h₃ : sg (insert 0 (up S)) t.succ = sg S t := by
      rw [← sg_up S t, sg, sg, filter_insert, ite_eq_right (not_le.2 (Fin.succ_pos t))]
    have h₄ : (insert 0 (up S)).erase t.succ = insert 0 (up (S.erase t)) := by
      rw [erase_insert_of_ne (Fin.succ_ne_zero t).symm]
      exact congrArg _ (map_erase _ _ _).symm
    have h₅ : m + 1 - (#(insert 0 (up {s ∈ S | s < t})) : ℤ) = m - #{s ∈ S | s < t} := by
      rw [card_insert_of_notMem (zero_notMem _), card_map]
      push_cast
      ring
    rw [h₁, h₂, h₃, h₄, h₅, P.act_con hj κ t j {s ∈ S | t < s} (mem_Iio.1 (hS ht)).le
      (fun s hs ↦ mem_Ioo.2 ⟨(mem_filter.1 hs).2, mem_Iio.1 (hS (mem_filter.1 hs).1)⟩) _ _
      (by omega)]
    rfl
  rw [diffAt, diffAt, sum_insert h0, sum_map, card_insert_of_notMem h0, card_map]
  rw [Int.negOnePow_succ] at e0
  push_cast
  rw [Int.negOnePow_succ]
  exact comb₂ (M := (P.A (κ.obj j)).X q) _ _ _ _ _ _ e0 (sum_congr rfl e)

/-- For an initial object, the total complex is quasi-isomorphic to the complex at the object. -/
theorem quasiIso_eval_initial {j₀ : J} (hj : Limits.IsInitial j₀) : QuasiIso (P.evalAt j₀) := by
  have hid (α : Fin 2 →o Fin 1) :
      pull (ComposableArrows.mk₀ j₀) α = con hj (ComposableArrows.mk₀ j₀) :=
    ComposableArrows.ext (fun i ↦ by cases i using Fin.cases <;> rfl) fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact hj.hom_ext _ _
  refine (quasiIso_iff_exists _).2 fun m x y hx hy ↦ ?_
  change P.total (m + 1) at x
  rw [lim_d] at hx
  change P.diffHom _ x = 0 at hx
  change x.val 0 (ComposableArrows.mk₀ j₀) 0 ∅ (m + 1) = _ at hy
  let u : P.total m := ⟨P.contract hj x.val, P.contract_mem hj x.property⟩
  let v : P.total m := ⟨P.spread hj m y, P.spread_mem hj m y⟩
  refine ⟨v - u, 0, ?_, ?_⟩
  · rw [lim_d]
    change P.diffHom m (v - u) = x
    rw [map_sub]
    refine P.total_ext fun k κ j S d hS hd ↦ ?_
    have h₁ := P.diffAt_contract hj x.property κ j S d hS hd
    have h₂ := P.diff_apply (m + 1) x.val (con hj κ) j.succ (insert 0 (up S)) d
      (insert_subset_Iio hS) (by
        rw [card_insert_of_notMem (zero_notMem _), card_map]
        push_cast
        omega)
    have h₃ : P.diff (m + 1) x.val (k + 1) (con hj κ) j.succ (insert 0 (up S)) d = 0 :=
      congrArg (fun z : P.total (m + 1 + 1) ↦ z.val _ (con hj κ) j.succ (insert 0 (up S)) d) hx
    rw [← h₂, h₃, hy, ← P.diffAt_spread hj m y κ j S d hS hd] at h₁
    change P.diff m v.val k κ j S d - P.diff m u.val k κ j S d = _
    rw [P.diff_apply _ _ _ _ _ _ hS hd, P.diff_apply _ _ _ _ _ _ hS hd]
    change P.diffAt m (P.spread hj m y) κ j S d - P.diffAt m (P.contract hj x.val) κ j S d = _
    generalize P.diffAt m (P.spread hj m y) κ j S d = a at h₁ ⊢
    generalize P.diffAt m (P.contract hj x.val) κ j S d = b at h₁ ⊢
    have h₄ := sub_eq_zero.1 h₁.symm
    rw [sub_eq_add_neg, h₄, add_sub_cancel]
  · rw [map_zero, add_zero]
    change P.spread hj m y 0 (ComposableArrows.mk₀ j₀) 0 ∅ m -
      P.contract hj x.val 0 (ComposableArrows.mk₀ j₀) 0 ∅ m = y
    have α : Fin 2 →o Fin 1 := OrderHom.const _ 0
    have h₁ : P.contract hj x.val 0 (ComposableArrows.mk₀ j₀) 0 ∅ m = 0 := by
      have h := x.property.natural (ComposableArrows.mk₀ j₀) α 1 {0} m (by simp)
      rw [ite_eq_right (by simp [KeepsTo])] at h
      exact (eq_of_heq (P.heq_str x.val (hid α) 1 {0} m)).symm.trans h
    have h₂ : P.spread hj m y 0 (ComposableArrows.mk₀ j₀) 0 ∅ m = y := by
      rw [spread_apply P hj _ _ _ _ _ _ (empty_subset _) (by simp)]
      have h := P.act_pull (ComposableArrows.mk₀ j₀) α 0 1 ∅ (Fin.zero_le _) (empty_subset _) m m
        (by simp)
      have hi (a b : Fin 1) : P.act (ComposableArrows.mk₀ j₀) a b ∅ m m = LinearMap.id := by
        obtain rfl : a = b := Subsingleton.elim _ _
        exact P.act_self _ _ _
      rw [ite_eq_left (by simp [Keeps]), image_empty, hi] at h
      exact LinearMap.congr_fun
        ((eq_of_heq (P.heq_act (hid α) 0 1 ∅ m m)).symm.trans h) y
    rw [h₁, h₂, sub_zero]

end Contraction

end System

/-- The total complex of a simplex is quasi-isomorphic to the complex at its first vertex. -/
theorem Diagram.quasiIso_evalAt_zero {n : ℕ} (x : TauCeti.DGNerve.Simplex R (KInj R) n) :
    QuasiIso ((Diagram.ofSimplex x).system.evalAt 0) :=
  System.quasiIso_eval_initial _
    (Limits.IsInitial.ofUniqueHom (fun j ↦ homOfLE (Fin.zero_le j)) fun _ _ ↦ Subsingleton.elim _ _)

section Replacement

variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

private theorem copy_coh {n : ℕ} (z : TauCeti.DGNerve.Simplex R (KInj R) n)
    (Y : Fin (n + 1) → KInj R) (hY : z.obj = Y) (i j : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (z.copy Y hY).coh i j S d hij hS hd ≍ z.coh i j S d hij hS hd := by
  subst hY
  rw [TauCeti.DGNerve.Simplex.copy_eq]

/-- The K-injective replacement of a strict diagram, as a strict map of systems. -/
@[expose] def System.toReplacement :
    System.Hom (System.ofFunctor F) (Diagram.ofFunctor F).system where
  app j := (TauCeti.ιInjectiveReplacement (ModuleCat.{0} R)).app (F.obj j)
  act κ i j S hij hS p q h x := by
    rw [System.ofFunctor_act]
    have e (d : ℤ) (hd : d + #S = 0) := eq_of_heq (copy_coh
      (TauCeti.DGNerve.Simplex.ofComposableArrows
        (κ ⋙ F ⋙ replacementFunctor R))
      (fun i ↦ replacement (F.obj (κ.obj i))) rfl i j S d hij hS hd)
    rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · obtain rfl : q = p := by simpa using h
      refine Eq.trans ?_ ((Diagram.ofFunctor F).act_ev κ i j ∅ q q 0 _ hij hS h
        (hd := by simp)).symm
      refine Eq.trans ?_ (congrArg (ev R _ 0 q (add_zero q)) (((e 0 (by simp)).trans
        (TauCeti.DGNerve.Simplex.ofComposableArrows_coh_empty _ hij)).trans
          (dgClosedHom_replacementFunctor_map
            (F.map (κ.map (homOfLE hij))))).symm)
      rw [strictAct_empty F κ hij]
      refine Eq.trans ?_ (ev_apply R
        (X := replacement (F.obj (κ.obj i)))
        (Y := replacement (F.obj (κ.obj j))) _ 0 q (add_zero q) _).symm
      refine Eq.trans ?_ (congrArg (fun z ↦ ModuleCat.Hom.hom z _)
        (CochainComplex.HomComplex.Cochain.ofHom_v _ _)).symm
      exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
        ((TauCeti.ιInjectiveReplacement (ModuleCat.{0} R)).naturality
          (F.map (κ.map (homOfLE hij)))) q) x
    · rw [strictAct_of_ne F κ i j (ne_empty_of_mem ht)]
      refine Eq.trans ?_ ((Diagram.ofFunctor F).act_ev κ i j S p q (-#S) _ hij hS h
        (hd := neg_add_cancel _)).symm
      refine (map_zero _).trans (Eq.trans ?_ (congrArg (ev R _ (-#S) q (by omega))
        ((e (-#S) (neg_add_cancel _)).trans
          (TauCeti.DGNerve.Simplex.ofComposableArrows_coh_of_ne_empty _
            (ne_empty_of_mem ht)))).symm)
      exact (map_zero _).symm

theorem System.toReplacement_app (j : J) : (System.toReplacement F).app j =
    (TauCeti.ιInjectiveReplacement (ModuleCat.{0} R)).app (F.obj j) := rfl

theorem System.quasiIso_toReplacement (j : J) : QuasiIso ((System.toReplacement F).app j) :=
  inferInstanceAs (QuasiIso ((TauCeti.ιInjectiveReplacement (ModuleCat.{0} R)).app (F.obj j)))

/-- The total complex of a strict diagram is quasi-isomorphic to the total complex of its
K-injective replacement. -/
theorem System.quasiIso_limMap_toReplacement : QuasiIso (System.limMap (System.toReplacement F)) :=
  System.quasiIso_limMap _ (System.quasiIso_toReplacement F)

end Replacement

end Masullo.Complete.EInfinity.Holim
