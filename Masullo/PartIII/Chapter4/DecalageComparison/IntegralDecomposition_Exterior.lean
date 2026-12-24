module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Tate

/-! Complete Theorem III.4.5.2.1, p. 347. The inverse exterior substitution is
a product of adjacent elementary substitutions. We work with all coefficient
functions first, keeping a polynomial monomial fixed. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

section Exterior

variable {V B : Type*} [CommRing V] [AddCommGroup B] [Module V B] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Ext" => Finset Idx
local notation "Rows" => (Ext → B)

private theorem next_ne (i : Idx) : tateNext i ≠ i := fun h =>
  Nat.succ_ne_self i.2 (congrArg Prod.snd h)

/-- Consecutive Tate indices in one direction have no intervening generator. -/
theorem tateSign_next (E : Ext) (i : Idx) :
    tateSign E (tateNext i) = if i ∈ E then -tateSign E i else tateSign E i := by
  let F := E.filter fun j => j.1 < i.1 ∨ j.1 = i.1 ∧ j.2 < i.2
  have h : E.filter (fun j => j.1 < i.1 ∨ j.1 = i.1 ∧ j.2 < i.2+1) =
      if i ∈ E then insert i F else F := by
    ext j
    by_cases hj : j = i
    · subst j
      split_ifs <;> simp_all only [F, Finset.mem_filter, Finset.mem_insert, lt_self_iff_false,
        false_or, true_or, and_true, Nat.lt_succ_self, and_false]
    have hne : j.1 = i.1 → j.2 ≠ i.2 := fun he hf => hj (Prod.ext he hf)
    have hlt : j.1 = i.1 ∧ j.2 < i.2 + 1 ↔ j.1 = i.1 ∧ j.2 < i.2 := by omega
    split_ifs <;> simp only [F, Finset.mem_insert, hj, false_or, Finset.mem_filter, hlt]
  have hi : i ∉ F := by simp only [F, Finset.mem_filter, lt_self_iff_false, and_false,
    or_self, not_false_eq_true]
  dsimp only [tateSign, tateNext]
  rw [h]
  split_ifs
  · rw [Finset.card_insert_of_notMem hi, pow_succ, mul_neg_one]
  · rfl

private theorem sign_self (E : Ext) (i : Idx) :
    tateSign (insert i E) i = tateSign E i := by
  simp only [tateSign, Finset.filter_insert, lt_self_iff_false, and_false, or_self, ite_false]

private theorem sign_move {E : Ext} {i j : Idx} (hi : i ∉ E) (hk : tateNext i ∉ E)
    (hj : j ≠ tateNext i) :
    tateSign (insert i E) j = tateSign (insert (tateNext i) E) j := by
  have h : (i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2) ↔
      ((tateNext i).1 < j.1 ∨ (tateNext i).1 = j.1 ∧ (tateNext i).2 < j.2) := by
    have hne : j.1 = i.1 → j.2 ≠ i.2+1 := fun he hf => hj (Prod.ext he hf)
    dsimp only [tateNext]
    omega
  rw [tateSign, tateSign, Finset.filter_insert, Finset.filter_insert]
  split_ifs with h₁ h₂ h₃
  · rw [Finset.card_insert_of_notMem (fun h' => hi (Finset.mem_filter.mp h').1),
      Finset.card_insert_of_notMem (fun h' => hk (Finset.mem_filter.mp h').1)]
  · exact (h₂ (h.mp h₁)).elim
  · exact (h₁ (h.mpr h₃)).elim
  · rfl

private def derivRows (X : Idx → Module.End V B) (f : Rows) : Rows := fun E =>
  ∑ j ∈ E, tateSign E j • X j (f (E.erase j))

private def contractRow (i : Idx) (f : Rows) : Rows := fun E =>
  if i ∈ E then 0 else tateSign E i • f (insert i E)

private def alterRow (i : Idx) (A : Module.End V B) (f : Rows) : Rows := fun E =>
  if tateNext i ∈ E ∧ i ∉ E then A (f (insert i (E.erase (tateNext i)))) else 0

private def shear (i : Idx) (A : Module.End V B) : Rows ≃ₗ[V] Rows where
  toFun f := f - alterRow i A f
  invFun f := f + alterRow i A f
  left_inv f := by
    funext E
    simp only [Pi.add_apply, Pi.sub_apply, alterRow, Finset.mem_insert_self, not_true_eq_false,
      and_false, ite_false, sub_zero, sub_add_cancel]
  right_inv f := by
    funext E
    simp only [Pi.add_apply, Pi.sub_apply, alterRow, Finset.mem_insert_self, not_true_eq_false,
      and_false, ite_false, add_zero, add_sub_cancel_right]
  map_add' f g := by
    funext E
    simp only [Pi.add_apply, Pi.sub_apply, alterRow, map_add]
    split_ifs <;> abel
  map_smul' s f := by
    funext E
    simp only [Pi.smul_apply, Pi.sub_apply, alterRow, map_smul, RingHom.id_apply, smul_sub]
    split_ifs <;> simp only [smul_zero]

private theorem shear_apply (i : Idx) (A : Module.End V B) (f : Rows) (E : Ext) :
    shear i A f E = f E -
      if tateNext i ∈ E ∧ i ∉ E then A (f (insert i (E.erase (tateNext i)))) else 0 := rfl

private theorem shear_contract_ne (i : Idx) (A : Module.End V B) (f : Rows)
    {j : Idx} (hj : j ≠ tateNext i) :
    shear i A (contractRow j f) = contractRow j (shear i A f) := by
  funext E
  by_cases he : j ∈ E
  · have hm : j ∈ insert i (E.erase (tateNext i)) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj, he⟩)
    simp only [shear_apply, contractRow, he, hm, ite_true, map_zero, ite_self, sub_zero]
  by_cases hi : i = j
  · subst j
    simp only [shear_apply, contractRow, Finset.mem_insert_self, ite_true, map_zero, ite_self,
      not_true_eq_false, and_false, ite_false, sub_zero]
  have hn : j ∉ insert i (E.erase (tateNext i)) := by
    simp only [Finset.mem_insert, Ne.symm hi, Finset.mem_erase, he, and_false, or_self, not_false_eq_true]
  simp only [shear_apply, contractRow, he, hn, ite_false]
  simp only [Finset.mem_insert,
    hi, Ne.symm hj, false_or, smul_sub]
  split_ifs with h
  · obtain ⟨hk, ha⟩ := h
    have hsign := sign_move (E := E.erase (tateNext i))
      (fun h => ha (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _) hj
    rw [Finset.insert_erase hk] at hsign
    rw [hsign, map_zsmul, Finset.erase_insert_of_ne hj, Finset.insert_comm i j]
  · rw [smul_zero]

private theorem shear_contract_next (i : Idx) (A : Module.End V B) (f : Rows) :
    shear i A (contractRow (tateNext i) f) =
      contractRow (tateNext i) (shear i A f) + A ∘ contractRow i f := by
  funext E
  by_cases hi : i ∈ E
  · simp only [Pi.add_apply, Function.comp_apply, shear_apply, contractRow,
      Finset.mem_insert, hi, or_true, and_false, not_true_eq_false, ite_false, sub_zero, ite_true,
      map_zero, add_zero]
  by_cases hk : tateNext i ∈ E
  · have hn : i ∉ E.erase (tateNext i) := fun h => hi (Finset.mem_of_mem_erase h)
    have hs := sign_move hn (Finset.notMem_erase _ _) (next_ne i).symm
    rw [Finset.insert_erase hk] at hs
    simp only [Pi.add_apply, Function.comp_apply, shear_apply, contractRow, hk, hi, not_false_eq_true,
      and_self, ite_true, ite_false, Finset.mem_insert, next_ne, Finset.notMem_erase,
      or_self, tateSign_next, true_or, hs, Finset.insert_comm (tateNext i) i,
      Finset.insert_erase hk, neg_smul, map_neg, zero_sub, neg_neg, zero_add]
  · simp only [Pi.add_apply, Function.comp_apply, shear_apply, contractRow, hk, hi, not_false_eq_true,
      false_and, ite_false, ite_true, sub_zero, Finset.mem_insert_self, Finset.mem_insert,
      Ne.symm (next_ne i), false_or, and_self, Finset.erase_insert hk, tateSign_next, map_zsmul, smul_sub,
      sub_add_cancel]

private theorem alter_deriv (i : Idx) (A : Module.End V B) (f : Rows)
    (X : Idx → Module.End V B) (hc : ∀ j, Commute A (X j)) (E : Ext) :
    alterRow i A (derivRows X f) E = derivRows X (alterRow i A f) E +
      if tateNext i ∈ E then tateSign E (tateNext i) • A (X i (f (E.erase (tateNext i)))) else 0 := by
  by_cases hk : tateNext i ∈ E
  swap
  · simp only [derivRows, alterRow, hk, false_and, ite_false, Finset.mem_erase, and_false,
      map_zero, smul_zero, Finset.sum_const_zero, add_zero]
  rw [ite_eq_left hk]
  by_cases hi : i ∈ E
  · rw [alterRow, ite_eq_right (fun h => h.2 hi), derivRows, Finset.sum_eq_single_of_mem i hi]
    · have hne : tateNext i ∈ E.erase i := Finset.mem_erase.mpr ⟨next_ne i, hk⟩
      rw [alterRow, ite_eq_left ⟨hne, Finset.notMem_erase _ _⟩, Finset.erase_right_comm,
        Finset.insert_erase (Finset.mem_erase.mpr ⟨(next_ne i).symm, hi⟩), tateSign_next, ite_eq_left hi,
        neg_smul, ← mul_apply_eq_comp, ← (hc i).eq, mul_apply_eq_comp, add_neg_cancel]
    · intro j _ hj
      have h : i ∈ E.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj, hi⟩
      rw [alterRow, ite_eq_right (fun ha => ha.2 h), map_zero, smul_zero]
  have hn : i ∉ E.erase (tateNext i) := fun h => hi (Finset.mem_of_mem_erase h)
  have hs (j : Idx) (hj : j ≠ tateNext i) :
      tateSign (insert i (E.erase (tateNext i))) j = tateSign E j := by
    simpa only [Finset.insert_erase hk] using sign_move hn (Finset.notMem_erase _ _) hj
  rw [alterRow, ite_eq_left ⟨hk, hi⟩, derivRows, Finset.sum_insert hn, Finset.erase_insert hn,
    map_add, map_sum, hs i (next_ne i).symm, tateSign_next, ite_eq_right hi, map_zsmul, add_comm,
    derivRows, ← Finset.add_sum_erase _ _ hk]
  conv_rhs =>
    arg 1
    arg 1
    rw [alterRow, ite_eq_right (fun h => Finset.notMem_erase _ _ h.1), map_zero, smul_zero]
  rw [zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj', hjE⟩ := Finset.mem_erase.mp hj
  have hij : i ≠ j := fun h => hi (h.symm ▸ hjE)
  have hn' : i ∉ E.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [hs j hj', Finset.erase_insert_of_ne hij, Finset.erase_right_comm, map_zsmul,
    alterRow, ite_eq_left ⟨Finset.mem_erase.mpr ⟨Ne.symm hj', hk⟩, hn'⟩,
    ← mul_apply_eq_comp, (hc j).eq, mul_apply_eq_comp]

private theorem shear_deriv (i : Idx) (A : Module.End V B) (f : Rows)
    (X : Idx → Module.End V B) (hc : ∀ j, Commute A (X j)) (hn : A * X i = X (tateNext i)) :
    shear i A (derivRows X f) =
      derivRows (fun j => if j = tateNext i then 0 else X j) (shear i A f) := by
  funext E
  have hd : derivRows X (shear i A f) E = derivRows X f E - derivRows X (alterRow i A f) E := by
    change derivRows X (f - alterRow i A f) E = _
    simp only [derivRows, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
  change derivRows X f E - alterRow i A (derivRows X f) E = _
  rw [alter_deriv i A f X hc, ← sub_sub, ← hd, ← mul_apply_eq_comp, hn, derivRows, derivRows]
  by_cases hk : tateNext i ∈ E
  · rw [ite_eq_left hk, ← Finset.sum_erase_add _ _ hk, ← Finset.sum_erase_add E
      (fun j => tateSign E j • (if j = tateNext i then (0 : Module.End V B) else X j)
        (shear i A f (E.erase j))) hk]
    have he : shear i A f (E.erase (tateNext i)) = f (E.erase (tateNext i)) := by
      rw [shear_apply, ite_eq_right (fun h => Finset.notMem_erase _ _ h.1), sub_zero]
    rw [he, add_sub_cancel_right, ite_eq_left rfl, LinearMap.zero_apply, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  · rw [ite_eq_right hk, sub_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (show j ≠ tateNext i from
      fun h => hk (h ▸ hj))]

private theorem next_inj {i j : Idx} (h : tateNext i = tateNext j) : i = j :=
  by simpa only [tateNext, Prod.mk.injEq, Nat.add_right_cancel_iff, Prod.ext_iff] using h

private def levels (l : ℕ) : ℕ → List (Fin l × ℕ)
  | 0 => []
  | n+1 => levels l n ++ (List.finRange l).map (fun i => (i,n))

private theorem mem_levels {i : Idx} {n : ℕ} : i ∈ levels l n ↔ i.2 < n := by
  induction n with
  | zero => simp only [levels, List.not_mem_nil, Nat.not_lt_zero]
  | succ n ih =>
    obtain ⟨i,k⟩ := i
    simp only [levels, List.mem_append, ih, List.mem_map, List.mem_finRange, true_and,
      Prod.mk.injEq, exists_eq_left]
    omega

private theorem levels_pairwise (l n : ℕ) :
    (levels l n).Pairwise (fun i j => i ≠ j ∧ i ≠ tateNext j) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [levels, List.pairwise_append, List.pairwise_map]
    refine ⟨ih, (List.nodup_finRange l).imp (fun {a b} hab =>
      ⟨fun h => hab (congrArg Prod.fst h), fun h => Nat.succ_ne_self n
        (congrArg Prod.snd h.symm)⟩), ?_⟩
    intro i hi j hj
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
    have h := mem_levels.mp hi
    exact ⟨fun e => h.ne (congrArg Prod.snd e), fun e =>
      (Nat.ne_of_lt (Nat.lt_succ_of_lt h)) (congrArg Prod.snd e)⟩

variable (A : Fin l × ℕ → Module.End V B)

private def sweep : List Idx → Rows ≃ₗ[V] Rows
  | [] => LinearEquiv.refl _ _
  | i :: w => (sweep w).trans (shear i (A i))

private theorem sweep_deriv (X : Idx → Module.End V B) (hc : ∀ i j, Commute (A i) (X j))
    (hn : ∀ i, A i * X i = X (tateNext i)) (f : Rows) (w : List Idx)
    (hw : w.Pairwise (fun i j => i ≠ j ∧ i ≠ tateNext j)) :
    sweep A w (derivRows X f) =
      derivRows (fun j => if j ∈ w.map tateNext then 0 else X j) (sweep A w f) := by
  induction w with
  | nil => simp only [sweep, List.map_nil, List.not_mem_nil, ite_false, LinearEquiv.refl_apply]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.pairwise_cons.mp hw
    let Z (j : Idx) := if j ∈ w.map tateNext then 0 else X j
    have hZ (j : Idx) : Commute (A i) (Z j) := by
      dsimp only [Z]
      split_ifs
      · exact Commute.zero_right _
      · exact hc i j
    have hne : i ∉ w.map tateNext := fun h => by
      obtain ⟨j, hj, e⟩ := List.mem_map.mp h
      exact (hi j hj).2 e.symm
    have hne' : tateNext i ∉ w.map tateNext := fun h => by
      obtain ⟨j, hj, e⟩ := List.mem_map.mp h
      exact (hi j hj).1 (next_inj e).symm
    have he : A i * Z i = Z (tateNext i) := by
      dsimp only [Z]
      rw [ite_eq_right hne, ite_eq_right hne', hn]
    rw [sweep, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ih hw, shear_deriv i _ _ Z hZ he]
    congr 1
    funext j
    simp only [Z, List.map_cons, List.mem_cons, ite_or]

private theorem sweep_commute (T : Module.End V B) (hc : ∀ i, Commute (A i) T)
    (f : Rows) (w : List Idx) :
    sweep A w (T ∘ f) = T ∘ sweep A w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [sweep, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ih]
    funext E
    simp only [shear_apply, Function.comp_apply, map_sub]
    split_ifs
    · rw [← mul_apply_eq_comp, (hc i).eq, mul_apply_eq_comp]
    · rw [map_zero]

private theorem sweep_contract (j : Idx) (f : Rows) (w : List Idx)
    (hj : j ∉ w.map tateNext) :
    sweep A w (contractRow j f) = contractRow j (sweep A w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hj
    rw [sweep, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ih hj.2,
      shear_contract_ne _ _ _ hj.1]

private theorem sweep_pair (hc : ∀ i j, Commute (A i) (A j)) (j : Idx) (f : Rows) (w : List Idx)
    (hw : w.Pairwise (fun i j => i ≠ j ∧ i ≠ tateNext j)) (hj : j ∈ w) :
    sweep A w ((A j) ∘ contractRow j f - contractRow (tateNext j) f) =
      -contractRow (tateNext j) (sweep A w f) := by
  induction w with
  | nil => exact (List.not_mem_nil hj).elim
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.pairwise_cons.mp hw
    rw [sweep, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    rcases List.mem_cons.mp hj with rfl | hj
    · have hne : j ∉ w.map tateNext := fun h => by
        obtain ⟨k, hk, e⟩ := List.mem_map.mp h
        exact (hi k hk).2 e.symm
      have hne' : tateNext j ∉ w.map tateNext := fun h => by
        obtain ⟨k, hk, e⟩ := List.mem_map.mp h
        exact (hi k hk).1 (next_inj e).symm
      have comm (g : Rows) : shear j (A j) (A j ∘ g) = A j ∘ shear j (A j) g :=
        sweep_commute A (A j) (fun i => hc i j) g [j]
      rw [map_sub, sweep_commute A _ (fun i => hc i j), sweep_contract _ _ _ _ hne,
        sweep_contract _ _ _ _ hne', map_sub, comm, shear_contract_next,
        shear_contract_ne _ _ _ (next_ne j).symm]
      have he (g : Rows) : contractRow j (shear j (A j) g) = contractRow j g := by
        funext E
        simp only [contractRow, shear_apply, Finset.mem_insert_self, not_true_eq_false,
          and_false, ite_false, sub_zero]
      rw [he]
      abel
    · rw [ih hw hj, map_neg, shear_contract_ne _ _ _ (fun h => (hi j hj).1 (next_inj h).symm)]

/-- A property stable under one elementary substitution in either direction
is stable under a finite product and its inverse. -/
private theorem sweep_preserves (P : Rows → Prop)
    (h : ∀ (i : Idx) (f : Rows), P f →
      P (f - alterRow i (A i) f) ∧ P (f + alterRow i (A i) f))
    (w : List Idx) (f : Rows) (hf : P f) :
    P (sweep A w f) ∧ P ((sweep A w).symm f) := by
  induction w generalizing f with
  | nil => exact ⟨hf, hf⟩
  | cons i w ih =>
    exact ⟨(h i _ (ih f hf).1).1, (ih _ (h i f hf).2).2⟩

private theorem sweep_eqOn (P : Ext → Prop)
    (h : ∀ i E, P E → tateNext i ∈ E → i ∉ E → P (insert i (E.erase (tateNext i))))
    (w : List Idx) (f g : Rows) (hf : ∀ E, P E → f E = g E) (E : Ext) (he : P E) :
    sweep A w f E = sweep A w g E ∧ (sweep A w).symm f E = (sweep A w).symm g E := by
  have hstep (i : Idx) (z : Rows) (hz : ∀ E, P E → z E = 0) (F : Ext) (hF : P F) :
      alterRow i (A i) z F = 0 := by
    rw [alterRow]
    split_ifs with hh
    · rw [hz _ (h i F hF hh.1 hh.2), map_zero]
    · rfl
  have hh := sweep_preserves A (fun z => ∀ F, P F → z F = 0)
    (fun i z hz => ⟨fun F hF => by
      rw [Pi.sub_apply, hz F hF, hstep i z hz F hF, sub_zero], fun F hF => by
      rw [Pi.add_apply, hz F hF, hstep i z hz F hF, add_zero]⟩)
    w (f - g) (fun F hF => sub_eq_zero.mpr (hf F hF))
  simpa only [map_sub, Pi.sub_apply, sub_eq_zero] using And.intro (hh.1 E he) (hh.2 E he)

private def height (E : Ext) : ℕ := E.sup Prod.snd

private theorem height_le {E : Ext} {n : ℕ} : height E ≤ n ↔ ∀ i ∈ E, i.2 ≤ n :=
  Finset.sup_le_iff

private theorem height_move (n : ℕ) (i : Idx) (E : Ext) (he : height E ≤ n)
    (hk : tateNext i ∈ E) (_hi : i ∉ E) : height (insert i (E.erase (tateNext i))) ≤ n := by
  apply height_le.mpr
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact Nat.le_of_succ_le (height_le.mp he _ hk)
  · exact height_le.mp he _ (Finset.mem_of_mem_erase h)

private theorem sweep_append (u w : List Idx) :
    sweep A (u ++ w) = (sweep A w).trans (sweep A u) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, sweep, ih, sweep]; rfl

private theorem sweep_high (n : ℕ) (w : List Idx) (hw : ∀ i ∈ w, n ≤ i.2)
    (f : Rows) (E : Ext) (he : height E ≤ n) :
    sweep A w f E = f E ∧ (sweep A w).symm f E = f E := by
  induction w generalizing f with
  | nil => exact ⟨rfl, rfl⟩
  | cons i w ih =>
    have hn : tateNext i ∉ E := fun h =>
      (Nat.not_succ_le_self i.2) ((height_le.mp he _ h).trans (hw i List.mem_cons_self))
    have hz (g : Rows) : alterRow i (A i) g E = 0 :=
      ite_eq_right (fun h => hn h.1)
    specialize ih (fun j hj => hw _ (List.mem_cons_of_mem _ hj))
    constructor
    · change (sweep A w f - alterRow i (A i) (sweep A w f)) E = _
      rw [Pi.sub_apply, hz, sub_zero, (ih f).1]
    · change (sweep A w).symm (f + alterRow i (A i) f) E = _
      rw [(ih _).2, Pi.add_apply, hz, add_zero]

private theorem sweep_stable {n m : ℕ} (hm : n ≤ m) (f : Rows) (E : Ext) (he : height E ≤ n) :
    sweep A (levels l m) f E = sweep A (levels l n) f E ∧
    (sweep A (levels l m)).symm f E = (sweep A (levels l n)).symm f E := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ m hm ih =>
    let w := (List.finRange l).map (fun i => (i,m))
    have hw (i : Idx) (hi : i ∈ w) : m ≤ i.2 := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact le_rfl
    rw [levels, sweep_append, LinearEquiv.trans_apply]
    exact ⟨(sweep_eqOn A (fun F => height F ≤ m) (height_move m) (levels l m) _ f
      (fun F hF => (sweep_high A m w hw f F hF).1) E (he.trans hm)).1.trans ih.1,
      (sweep_high A m w hw _ E (he.trans hm)).2.trans ih.2⟩

private def exteriorChange : Rows ≃ₗ[V] Rows where
  toFun f E := sweep A (levels l (height E)) f E
  invFun f E := (sweep A (levels l (height E))).symm f E
  left_inv f := by
    funext E
    let e := sweep A (levels l (height E))
    refine Eq.trans (sweep_eqOn A (fun F => height F ≤ height E) (height_move (height E))
      (levels l (height E)) _ (e f) (fun F hF => (sweep_stable A hF f F le_rfl).1.symm) E le_rfl).2 ?_
    rw [show (sweep A (levels l (height E))).symm (e f) = f from e.symm_apply_apply f]
  right_inv f := by
    funext E
    let e := sweep A (levels l (height E))
    refine Eq.trans (sweep_eqOn A (fun F => height F ≤ height E) (height_move (height E))
      (levels l (height E)) _ (e.symm f) (fun F hF => (sweep_stable A hF f F le_rfl).2.symm) E le_rfl).1 ?_
    rw [show sweep A (levels l (height E)) (e.symm f) = f from e.apply_symm_apply f]
  map_add' f g := by funext E; rw [map_add]; rfl
  map_smul' s f := by funext E; rw [map_smul]; rfl

private theorem exteriorChange_apply (f : Rows) (E : Ext) {m : ℕ} (h : height E ≤ m) :
    exteriorChange A f E = sweep A (levels l m) f E :=
  (sweep_stable A h f E le_rfl).1.symm

private theorem change_deriv (X : Idx → Module.End V B) (hc : ∀ i j, Commute (A i) (X j))
    (hn : ∀ i, A i * X i = X (tateNext i)) (f : Rows) :
    exteriorChange A (derivRows X f) =
      derivRows (fun j => if j.2 = 0 then X j else 0) (exteriorChange A f) := by
  funext E
  let n := height E
  rw [exteriorChange_apply A _ E (le_refl n), sweep_deriv A X hc hn f _ (levels_pairwise l n),
    derivRows, derivRows]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j.2 ≤ n := height_le.mp le_rfl _ hj
  have h' : height (E.erase j) ≤ n :=
    height_le.mpr fun _ hk => height_le.mp le_rfl _ (Finset.mem_of_mem_erase hk)
  rw [exteriorChange_apply A f _ h']
  by_cases hz : j.2 = 0
  · have hmem : j ∉ (levels l n).map tateNext := fun h => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact Nat.succ_ne_zero _ hz
    rw [ite_eq_right hmem, ite_eq_left hz]
  · have hmem : j ∈ (levels l n).map tateNext :=
      List.mem_map.mpr ⟨(j.1,j.2-1), mem_levels.mpr (show j.2-1 < n by omega),
        Prod.ext rfl (show j.2-1+1 = j.2 by omega)⟩
    rw [ite_eq_left hmem, ite_eq_right hz]

private theorem change_pair (hc : ∀ i j, Commute (A i) (A j)) (j : Idx) (f : Rows) :
    exteriorChange A ((A j) ∘ contractRow j f - contractRow (tateNext j) f) =
      -contractRow (tateNext j) (exteriorChange A f) := by
  funext E
  let n := max (height E) (j.2+1)
  have he : height E ≤ n := le_max_left _ _
  have hj : j.2+1 ≤ n := le_max_right _ _
  have he' : height (insert (tateNext j) E) ≤ n := by
    apply height_le.mpr
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj
    · exact height_le.mp he _ hi
  rw [exteriorChange_apply A _ E he, sweep_pair A hc j f _ (levels_pairwise l n)
    (mem_levels.mpr hj)]
  simp only [Pi.neg_apply, contractRow, exteriorChange_apply A f _ he']

private theorem change_card (f g : Rows) (E : Ext) (h : ∀ F : Ext, F.card = E.card → f F = g F) :
    exteriorChange A f E = exteriorChange A g E ∧
    (exteriorChange A).symm f E = (exteriorChange A).symm g E := by
  refine sweep_eqOn A (fun F => F.card = E.card) ?_ (levels l (height E)) f g h E rfl
  intro i F hF hk hi
  rw [Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_of_mem_erase hm)),
    Finset.card_erase_add_one hk, hF]

end Exterior

section Restricted

variable {V B : Type 1} [CommRing V] [AddCommGroup B] [Module V B] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Ext" => Finset Idx
local notation "Rows" => (Ext → B)
local notation "Mon" => (Ext × (Idx →₀ ℕ))
local notation "Deg[" n "]" => {b : Mon // tateDegree b = n}
local notation "RF[" t ";" n "]" => restrictedFamilies t (fun _ : Deg[n] => B)

private def row {t : V} {n : ℤ} (x : RF[t;n]) (m : Idx →₀ ℕ) : Rows :=
  fun E => tateCoeff x (E,m)

private theorem row_apply {t : V} {n : ℤ} (x : RF[t;n]) (b : Deg[n]) :
    row x b.val.2 b.val.1 = x.val b := dite_eq_left b.property

private theorem row_zero {t : V} {n : ℤ} (x : RF[t;n]) (m : Idx →₀ ℕ) (E : Ext)
    (h : tateDegree (E,m) ≠ n) : row x m E = 0 := dite_eq_right h

variable (A : Fin l × ℕ → Module.End V B) (t : V)

private theorem change_restricted {n : ℤ}
    (ha : ∀ r : ℕ, ∃ N : ℕ, ∀ i : Idx, N ≤ i.2 → ∃ Z : Module.End V B, A i = t ^ r • Z)
    (x : RF[t;n]) (r : ℕ) :
    {b : Deg[n] | ¬ ∃ y, exteriorChange A (row x b.val.2) b.val.1 = t ^ r • y}.Finite ∧
    {b : Deg[n] | ¬ ∃ y, (exteriorChange A).symm (row x b.val.2) b.val.1 = t ^ r • y}.Finite := by
  classical
  obtain ⟨N, hN⟩ := ha r
  let F : Finset Deg[n] := (x.property r).toFinset
  let S := (Finset.univ (α := Fin l) ×ˢ Finset.range (N+1)) ∪ F.biUnion (fun b => b.val.1)
  let T := F.image (fun b => b.val.2)
  let W := S.powerset ×ˢ T
  have hW : (Subtype.val ⁻¹' (W : Set Mon) : Set Deg[n]).Finite :=
    W.finite_toSet.preimage Subtype.val_injective.injOn
  have hb (b : Deg[n]) (h : b ∉ Subtype.val ⁻¹' (W : Set Mon)) :
      (∃ y, exteriorChange A (row x b.val.2) b.val.1 = t ^ r • y) ∧
      (∃ y, (exteriorChange A).symm (row x b.val.2) b.val.1 = t ^ r • y) := by
    let P (f : Rows) := ∀ E : Ext, (E,b.val.2) ∉ W → ∃ y, f E = t ^ r • y
    have hx : P (row x b.val.2) := by
      intro E he
      by_cases hd : tateDegree (E,b.val.2) = n
      · let c : Deg[n] := ⟨(E,b.val.2),hd⟩
        change ∃ y, row x c.val.2 c.val.1 = _
        rw [row_apply]
        by_contra hn
        have hc : c ∈ F := ((x.property r).mem_toFinset).mpr hn
        refine he (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.mem_image.mpr ⟨c,hc,rfl⟩⟩)
        exact fun j hj => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,hc,hj⟩)
      · exact ⟨0, by rw [row_zero x _ _ hd, smul_zero]⟩
    have halt (i : Idx) (f : Rows) (hf : P f) : P (alterRow i (A i) f) := by
      intro E he
      rw [alterRow]
      split_ifs with hmove
      swap
      · exact ⟨0, (smul_zero _).symm⟩
      by_cases hi : N ≤ i.2
      · obtain ⟨Z, hZ⟩ := hN i hi
        rw [hZ]
        exact ⟨_, rfl⟩
      have hs : tateNext i ∈ S := Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.succ_lt_succ (lt_of_not_ge hi))⟩)
      have hne : (insert i (E.erase (tateNext i)),b.val.2) ∉ W := by
        intro hm
        obtain ⟨he', ht⟩ := Finset.mem_product.mp hm
        refine he (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, ht⟩)
        intro j hj
        by_cases hj' : j = tateNext i
        · exact hj' ▸ hs
        exact Finset.mem_powerset.mp he' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj',hj⟩))
      obtain ⟨y, hy⟩ := hf _ hne
      exact ⟨A i y, by rw [hy, map_smul]⟩
    have hstep (i : Idx) (f : Rows) (hf : P f) :
        P (f - alterRow i (A i) f) ∧ P (f + alterRow i (A i) f) := by
      constructor <;> intro E he <;> obtain ⟨y,hy⟩ := hf _ he <;>
        obtain ⟨z,hz⟩ := halt i f hf _ he
      · exact ⟨y-z, by rw [Pi.sub_apply, hy, hz, smul_sub]⟩
      · exact ⟨y+z, by rw [Pi.add_apply, hy, hz, smul_add]⟩
    have hw := sweep_preserves A P hstep (levels l (height b.val.1)) _ hx
    exact ⟨hw.1 b.val.1 h, hw.2 b.val.1 h⟩
  exact ⟨hW.subset fun b hn => by_contra fun h => hn (hb b h).1,
    hW.subset fun b hn => by_contra fun h => hn (hb b h).2⟩

private theorem change_row {n : ℤ} (x y : RF[t;n]) (m : Idx →₀ ℕ)
    (h : ∀ b : Deg[n], y.val b = exteriorChange A (row x b.val.2) b.val.1) :
    row y m = exteriorChange A (row x m) := by
  funext E
  by_cases he : tateDegree (E,m) = n
  · exact (row_apply y ⟨(E,m),he⟩).trans (h _)
  rw [row_zero y _ _ he]
  have hz (F : Ext) (hf : F.card = E.card) : row x m F = (0 : Rows) F :=
    row_zero x _ _ (by simpa only [tateDegree, hf] using he)
  rw [(change_card A _ _ E hz).1, map_zero]
  rfl

private theorem symm_change_row {n : ℤ} (x y : RF[t;n]) (m : Idx →₀ ℕ)
    (h : ∀ b : Deg[n], y.val b = (exteriorChange A).symm (row x b.val.2) b.val.1) :
    row y m = (exteriorChange A).symm (row x m) := by
  funext E
  by_cases he : tateDegree (E,m) = n
  · exact (row_apply y ⟨(E,m),he⟩).trans (h _)
  rw [row_zero y _ _ he]
  have hz (F : Ext) (hf : F.card = E.card) : row x m F = (0 : Rows) F :=
    row_zero x _ _ (by simpa only [tateDegree, hf] using he)
  rw [(change_card A _ _ E hz).2, map_zero]
  rfl

private def restrictedChange
    (ha : ∀ r : ℕ, ∃ N : ℕ, ∀ i : Idx, N ≤ i.2 → ∃ Z : Module.End V B, A i = t ^ r • Z)
    (n : ℤ) : RF[t;n] ≃ₗ[V] RF[t;n] where
  toFun x := ⟨fun b => exteriorChange A (row x b.val.2) b.val.1,
    fun r => (change_restricted A t ha x r).1⟩
  invFun x := ⟨fun b => (exteriorChange A).symm (row x b.val.2) b.val.1,
    fun r => (change_restricted A t ha x r).2⟩
  left_inv x := by
    apply Subtype.ext
    funext b
    dsimp only
    rw [change_row A t x _ _ (fun _ => rfl), LinearEquiv.symm_apply_apply, row_apply]
  right_inv x := by
    apply Subtype.ext
    funext b
    dsimp only
    rw [symm_change_row A t x _ _ (fun _ => rfl), LinearEquiv.apply_symm_apply, row_apply]
  map_add' x y := by
    have h (m : Idx →₀ ℕ) : row (x+y) m = row x m + row y m := by
      funext E
      simp only [row, tateCoeff, Submodule.coe_add, Pi.add_apply]
      split_ifs <;> simp only [add_zero]
    exact Subtype.ext (funext fun b => congrFun ((congrArg (exteriorChange A) (h b.val.2)).trans
      (map_add _ _ _)) b.val.1)
  map_smul' s x := by
    have h (m : Idx →₀ ℕ) : row (s • x) m = s • row x m := by
      funext E
      simp only [row, tateCoeff, Submodule.coe_smul_of_tower, Pi.smul_apply]
      split_ifs <;> simp only [smul_zero]
    exact Subtype.ext (funext fun b => congrFun ((congrArg (exteriorChange A) (h b.val.2)).trans
      (map_smul _ _ _)) b.val.1)

local notation "CC" => CochainComplex (ModuleCat V) ℤ

/-- The coefficient differential after the triangular substitution. Only the
zeroth exterior generators carry operators on the coefficients. The remaining
generators contract against the scalar for the preceding polynomial index. -/
@[expose] def separatedDiff (Z : Fin l → Module.End V B) (lam : ℕ → V)
    (f : Mon → B) (b : Mon) : B :=
  (∑ j ∈ b.1, tateSign b.1 j • (if j.2 = 0 then Z j.1 else 0) (f (b.1.erase j,b.2))) +
    ∑ j ∈ b.2.support, lam j.2 •
      (-(if tateNext j ∈ b.1 then 0 else tateSign b.1 (tateNext j) •
        f (insert (tateNext j) b.1,b.2.update j (b.2 j - 1))))

/-- Restricted coordinates for the differential with all higher operators removed. -/
structure SeparatedCoordinates (Z : Fin l → Module.End V B) (lam : ℕ → V) (K : CC) where
  equiv : ∀ n : ℤ, (K.X n) ≃ₗ[V] RF[t;n]
  differential : ∀ (n : ℤ) (x : K.X n) (b : Deg[n+1]),
    (equiv (n + 1) (K.d n (n + 1) x)).val b =
      separatedDiff Z lam (tateCoeff (equiv n x)) b.val

private theorem diff_row (p : ℕ) (X : Idx → Module.End V B) (lam : ℕ → V)
    (hd : ∀ j, lam j.2 • A j = X j ^ (p-1))
    {n : ℤ} (x : RF[t;n]) (m : Idx →₀ ℕ) (E : Ext) :
    tateDiffCoeff p X lam (tateCoeff x) (E,m) =
      (derivRows X (row x m) + ∑ j ∈ m.support,
        let g := row x (m.update j (m j - 1))
        lam j.2 • (A j ∘ contractRow j g - contractRow (tateNext j) g)) E := by
  simp only [tateDiffCoeff, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, Function.comp_apply, contractRow]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← hd, LinearMap.smul_apply, row, smul_sub, apply_ite (A j), map_zero]
  split_ifs <;> simp only [smul_zero, map_zsmul, smul_comm _ (lam j.2)]

private theorem change_diff (p : ℕ) (X : Idx → Module.End V B) (lam : ℕ → V)
    (hd : ∀ j, lam j.2 • A j = X j ^ (p-1)) (hn : ∀ i, A i * X i = X (tateNext i))
    (hc : ∀ i j, Commute (A i) (X j)) (hA : ∀ i j, Commute (A i) (A j))
    {n : ℤ} (x y : RF[t;n]) (hy : ∀ m, row y m = exteriorChange A (row x m))
    (m : Idx →₀ ℕ) (E : Ext) :
    exteriorChange A (fun F => tateDiffCoeff p X lam (tateCoeff x) (F,m)) E =
      separatedDiff (fun i => X (i,0)) lam (tateCoeff y) (E,m) := by
  have he : (fun j : Idx => if j.2 = 0 then X j else 0) =
      fun j => if j.2 = 0 then X (j.1,0) else 0 := by
    funext j
    split_ifs with h
    · exact congrArg X (Prod.ext rfl h)
    · rfl
  rw [funext (diff_row A t p X lam hd x m)]
  simp only [map_add, map_sum, map_smul, change_deriv A X hc hn,
    change_pair A hA, he, ← hy, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply]
  rfl

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. The inverse triangular
substitution acts on restricted cochains and separates all positive indices. -/
theorem separateExterior (p : ℕ) (X : Idx → Module.End V B) (lam : ℕ → V)
    (hd : ∀ j, lam j.2 • A j = X j ^ (p-1)) (hn : ∀ i, A i * X i = X (tateNext i))
    (hc : ∀ i j, Commute (A i) (X j)) (hA : ∀ i j, Commute (A i) (A j))
    (ha : ∀ r : ℕ, ∃ N : ℕ, ∀ i : Idx, N ≤ i.2 → ∃ Z : Module.End V B, A i = t ^ r • Z)
    {K : CC} (h : TateCoordinates t p X lam K) :
    Nonempty (SeparatedCoordinates t (fun i => X (i,0)) lam K) := by
  refine ⟨⟨fun n => (h.equiv n).trans (restrictedChange A t ha n), fun n x b => ?_⟩⟩
  let y := h.equiv (n+1) (K.d n (n+1) x)
  change exteriorChange A (row y b.val.2) b.val.1 = _
  rw [← change_diff A t p X lam hd hn hc hA (h.equiv n x) _
    (fun m => change_row A t _ _ m (fun _ => rfl)) b.val.2 b.val.1]
  refine (change_card A _ _ _ ?_).1
  intro F hf
  have hd' : tateDegree (F,b.val.2) = n+1 := by
    simpa only [tateDegree, hf] using b.property
  exact (row_apply y ⟨(F,b.val.2),hd'⟩).trans (h.differential n x _)

open CategoryTheory Limits

/-- Identical separated coordinates give an isomorphism of cochain complexes. -/
theorem SeparatedCoordinates.iso {Z : Fin l → Module.End V B} {lam : ℕ → V}
    {K L : CC} (hK : SeparatedCoordinates t Z lam K) (hL : SeparatedCoordinates t Z lam L) :
    Nonempty (K ≅ L) := by
  let e (n : ℤ) := (hK.equiv n).trans (hL.equiv n).symm
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n => (e n).toModuleIso) ?_⟩
  intro i j hij
  obtain rfl : j = i+1 := hij.symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change L.d i (i+1) (e i x) = e (i+1) (K.d i (i+1) x)
  apply (hL.equiv (i+1)).injective
  apply Subtype.ext
  funext b
  rw [hL.differential]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hK.differential]

/-- Coordinates for a finite exterior complex, with the coefficient operators
written in increasing order of the directions. -/
structure ExteriorCoordinates (Z : Fin l → Module.End V B) (K : CC) where
  equiv : ∀ n : ℤ, (K.X n) ≃ₗ[V] ({E : Finset (Fin l) // (E.card : ℤ) = n} → B)
  differential : ∀ (n : ℤ) (x : K.X n) (E : {E : Finset (Fin l) // (E.card : ℤ) = n+1}),
    equiv (n+1) (K.d n (n+1) x) E =
      ∑ i ∈ E.val, ((-1 : ℤ) ^ (E.val.filter (· < i)).card) • Z i
        (if h : ((E.val.erase i).card : ℤ) = n then equiv n x ⟨E.val.erase i,h⟩ else 0)

end Restricted

end Masullo.ADIII.IntegralTate
