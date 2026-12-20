module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.FiniteTests
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization

/-! Complete (III.4.2.3.6)–(III.4.2.3.7), pp. 317–318. Evaluation of the differential
of a single normalized divided monomial. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField Filter

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {l a : ℕ}

namespace DividedFaces

section Indices

private def merge (j : Fin a) (x : Fin (a+1) → NonzeroMultiIndex l) :
    Fin a → NonzeroMultiIndex l :=
  fun k ↦ if _ : k.val < j.val then x k.castSucc
    else if _ : k.val = j.val then
      ⟨(x j.castSucc).1 + (x j.succ).1, fun h ↦
        (x j.castSucc).2 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h i)).1)⟩
    else x k.succ

private def pairAt (j : Fin a) (x : Fin (a+1) → NonzeroMultiIndex l) (i : Fin l) :=
  ((x j.castSucc).1 i, (x j.succ).1 i)

private def pairs (u : NonzeroMultiIndex l) : Finset (Fin l → ℕ × ℕ) :=
  Fintype.piFinset fun i ↦ Finset.antidiagonal (u.1 i)

private def leftEnd (u : NonzeroMultiIndex l) (i : Fin l) := (0, u.1 i)
private def rightEnd (u : NonzeroMultiIndex l) (i : Fin l) := (u.1 i, 0)

private def interior (u : NonzeroMultiIndex l) :=
  ((pairs u).erase (leftEnd u)).erase (rightEnd u)

private theorem interior_iff (u : NonzeroMultiIndex l) (t : Fin l → ℕ × ℕ) :
    t ∈ interior u ↔ ((fun i ↦ (t i).1) + (fun i ↦ (t i).2) = u.1) ∧
      (fun i ↦ (t i).1) ≠ 0 ∧ (fun i ↦ (t i).2) ≠ 0 := by
  simp only [interior, Finset.mem_erase, pairs, Fintype.mem_piFinset, Finset.mem_antidiagonal]
  constructor
  · rintro ⟨hr, hl, h⟩
    refine ⟨funext h, fun e ↦ hl ?_, fun e ↦ hr ?_⟩
    · funext i
      have he : (t i).1 = 0 := congrFun e i
      exact Prod.ext he (by simpa only [he, zero_add, leftEnd] using h i)
    · funext i
      have he : (t i).2 = 0 := congrFun e i
      exact Prod.ext (by simpa only [he, add_zero, rightEnd] using h i) he
  · rintro ⟨h, hl, hr⟩
    exact ⟨fun e ↦ hr (e.symm ▸ (rfl : (fun i ↦ (rightEnd u i).2) = 0)),
      fun e ↦ hl (e.symm ▸ (rfl : (fun i ↦ (leftEnd u i).1) = 0)), congrFun h⟩

private def block (u : NonzeroMultiIndex l) (v : Fin l → ℕ) : NonzeroMultiIndex l :=
  if h : v = 0 then u else ⟨v, h⟩

private def separate (j : Fin a) (ν : Fin a → NonzeroMultiIndex l)
    (t : Fin l → ℕ × ℕ) : Fin (a+1) → NonzeroMultiIndex l :=
  Fin.insertNth (α := fun _ ↦ NonzeroMultiIndex l) j.castSucc (block (ν j) fun i ↦ (t i).1)
    (Function.update ν j (block (ν j) fun i ↦ (t i).2))

private theorem sep_middle (j : Fin a) (ν : Fin a → NonzeroMultiIndex l) {t : Fin l → ℕ × ℕ}
    (ht : t ∈ interior (ν j)) :
    pairAt j (separate j ν t) = t := by
  obtain ⟨_, hl, hr⟩ := (interior_iff _ _).mp ht
  have h : j.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
  funext i
  simp only [pairAt, separate, Fin.insertNth_apply_same, ← h, Fin.insertNth_apply_succAbove,
    Function.update_self, block]
  erw [dite_eq_right hl, dite_eq_right hr]

private theorem sep_other (j : Fin a) (ν : Fin a → NonzeroMultiIndex l) (t : Fin l → ℕ × ℕ)
    (k : Fin a) (hk : k ≠ j) : separate j ν t (j.castSucc.succAbove k) = ν k := by
  rw [separate, Fin.insertNth_apply_succAbove, Function.update_of_ne hk]

private theorem merge_other (j : Fin a) (x : Fin (a+1) → NonzeroMultiIndex l)
    (k : Fin a) (hk : k ≠ j) : merge j x k = x (j.castSucc.succAbove k) := by
  unfold merge
  by_cases h : k.val < j.val
  · rw [dite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ h]
  · erw [dite_eq_right h, dite_eq_right (mt Fin.ext hk), Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]

private theorem merge_middle (j : Fin a) (x : Fin (a+1) → NonzeroMultiIndex l) :
    (merge j x j).1 = (x j.castSucc).1 + (x j.succ).1 := by
  erw [merge, dite_eq_right (lt_irrefl _), dite_eq_left rfl]

private theorem merge_sep (j : Fin a) (ν : Fin a → NonzeroMultiIndex l) {t : Fin l → ℕ × ℕ}
    (ht : t ∈ interior (ν j)) : merge j (separate j ν t) = ν := by
  funext k
  by_cases hk : k = j
  · subst k
    apply Subtype.ext
    rw [merge_middle]
    change (fun i ↦ (pairAt j (separate j ν t) i).1) +
      (fun i ↦ (pairAt j (separate j ν t) i).2) = _
    rw [sep_middle j ν ht]
    exact ((interior_iff _ _).mp ht).1
  rw [merge_other j _ k hk, sep_other j ν t k hk]

private theorem sep_merge (j : Fin a) (x : Fin (a+1) → NonzeroMultiIndex l) :
    pairAt j x ∈ interior (merge j x j) ∧ separate j (merge j x) (pairAt j x) = x := by
  have h : pairAt j x ∈ interior (merge j x j) :=
    (interior_iff _ _).mpr ⟨(merge_middle _ _).symm, (x j.castSucc).2, (x j.succ).2⟩
  refine ⟨h, ?_⟩
  have he := sep_middle _ _ h
  funext k
  cases k using Fin.succAboveCases j.castSucc with
  | x => exact Subtype.ext (funext fun i ↦ congrArg Prod.fst (congrFun he i))
  | p k =>
    by_cases hk : k = j
    · subst k
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
      exact Subtype.ext (funext fun i ↦ congrArg Prod.snd (congrFun he i))
    rw [sep_other j _ _ k hk, merge_other j _ k hk]

end Indices

section Products

variable {W : Type} [CommRing W] [Algebra (𝓞 H) W] {I : Ideal W}
    (γ : RamifiedDividedPowers M I)

private def factor (v : Fin l → W) (u : Fin l → ℕ) : W :=
  ∏ i, γ.dpow (u i) (v i)

private theorem factor_zero (v : Fin l → W) (hv : ∀ i, v i ∈ I) :
    factor M γ v 0 = 1 := Finset.prod_eq_one fun i _ ↦ γ.dpow_zero (hv i)

private def coeff (t : Fin l → ℕ × ℕ) : 𝓞 H :=
  ∏ i, ramifiedAddCoeff M (t i).1 (t i).2

private theorem factor_sum (v w : Fin l → W) (hv : ∀ i, v i ∈ I)
    (hw : ∀ i, w i ∈ I) (u : NonzeroMultiIndex l) :
    factor M γ (v + w) u.1 =
      ∑ t ∈ pairs u, algebraMap (𝓞 H) W (coeff M t) *
        (factor M γ v (fun i ↦ (t i).1) * factor M γ w (fun i ↦ (t i).2)) := by
  unfold factor
  simp only [Pi.add_apply, γ.dpow_add (hv _) (hw _)]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [coeff, map_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]

private theorem coeff_left (u : NonzeroMultiIndex l) : coeff M (leftEnd u) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply mul_right_cancel₀ (scalarFactorial_ne_zero M (0 + u.1 i))
  change ramifiedAddCoeff M 0 (u.1 i) * _ = _
  rw [ramifiedAddCoeff_spec, Nat.choose_zero_right, Nat.cast_one, scalarFactorial_zero,
    one_mul, one_mul, one_mul, zero_add]

private theorem coeff_right (u : NonzeroMultiIndex l) : coeff M (rightEnd u) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply mul_right_cancel₀ (scalarFactorial_ne_zero M (u.1 i + 0))
  change ramifiedAddCoeff M (u.1 i) 0 * _ = _
  rw [ramifiedAddCoeff_spec, add_zero, Nat.choose_self, Nat.cast_one, scalarFactorial_zero,
    one_mul, mul_one]

private theorem split_factor (v w : Fin l → W) (hv : ∀ i, v i ∈ I)
    (hw : ∀ i, w i ∈ I) (u : NonzeroMultiIndex l) :
    factor M γ (v + w) u.1 =
      (∑ t ∈ interior u, algebraMap (𝓞 H) W (coeff M t) *
        (factor M γ v (fun i ↦ (t i).1) * factor M γ w (fun i ↦ (t i).2))) +
      factor M γ v u.1 + factor M γ w u.1 := by
  have hl : leftEnd u ∈ pairs u :=
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_antidiagonal.mpr (zero_add _)
  have hr : rightEnd u ∈ (pairs u).erase (leftEnd u) := by
    refine Finset.mem_erase.mpr ⟨fun h ↦ u.2 ?_, ?_⟩
    · exact funext fun i ↦ congrArg Prod.fst (congrFun h i)
    · exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_antidiagonal.mpr (add_zero _)
  rw [factor_sum M γ v w hv hw, ← Finset.sum_erase_add _ _ hl, ← Finset.sum_erase_add _ _ hr,
    coeff_left, coeff_right, map_one, one_mul, one_mul]
  change _ + (factor M γ v u.1 * factor M γ w 0) + (factor M γ v 0 * factor M γ w u.1) = _
  rw [factor_zero M γ v hv, factor_zero M γ w hw, one_mul, mul_one]
  rfl

variable (z : Fin (a+1) → Fin l → W) (ν : Fin a → NonzeroMultiIndex l)

/-- Omitting vertex i leaves the earlier edges in place, shifts the later
edges one place, and adds the two increments on either side of i. -/
private def omitVertex (i : Fin (a+2)) (k : Fin a) : Fin l → W :=
  if k.val + 1 < i.val then z k.castSucc else
    if i.val ≤ k.val then z k.succ else z k.castSucc + z k.succ

private def cut (h : ℕ) : W :=
  ∏ k, factor M γ (if k.val < h then z k.castSucc else z k.succ) (ν k).1

private def rest (j : Fin a) : W :=
  ∏ k ∈ Finset.univ.erase j, factor M γ (z (j.castSucc.succAbove k)) (ν k).1

private theorem cut_near (j : Fin a) (h : ℕ) (hl : j.val ≤ h) (hr : h ≤ j.val+1) :
    cut M γ z ν h = rest M γ z ν j *
      factor M γ (if j.val < h then z j.castSucc else z j.succ) (ν j).1 := by
  rw [cut, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hne := (Finset.mem_erase.mp hk).1
  rcases lt_or_gt_of_ne hne with hkj | hjk
  · rw [Fin.succAbove_of_castSucc_lt _ _ hkj, ite_eq_left (Nat.lt_of_lt_of_le hkj hl)]
  · rw [Fin.succAbove_of_le_castSucc _ _ hjk.le, ite_eq_right (not_lt.mpr (hr.trans hjk))]

private theorem omit_middle (j : Fin a) :
    (∏ k, factor M γ (omitVertex z j.castSucc.succ k) (ν k).1) =
      rest M γ z ν j * factor M γ (z j.castSucc + z j.succ) (ν j).1 := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    have hne := (Finset.mem_erase.mp hk).1
    unfold omitVertex
    simp only [Fin.val_succ, Fin.val_castSucc]
    rcases lt_or_gt_of_ne hne with hkj | hjk
    · rw [Fin.succAbove_of_castSucc_lt _ _ hkj, ite_eq_left (Nat.succ_lt_succ hkj)]
    · rw [Fin.succAbove_of_le_castSucc _ _ hjk.le, ite_eq_right (not_lt.mpr (Nat.succ_le_succ hjk.le)),
        ite_eq_left (show j.val+1 ≤ k.val from hjk)]
  · simp only [omitVertex, Fin.val_succ, Fin.val_castSucc, lt_self_iff_false, ↓reduceIte,
      Nat.not_succ_le_self]

private theorem weight_sep (j : Fin a) {t : Fin l → ℕ × ℕ} (ht : t ∈ interior (ν j)) :
    (∏ k, factor M γ (z k) (separate j ν t k).1) =
      rest M γ z ν j * (factor M γ (z j.castSucc) (fun i ↦ (t i).1) *
        factor M γ (z j.succ) (fun i ↦ (t i).2)) := by
  have he := sep_middle j ν ht
  have hl : (separate j ν t j.castSucc).1 = fun i ↦ (t i).1 :=
    funext fun i ↦ congrArg Prod.fst (congrFun he i)
  have hr : (separate j ν t j.succ).1 = fun i ↦ (t i).2 :=
    funext fun i ↦ congrArg Prod.snd (congrFun he i)
  rw [Fin.prod_univ_succAbove _ j.castSucc, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    hl, Fin.succAbove_of_le_castSucc _ _ le_rfl, hr, mul_left_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [sep_other j ν t k (Finset.mem_erase.mp hk).1]

end Products

section Evaluation

variable {W : Type} [CommRing W] [Algebra (𝓞 H) W] {I : Ideal W}
    (γ : RamifiedDividedPowers M I)
    (z : Fin (a+1) → Fin l → W) (ν : Fin a → NonzeroMultiIndex l)
    {N L : Type*} [AddCommGroup N] [Module (𝓞 H) N] [AddCommGroup L] [Module W L]
    [Module (𝓞 H) L] [IsScalarTower (𝓞 H) W L]
    (P : N →ₗ[𝓞 H] L) (u : (Fin a → NonzeroMultiIndex l) → N)

private def term (x : Fin (a+1) → NonzeroMultiIndex l) (v : N) : L :=
  (∏ k, factor M γ (z k) (x k).1) • P v

private theorem middle_sum (hu : ∀ w, w ≠ ν → u w = 0) (j : Fin a) :
    ∀ᶠ s : Finset (Fin (a+1) → NonzeroMultiIndex l) in atTop,
    (∑ t ∈ interior (ν j), (rest M γ z ν j * (algebraMap (𝓞 H) W (coeff M t) *
      (factor M γ (z j.castSucc) (fun i ↦ (t i).1) *
        factor M γ (z j.succ) (fun i ↦ (t i).2)))) • P (u ν)) =
    ∑ x ∈ s, term M γ z P x (coeff M (pairAt j x) • u (merge j x)) := by
  classical
  refine (eventually_ge_atTop ((interior (ν j)).image (separate j ν))).mono fun s hs ↦ ?_
  apply Finset.sum_of_injOn (separate j ν)
  · intro t ht w hw h
    exact (sep_middle j ν ht).symm.trans ((congrArg (pairAt j) h).trans (sep_middle j ν hw))
  · exact fun t ht ↦ hs (Finset.mem_image_of_mem _ ht)
  · intro x _ hx
    have hn : merge j x ≠ ν := by
      intro h
      obtain ⟨ht, he⟩ := sep_merge j x
      rw [h] at ht he
      exact hx ⟨_, ht, he⟩
    rw [term, hu _ hn, smul_zero, map_zero, smul_zero]
  · intro t ht
    rw [term, merge_sep j ν ht, sep_middle j ν ht, weight_sep M γ z ν j ht,
      map_smul, ← IsScalarTower.algebraMap_smul W (coeff M t), ← mul_smul, mul_assoc, mul_comm _ (algebraMap _ _ _)]

private theorem middle (hu : ∀ w, w ≠ ν → u w = 0) (hz : ∀ j i, z j i ∈ I) (j : Fin a) :
    ∀ᶠ s : Finset (Fin (a+1) → NonzeroMultiIndex l) in atTop,
    (∏ k, factor M γ (omitVertex z j.castSucc.succ k) (ν k).1) • P (u ν) =
      (∑ x ∈ s, term M γ z P x (coeff M (pairAt j x) • u (merge j x))) +
        cut M γ z ν (j.val+1) • P (u ν) + cut M γ z ν j.val • P (u ν) := by
  refine (middle_sum M γ z ν P u hu j).mono fun s hs ↦ ?_
  rw [omit_middle, split_factor M γ _ _ (hz _) (hz _), mul_add, mul_add,
    Finset.mul_sum, add_smul, add_smul, Finset.sum_smul, hs,
    cut_near M γ z ν j j.val le_rfl (Nat.le_succ _), ite_eq_right (lt_irrefl _),
    cut_near M γ z ν j (j.val+1) (Nat.le_succ _) le_rfl, ite_eq_left (Nat.lt_succ_self _)]

variable (d : (Fin l → ℕ) → N →ₗ[𝓞 H] N)

private theorem first_sum (hu : ∀ w, w ≠ ν → u w = 0) (q : Finset (Fin l → ℕ))
    (hq : ∀ t ∉ q, factor M γ (z 0) t • P (d t (u ν)) = 0) :
    ∀ᶠ s : Finset (Fin (a+1) → NonzeroMultiIndex l) in atTop,
    cut M γ z ν 0 • (∑ t ∈ q.erase 0, factor M γ (z 0) t • P (d t (u ν))) =
      ∑ x ∈ s, term M γ z P x (d (x 0).1 (u (Fin.tail x))) := by
  classical
  let Q := q.erase 0
  let f (t : Q) : Fin (a+1) → NonzeroMultiIndex l :=
    Fin.cons (α := fun _ ↦ NonzeroMultiIndex l) ⟨t.val, (Finset.mem_erase.mp t.property).1⟩ ν
  have hf (t : Q) : (f t 0).1 = t.val := rfl
  have ht (t : Q) : Fin.tail (f t) = ν := Fin.tail_cons _ _
  have he (x : Fin (a+1) → NonzeroMultiIndex l) :
      term M γ z P x (d (x 0).1 (u (Fin.tail x))) =
        cut M γ z (Fin.tail x) 0 • (factor M γ (z 0) (x 0).1 • P (d (x 0).1 (u (Fin.tail x)))) := by
    rw [term, Fin.prod_univ_succ, mul_comm, mul_smul]
    simp only [cut, Nat.not_lt_zero, ↓reduceIte, Fin.tail]
  refine (eventually_ge_atTop (Q.attach.image f)).mono fun s hs ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_attach]
  apply Finset.sum_of_injOn f
  · intro t _ w _ h
    exact Subtype.ext ((hf t).symm.trans ((congrArg (fun x ↦ (x 0).1) h).trans (hf w)))
  · exact fun t ht ↦ hs (Finset.mem_image_of_mem _ ht)
  · intro x _ hx
    rw [he]
    by_cases h : Fin.tail x = ν
    · have hq' : (x 0).1 ∉ q := by
        intro hmem
        let t : Q := ⟨(x 0).1, Finset.mem_erase.mpr ⟨(x 0).2, hmem⟩⟩
        apply hx
        refine ⟨t, Finset.mem_attach _ _, ?_⟩
        exact (congrArg (Fin.cons (α := fun _ ↦ NonzeroMultiIndex l) (x 0)) h.symm).trans
          (Fin.cons_self_tail x)
      rw [h, hq _ hq', smul_zero]
    rw [hu _ h, map_zero, map_zero, smul_zero, smul_zero]
  · intro t _
    rw [he, ht, hf]

private theorem first (hu : ∀ w, w ≠ ν → u w = 0) (hz : ∀ j i, z j i ∈ I)
    (hd : d 0 = LinearMap.id) (b : L)
    (hb : ∃ q : Finset (Fin l → ℕ), (∀ t ∉ q, factor M γ (z 0) t • P (d t (u ν)) = 0) ∧
      b = ∑ t ∈ q, factor M γ (z 0) t • P (d t (u ν))) :
    ∀ᶠ s : Finset (Fin (a+1) → NonzeroMultiIndex l) in atTop,
    (∏ k, factor M γ (omitVertex z 0 k) (ν k).1) • b =
      (∑ x ∈ s, term M γ z P x (d (x 0).1 (u (Fin.tail x)))) + cut M γ z ν 0 • P (u ν) := by
  classical
  obtain ⟨q, hq, rfl⟩ := hb
  let Q := insert 0 q
  have he := Finset.sum_subset (Finset.subset_insert 0 q) (fun t _ ht ↦ hq t ht)
  have hQ : ∀ t ∉ Q, factor M γ (z 0) t • P (d t (u ν)) = 0 :=
    fun t h ↦ hq t (fun ht ↦ h (Finset.mem_insert_of_mem ht))
  refine (first_sum M γ z ν P u d hu Q hQ).mono fun s hs ↦ ?_
  have hc : (∏ k, factor M γ (omitVertex z 0 k) (ν k).1) = cut M γ z ν 0 := by
    simp only [cut, omitVertex, Fin.val_zero, Nat.not_lt_zero, zero_le, ↓reduceIte]
  rw [hc, he, ← Finset.sum_erase_add _ _ (Finset.mem_insert_self 0 q), smul_add, hs,
    factor_zero M γ _ (hz _), hd, LinearMap.id_apply, one_smul]

end Evaluation

section Cancellation

variable {L : Type*} [AddCommGroup L]

private theorem cancel_ends (v : Fin (a+2) → L) (w : L) (m : Fin a → L) (b : ℕ → L)
    (h0 : v 0 = w + b 0)
    (hm : ∀ j : Fin a, v j.castSucc.succ = m j + b (j.val+1) + b j.val)
    (hl : v (Fin.last (a+1)) = b a) :
    ∑ i : Fin (a+2), (-1 : ℤ) ^ i.val • v i =
      w + ∑ j : Fin a, (-1 : ℤ) ^ (j.val+1) • m j := by
  have eq := (Fin.sum_univ_succ (fun i : Fin (a+1) ↦ (-1 : ℤ) ^ i.val • b i.val)).symm.trans
    (Fin.sum_univ_castSucc _)
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc, pow_zero, one_smul,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at eq
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, h0, hl]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc, pow_zero, one_smul, hm,
    smul_add, pow_succ, mul_neg_one, neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr eq)
  abel

end Cancellation

section Formula

variable {W : Type} [CommRing W] [Algebra (𝓞 H) W] {I : Ideal W}
    (γ : RamifiedDividedPowers M I)
    (z : Fin (a+1) → Fin l → W) (ν : Fin a → NonzeroMultiIndex l)
    {N L : Type*} [AddCommGroup N] [Module (𝓞 H) N] [AddCommGroup L] [Module W L]
    [Module (𝓞 H) L] [IsScalarTower (𝓞 H) W L]
    (P : N →ₗ[𝓞 H] L) {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Module R N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (d : RamifiedConnectionOperators M t N) (u : dividedDiffCochains M N l a)

private theorem sum_formula (s : Finset (Fin (a+1) → NonzeroMultiIndex l)) :
    let c := dividedDiffCochainsCoeff M u
    (∑ x ∈ s, term M γ z P x (d.op (x 0).1 (c (Fin.tail x)))) +
      (∑ j : Fin a, (-1 : ℤ) ^ (j.val+1) •
        ∑ x ∈ s, term M γ z P x (coeff M (pairAt j x) • c (merge j x))) =
      ∑ x ∈ s, term M γ z P x (dividedDiffCochainsCoeff M (dividedDiffDifferential M d a u) x) := by
  intro c
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := s), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [dividedDiffDifferential_coeff, term, term, map_add, map_sum, smul_add, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, smul_comm]
  rfl

/-- Paper: Complete (III.4.2.3.6)–(III.4.2.3.7), pp. 317–318. If the input is supported
at one tuple, the first face transports its coefficient and the other faces pull back
the increments by omission. Their alternating sum evaluates the normalized differential. -/
private theorem alternating (hu : ∀ w, w ≠ ν → dividedDiffCochainsCoeff M u w = 0)
    (hz : ∀ j i, z j i ∈ I) (b y : L)
    (hb :
      let term₀ := fun t : Fin l → ℕ ↦ (∏ i, γ.dpow (t i) (z 0 i)) •
        P (d.op t (dividedDiffCochainsCoeff M u ν))
      ∃ q : Finset (Fin l → ℕ), (∀ t ∉ q, term₀ t = 0) ∧ b = ∑ t ∈ q, term₀ t)
    (hy :
      let term₁ := fun x : Fin (a+1) → NonzeroMultiIndex l ↦
        (∏ j, ∏ i, γ.dpow ((x j).1 i) (z j i)) •
          P (dividedDiffCochainsCoeff M (dividedDiffDifferential M d a u) x)
      ∃ q : Finset (Fin (a+1) → NonzeroMultiIndex l), (∀ x ∉ q, term₁ x = 0) ∧
        y = ∑ x ∈ q, term₁ x) :
    (∑ i : Fin (a+2), (-1 : ℤ) ^ i.val •
      ((∏ k, ∏ m, γ.dpow ((ν k).1 m) (omitVertex z i k m)) •
        (if i = 0 then b else P (dividedDiffCochainsCoeff M u ν)))) = y := by
  classical
  let c := dividedDiffCochainsCoeff M u
  have h0 := first M γ z ν P c d.op hu hz d.op_zero b hb
  have hm := eventually_all.mpr (middle M γ z ν P c hu hz)
  obtain ⟨q, hq, hy⟩ := hy
  obtain ⟨s, ⟨hs, ht⟩, hqs⟩ := ((h0.and hm).and (eventually_ge_atTop q)).exists
  refine Eq.trans ?_ ((sum_formula M γ z P d u s).trans
    ((Finset.sum_subset (show q ⊆ s from hqs) (fun x _ hx ↦ hq x hx)).symm.trans hy.symm))
  apply cancel_ends _ _ _ (fun j ↦ cut M γ z ν j • P (c ν))
  · rw [ite_eq_left rfl]
    exact hs
  · intro j
    rw [ite_eq_right (Fin.succ_ne_zero _)]
    exact ht j
  · have hn : Fin.last (a+1) ≠ 0 := fun e ↦ Nat.succ_ne_zero a (congrArg Fin.val e)
    rw [ite_eq_right hn]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    unfold omitVertex
    rw [Fin.val_last, ite_eq_left (Nat.succ_lt_succ k.isLt)]
    exact congrArg (fun v ↦ factor M γ v (ν k).1) (ite_eq_left k.isLt).symm

end Formula

section Simplicial

open CategoryTheory Opposite AlgebraicGeometry
open scoped Simplicial

variable {X : Over (specB H)} (C : RamifiedCrisCrystal M X)
    (D : SimplexCategory ⥤ (RamifiedCrisObj M X)ᵒᵖ)

local notation "T" => fun (n : ℕ) ↦ Opposite.unop (CategoryTheory.Functor.obj D ⦋n⦌)
local notation "vtx" => fun (n : ℕ) (i : Fin (n+1)) ↦
  CategoryTheory.Functor.map D (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
local notation "res" => ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := 𝓞 H))))

private theorem pull_dpow {S T' : RamifiedCrisObj M X} (f : S ⟶ T')
    (n : ℕ) (x : Γ(T'.T.left, ⊤)) (hx : x ∈ RingHom.ker (T'.i.app ⊤).hom) :
    letI : Algebra (𝓞 H) Γ(T'.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    letI : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    f.t.left.appTop ((T'.dpow ⊤).dpow n x) = (S.dpow ⊤).dpow n (f.t.left.appTop x) := by
    let : Algebra (𝓞 H) Γ(T'.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    have h (y : Γ(T'.T.left, ⊤)) : overSpecBAlgHom f.t ⊤ y = f.t.left.appTop y :=
      DFunLike.congr_fun (overSpecBAlgHom_toRingHom f.t ⊤) y
    exact (h _).symm.trans (((f.dp_compat ⊤).2 n x hx).trans
      (congrArg ((S.dpow ⊤).dpow n) (h _)))

private theorem pull_vertex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m+1))
    (x : C.sheaf.obj.obj (op (T 0))) :
    C.sheaf.obj.map (D.map f) (C.sheaf.obj.map (vtx m i) x) =
      C.sheaf.obj.map (vtx n (f.toOrderHom i)) x := by
  exact ConcreteCategory.congr_hom ((C.sheaf.obj.map_comp _ _).symm.trans
    (congrArg C.sheaf.obj.map (D.map_comp _ _).symm)) x

private def edge (a : ℕ) : ⦋1⦌ ⟶ ⦋a+1⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ h⟩

variable (z : (n : ℕ) → Fin n → Fin l → Γ((D.obj ⦋n⦌).unop.T.left, ⊤))

/-- A divided expansion restricts along any edge to the expansion for its endpoints. -/
theorem pull_transport (hz : ∀ n k i, z n k i ∈ RingHom.ker ((T n).i.app ⊤).hom)
    (ι : ⦋1⦌ ⟶ ⦋a+1⦌) (w : Fin l → Γ((T (a+1)).T.left, ⊤))
    (he : ∀ i, (D.map ι).unop.t.left.appTop (z 1 0 i) = w i)
    (x : C.sheaf.obj.obj (op (T 0)))
    (u : (Fin l → ℕ) → C.sheaf.obj.obj (op (T 0)))
    (h : letI := C.modStruct (T 1)
      letI : Algebra (𝓞 H) Γ((T 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      let term := fun ν : Fin l → ℕ ↦ (∏ i, ((T 1).dpow ⊤).dpow (ν i) (z 1 0 i)) •
        C.sheaf.obj.map (vtx 1 0) (u ν)
      ∃ q : Finset (Fin l → ℕ), (∀ ν ∉ q, term ν = 0) ∧
        C.sheaf.obj.map (vtx 1 1) x = ∑ ν ∈ q, term ν) :
    letI := C.modStruct (T (a+1))
    letI : Algebra (𝓞 H) Γ((T (a+1)).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let term := fun ν : Fin l → ℕ ↦ (∏ i, ((T (a+1)).dpow ⊤).dpow (ν i) (w i)) •
      C.sheaf.obj.map (vtx (a+1) (ι.toOrderHom 0)) (u ν)
    ∃ q : Finset (Fin l → ℕ), (∀ ν ∉ q, term ν = 0) ∧
      C.sheaf.obj.map (vtx (a+1) (ι.toOrderHom 1)) x = ∑ ν ∈ q, term ν := by
  obtain ⟨q, hq, hx⟩ := h
  let := C.modStruct (T 1)
  let := C.modStruct (T (a+1))
  let : Algebra (𝓞 H) Γ((T 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let : Algebra (𝓞 H) Γ((T (a+1)).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let f := (D.map ι).unop
  have hh (ν : Fin l → ℕ) :
      C.sheaf.obj.map (D.map ι) ((∏ i, ((T 1).dpow ⊤).dpow (ν i) (z 1 0 i)) •
        C.sheaf.obj.map (vtx 1 0) (u ν)) =
        (∏ i, ((T (a+1)).dpow ⊤).dpow (ν i) (w i)) •
          C.sheaf.obj.map (vtx (a+1) (ι.toOrderHom 0)) (u ν) := by
    erw [C.map_smul f, map_prod, pull_vertex]
    simp only [pull_dpow M f _ _ (hz _ _ _)]
    simp only [f, he]
  refine ⟨q, fun ν hν ↦ (hh ν).symm.trans ?_, ?_⟩
  · exact (congrArg (C.sheaf.obj.map (D.map ι)) (hq ν hν)).trans (map_zero _)
  · have hh' := congrArg (C.sheaf.obj.map (D.map ι)) hx
    rw [pull_vertex, map_sum] at hh'
    exact hh'.trans (Finset.sum_congr rfl fun ν _ ↦ hh ν)

private theorem omitVertex_sub {W : Type} [CommRing W] (v : Fin (a+2) → Fin l → W)
    (i : Fin (a+2)) (k : Fin a) (j : Fin l) :
    v (i.succAbove k.succ) j - v (i.succAbove k.castSucc) j =
      omitVertex (fun p m ↦ v p.succ m - v p.castSucc m) i k j := by
  unfold omitVertex
  split
  next h =>
    rw [Fin.succAbove_of_castSucc_lt _ _ h,
      Fin.succAbove_of_castSucc_lt _ _ (show k.val < i.val by omega), Fin.castSucc_succ]
  next h =>
    split
    next h' =>
      rw [Fin.succAbove_of_le_castSucc _ _ (show i.val ≤ k.val+1 by omega),
        Fin.succAbove_of_le_castSucc _ _ h']
      rfl
    next h' =>
      rw [Fin.succAbove_of_le_castSucc _ _ (show i.val ≤ k.val+1 by omega),
        Fin.succAbove_of_castSucc_lt _ _ (show k.val < i.val by omega), Pi.add_apply]
      simp only [Fin.castSucc_succ]
      abel

private theorem pull_term (hz : ∀ n k i, z n k i ∈ RingHom.ker ((T n).i.app ⊤).hom)
    (i : Fin (a+2)) (hi : ∀ k m, (D.map (SimplexCategory.δ i)).unop.t.left.appTop (z a k m) =
      omitVertex (z (a+1)) i k m)
    (ν : Fin a → NonzeroMultiIndex l) (x : C.sheaf.obj.obj (op (T 0))) :
    letI := C.modStruct (T a)
    letI := C.modStruct (T (a+1))
    letI : Algebra (𝓞 H) Γ((T a).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    letI : Algebra (𝓞 H) Γ((T (a+1)).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    C.sheaf.obj.map (D.map (SimplexCategory.δ i)) ((∏ k, ∏ m,
      ((T a).dpow ⊤).dpow ((ν k).1 m) (z a k m)) • C.sheaf.obj.map (vtx a 0) x) =
      (∏ k, ∏ m, ((T (a+1)).dpow ⊤).dpow ((ν k).1 m) (omitVertex (z (a+1)) i k m)) •
        (if i = 0 then C.sheaf.obj.map (vtx (a+1) 1) x else
          C.sheaf.obj.map (vtx (a+1) 0) x) := by
  let f := (D.map (SimplexCategory.δ i)).unop
  erw [C.map_smul f, map_prod, pull_vertex]
  simp only [map_prod, pull_dpow M f _ _ (hz _ _ _)]
  simp only [f, hi]
  by_cases h : i = 0
  · subst i
    rw [ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h]
    have h0 : (SimplexCategory.δ i).toOrderHom 0 = 0 :=
      Fin.succAbove_of_castSucc_lt i 0 (Fin.pos_of_ne_zero h)
    rw [h0]

variable {N : Type 1} [AddCommGroup N] [Module (𝓞 H) N]
    (p : N →ₗ[𝓞 H] (ModuleCat.restrictScalars
      (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom).obj (C.sheaf.obj.obj (D.obj ⦋0⦌)))
    (u : dividedDiffCochains M N l a) (ν : Fin a → NonzeroMultiIndex l)

private theorem singleton_expansion (hu : ∀ w, w ≠ ν → dividedDiffCochainsCoeff M u w = 0)
    (x : C.sheaf.obj.obj (op (T a)))
    (hx : HasDividedExpansion M C (T a) (z a)
      (fun v ↦ C.sheaf.obj.map (vtx a 0) (p v)) u x) :
    letI := C.modStruct (T a)
    letI : Algebra (𝓞 H) Γ((T a).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    x = (∏ k, ∏ i, ((T a).dpow ⊤).dpow ((ν k).1 i) (z a k i)) •
      C.sheaf.obj.map (vtx a 0) (p (dividedDiffCochainsCoeff M u ν)) := by
  obtain ⟨s, hs, hx⟩ := hx
  refine hx.trans (Finset.sum_eq_single ν ?_ fun h ↦ hs _ h)
  intro w _ hw
  let := C.modStruct (T a)
  simp only [hu _ hw, map_zero]
  erw [map_zero (C.sheaf.obj.map (vtx a 0)).hom, smul_zero]

variable {R : Type} [CommRing R] [Algebra (𝓞 H) R] [Module R N] [IsScalarTower (𝓞 H) R N]
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} {t : LocalFrameTaylor f}
    (d : RamifiedConnectionOperators M t N)

/-- Paper: Complete III.4.2.3.3, p. 317. Pull the Taylor expansion on the first
edge and the divided monomials on all the other edges to a common simplex. -/
theorem cofaces (hz : ∀ n k i, z n k i ∈ RingHom.ker ((T n).i.app ⊤).hom)
    (v : ∀ n, Fin (n+1) → Fin l → Γ((T n).T.left, ⊤))
    (hv : ∀ {m n} (g : ⦋m⦌ ⟶ ⦋n⦌) k i, (D.map g).unop.t.left.appTop (v m k i) =
      v n (g.toOrderHom k) i)
    (hd : ∀ n k i, z n k i = v n k.succ i - v n k.castSucc i)
    (h : ∀ x : N, letI := C.modStruct (T 1)
      letI : Algebra (𝓞 H) Γ((T 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      let term := fun μ : Fin l → ℕ ↦ (∏ i, ((T 1).dpow ⊤).dpow (μ i) (z 1 0 i)) •
        C.sheaf.obj.map (vtx 1 0) (p (d.op μ x))
      ∃ q : Finset (Fin l → ℕ), (∀ μ ∉ q, term μ = 0) ∧
        C.sheaf.obj.map (vtx 1 1) (p x) = ∑ μ ∈ q, term μ)
    (hu : ∀ w, w ≠ ν → dividedDiffCochainsCoeff M u w = 0)
    (x : C.sheaf.obj.obj (op (T a))) (y : C.sheaf.obj.obj (op (T (a+1))))
    (hx : HasDividedExpansion M C (T a) (z a)
      (fun w ↦ C.sheaf.obj.map (vtx a 0) (p w)) u x)
    (hy : HasDividedExpansion M C (T (a+1)) (z (a+1))
      (fun w ↦ C.sheaf.obj.map (vtx (a+1) 0) (p w)) (dividedDiffDifferential M d a u) y) :
    cosimplicialCofaceSum (D ⋙ C.sheaf.obj) a x = y := by
  have he (i) : (D.map (edge a)).unop.t.left.appTop (z 1 0 i) = z (a+1) 0 i := by
    rw [hd, hd, map_sub, hv, hv]
    rfl
  have hi (i : Fin (a+2)) (k : Fin a) (m) :
      (D.map (SimplexCategory.δ i)).unop.t.left.appTop (z a k m) =
        omitVertex (z (a+1)) i k m := by
    rw [hd, map_sub, hv, hv, show z (a+1) = _ from funext fun k ↦ funext (hd (a+1) k)]
    exact omitVertex_sub (v (a+1)) i k m
  let S := T (a+1)
  let L := C.sheaf.obj.obj (op S)
  let : Algebra (𝓞 H) Γ(S.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let : Algebra (ULift.{1} (𝓞 H)) Γ(S.T.left, ⊤) :=
    ((overSpecBAlgMap ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  let := C.modStruct S
  let : Module (𝓞 H) L := Module.compHom L (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
  have : IsScalarTower (𝓞 H) Γ(S.T.left, ⊤) L :=
    ⟨fun b w y ↦ (C.scalarTower S).smul_assoc (ULift.up.{1} b) w y⟩
  let P : N →ₗ[𝓞 H] L := ((res).map (C.sheaf.obj.map (vtx (a+1) 0))).hom.comp p
  let m := dividedDiffCochainsCoeff M u ν
  have hb := pull_transport M C D z hz (edge a) (z (a+1) 0) he (p m) (fun t ↦ p (d.op t m)) (h m)
  refine Eq.trans ?_ (alternating M (S.dpow ⊤) (z (a+1)) ν P d u hu (hz _) _ y hb hy)
  rw [cosimplicialCofaceSum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, singleton_expansion M C D z p u ν hu x hx]
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (pull_term M C D z hz i (hi i) ν (p m))

end Simplicial

end DividedFaces

end Masullo.ADIII
