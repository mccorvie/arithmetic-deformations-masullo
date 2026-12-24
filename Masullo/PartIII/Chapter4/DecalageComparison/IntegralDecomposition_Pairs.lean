module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Exterior

/-! Complete Theorem III.4.5.2.1, p. 347. Coordinates of the shifted scalar cones.
In a fixed multiplicity block an exterior generator of positive index has
relative degree -1. The shift adds twice the sum of all multiplicities. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

open CategoryTheory Limits CochainComplex

section Slots

variable {V B : Type 1} [CommRing V] [AddCommGroup B] [Module V B] {l : ℕ}
local notation "CC" => CochainComplex (ModuleCat V) ℤ
local notation "Idx" => (Fin l × ℕ)
local notation "Ext" => Finset Idx
local notation "Rows" => (Ext → B)
local notation "Mult" => (Idx →₀ ℕ)

private def wt (E : Ext) : ℤ :=
  (E.card : ℤ) - 2 * ((E.filter fun j => j.2 ≠ 0).card : ℤ)

private def valid (s : Ext) (n : ℤ) (E : Ext) : Prop :=
  wt E = n ∧ ∀ i ∈ E, i.2 = 0 ∨ ∃ j ∈ s, tateNext j = i

private theorem next_injective : Function.Injective (@tateNext l) := by
  intro i j h
  simpa only [tateNext, Prod.mk.injEq, Nat.add_right_cancel_iff, Prod.ext_iff] using h

private theorem next_pos (i : Idx) : (tateNext i).2 ≠ 0 := Nat.succ_ne_zero _

private theorem wt_next {E : Ext} {j : Idx} (hj : tateNext j ∉ E) :
    wt (insert (tateNext j) E) = wt E - 1 := by
  rw [wt, wt, Finset.card_insert_of_notMem hj, Finset.filter_insert, ite_eq_left (next_pos j),
    Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).1)]
  omega

private theorem valid_missing {s E : Ext} {j : Idx} {n : ℤ} (hj : j ∉ s) (he : valid s n E) :
    tateNext j ∉ E := by
  intro h
  obtain ⟨i, hi, e⟩ := (he.2 _ h).resolve_left (next_pos j)
  exact hj (next_injective e ▸ hi)

private theorem valid_of_missing {s E : Ext} {j : Idx} {n : ℤ} (hj : tateNext j ∉ E) :
    valid (insert j s) n E ↔ valid s n E := by
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · rcases h i hi with h₀ | ⟨k,hk,rfl⟩
    · exact Or.inl h₀
    rcases Finset.mem_insert.mp hk with rfl | hmem
    · exact (hj hi).elim
    exact Or.inr ⟨k,hmem,rfl⟩
  · rcases h i hi with h₀ | ⟨k,hk,rfl⟩
    · exact Or.inl h₀
    exact Or.inr ⟨k,Finset.mem_insert_of_mem hk,rfl⟩

private theorem valid_insert {s E : Ext} {j : Idx} {n : ℤ} (hj : tateNext j ∉ E) :
    valid (insert j s) n (insert (tateNext j) E) ↔ valid s (n+1) E := by
  rw [← valid_of_missing hj, valid, valid, wt_next hj, sub_eq_iff_eq_add]
  refine and_congr_right fun _ => ⟨fun h _ hi => h _ (Finset.mem_insert_of_mem hi), ?_⟩
  intro h i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact Or.inr ⟨j,Finset.mem_insert_self _ _,rfl⟩
  · exact h _ hi

private def diff (Z : Fin l → Module.End V B) (lam : ℕ → V) (s : Ext) (f : Rows) (E : Ext) : B :=
  (∑ i ∈ E, if i.2 = 0 then tateSign E i • Z i.1 (f (E.erase i)) else 0) +
    ∑ i ∈ s, if tateNext i ∈ E then 0 else
      (-lam i.2) • (tateSign E (tateNext i) • f (insert (tateNext i) E))

private structure Slots (Z : Fin l → Module.End V B) (lam : ℕ → V) (s : Ext) (K : CC) where
  coeff : ∀ n : ℤ, K.X n →ₗ[V] Rows
  support : ∀ n x E, ¬valid s n E → coeff n x E = 0
  inj : ∀ n, Function.Injective (coeff n)
  onto : ∀ n (f : Rows), (∀ E, ¬valid s n E → f E = 0) → ∃ x, coeff n x = f
  differential : ∀ n x E, valid s (n+1) E →
    coeff (n+1) (K.d n (n+1) x) E = diff Z lam s (coeff n x) E

private def baseSet (F : Finset (Fin l)) : Ext := F.image (fun i => (i,0))

private theorem baseSet_fst (F : Finset (Fin l)) : (baseSet F).image Prod.fst = F := by
  rw [baseSet, Finset.image_image]; exact Finset.image_id

private theorem baseSet_iff {n : ℤ} {E : Ext} :
    valid ∅ n E ↔ (E.image Prod.fst).card = n ∧ baseSet (E.image Prod.fst) = E := by
  have hbase (F : Finset (Fin l)) : valid ∅ F.card (baseSet F) := by
    have hz (j : Idx) (hj : j ∈ baseSet F) : j.2 = 0 := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      rfl
    refine ⟨?_, fun j hj => Or.inl (hz j hj)⟩
    rw [wt, Finset.filter_eq_empty_iff.mpr (fun j hj h => h (hz j hj)),
      Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, baseSet,
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  constructor
  · intro h
    have he : baseSet (E.image Prod.fst) = E := by
      rw [baseSet, Finset.image_image, Finset.image_congr (g := id) (fun j hj => ?_), Finset.image_id]
      refine Prod.ext rfl ?_
      exact (Or.resolve_right (h.2 j hj) (fun ⟨_,hh,_⟩ => Finset.notMem_empty _ hh)).symm
    exact ⟨(hbase _).1.symm.trans ((congrArg wt he).trans h.1),he⟩
  · rintro ⟨hn,he⟩
    rw [← hn]
    exact (congrArg (valid ∅ ((E.image Prod.fst).card : ℤ)) he).mp (hbase _)

private theorem valid_baseSet (F : Finset (Fin l)) :
    valid ∅ F.card (baseSet F) := by
  rw [baseSet_iff, baseSet_fst]
  exact ⟨rfl,rfl⟩

private theorem baseSign (F : Finset (Fin l)) (i : Fin l) :
    tateSign (baseSet F) (i,0) = (-1 : ℤ) ^ (F.filter (· < i)).card := by
  rw [tateSign, baseSet, Finset.filter_image,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp only [lt_self_iff_false, and_false, or_false]

private theorem emptySlots (Z : Fin l → Module.End V B) (lam : ℕ → V) (K : CC)
    (e : ExteriorCoordinates Z K) : Nonempty (Slots Z lam ∅ K) := by
  classical
  let c (n : ℤ) : K.X n →ₗ[V] Rows := {
    toFun x E := if h : valid ∅ n E then
      e.equiv n x ⟨_,(baseSet_iff.mp h).1⟩ else 0
    map_add' x y := by
      funext E
      simp only [map_add, Pi.add_apply]
      split_ifs <;> simp only [add_zero]
    map_smul' a x := by
      funext E
      simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
      split_ifs <;> simp only [smul_zero] }
  have hc (n : ℤ) (x : K.X n) (F : Finset (Fin l)) (hF : (F.card : ℤ) = n) :
      c n x (baseSet F) = e.equiv n x ⟨F,hF⟩ := by
    have he : valid ∅ n (baseSet F) := hF ▸ valid_baseSet F
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left he]
    exact congrArg (e.equiv n x) (Subtype.ext (baseSet_fst F))
  refine ⟨⟨c, fun n x E h => dite_eq_right h, fun n x y h => ?_, fun n f hf => ?_, ?_⟩⟩
  · apply (e.equiv n).injective
    funext F
    rw [← hc n x F.val F.property, ← hc n y F.val F.property, h]
  · obtain ⟨x,hx⟩ := (e.equiv n).surjective (fun F => f (baseSet F.val))
    refine ⟨x, ?_⟩
    funext E
    by_cases h : valid ∅ n E
    · obtain ⟨hn,he⟩ := baseSet_iff.mp h
      exact (congrArg (c n x) he.symm).trans ((hc n x _ hn).trans
        ((congrFun hx ⟨_,hn⟩).trans (congrArg f he)))
    · exact (dite_eq_right h).trans (hf E h).symm
  · intro n x E h
    suffices ∀ F : Finset (Fin l), (F.card : ℤ) = n+1 →
        c (n+1) (K.d n (n+1) x) (baseSet F) = diff Z lam ∅ (c n x) (baseSet F) by
      obtain ⟨hn, he⟩ := baseSet_iff.mp h
      exact he ▸ this _ hn
    intro F hF
    rw [hc _ _ _ hF, e.differential, diff, Finset.sum_empty, add_zero]
    conv_rhs =>
      rw [baseSet, Finset.sum_image (fun _ _ _ _ he => congrArg Prod.fst he)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : ((F.erase i).card : ℤ) = n := by
      have := Finset.card_erase_add_one hi
      omega
    rw [dite_eq_left hi', ite_eq_left rfl, ← hc n x _ hi', ← baseSign, baseSet, baseSet,
      Finset.image_erase (fun _ _ h => congrArg Prod.fst h)]

private theorem sign_twice (E : Ext) (j : Idx) (x : B) :
    tateSign E j • (tateSign E j • x) = x := by
  rw [smul_smul, tateSign, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

private theorem sign_flip {i j : Idx} {E : Ext} (hi : i ∉ E) (hj : j ∉ E) (hne : i ≠ j) :
    tateSign (insert i E) j * tateSign E i = -(tateSign E j * tateSign (insert j E) i) := by
  have h : (i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2) ↔
      ¬(j.1 < i.1 ∨ j.1 = i.1 ∧ j.2 < i.2) := by
    have ha : i.1 = j.1 → i.2 ≠ j.2 := fun e f => hne (Prod.ext e f)
    omega
  simp only [tateSign, Finset.filter_insert]
  split_ifs with ha hb hc
  · exact (h.mp ha hb).elim
  · rw [Finset.card_insert_of_notMem (fun hh => hi (Finset.mem_filter.mp hh).1), pow_succ,
      mul_neg_one, neg_mul]
  · rw [Finset.card_insert_of_notMem (fun hh => hj (Finset.mem_filter.mp hh).1), pow_succ,
      mul_neg_one, mul_neg, neg_neg]
  · exact (ha (h.mpr hc)).elim

private def combine (j : Idx) (f g : Rows) : Rows := fun E =>
  if tateNext j ∈ E then tateSign (E.erase (tateNext j)) (tateNext j) • f (E.erase (tateNext j))
    else g E

private theorem combine_insert {j : Idx} {E : Ext} (h : tateNext j ∉ E) (f g : Rows) :
    combine j f g (insert (tateNext j) E) = tateSign E (tateNext j) • f E := by
  rw [combine, ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert h]

private theorem combine_diff_right (Z : Fin l → Module.End V B) (lam : ℕ → V) {s E : Ext}
    {j : Idx} (hj : j ∉ s) (he : tateNext j ∉ E) (f g : Rows) :
    diff Z lam (insert j s) (combine j f g) E =
      (-lam j.2) • f E + diff Z lam s g E := by
  rw [diff, diff, Finset.sum_insert hj, ite_eq_right he, combine_insert he, sign_twice,
    add_left_comm]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [combine, ite_eq_right (fun h => he (Finset.mem_of_mem_erase h))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hn : tateNext j ∉ insert (tateNext i) E := by
      rw [Finset.mem_insert]
      exact not_or.mpr ⟨fun e => hj (next_injective e ▸ hi),he⟩
    rw [combine, ite_eq_right hn]

private theorem combine_diff_left (Z : Fin l → Module.End V B) (lam : ℕ → V) {s E : Ext}
    {j : Idx} (hj : j ∉ s) (he : tateNext j ∉ E) (f g : Rows) :
    diff Z lam (insert j s) (combine j f g) (insert (tateNext j) E) =
      tateSign E (tateNext j) • -diff Z lam s f E := by
  rw [diff, diff, Finset.sum_insert he, Finset.sum_insert hj, ite_eq_right (next_pos j),
    ite_eq_left (Finset.mem_insert_self _ _), zero_add, zero_add, neg_add, smul_add,
    smul_neg, smul_neg, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h : i.2 = 0
    swap
    · rw [ite_eq_right h, ite_eq_right h, smul_zero, neg_zero]
    have hne : tateNext j ≠ i := fun e => he (e ▸ hi)
    have hn : tateNext j ∉ E.erase i := fun h => he (Finset.mem_of_mem_erase h)
    have hs := sign_flip hn (Finset.notMem_erase _ _) hne
    rw [Finset.insert_erase hi, mul_comm (tateSign (E.erase i) i)] at hs
    have hsi (E : Ext) : tateSign (E.erase i) i = tateSign E i := by
      rw [tateSign, tateSign, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp only [Finset.mem_filter, lt_self_iff_false,
          and_false, or_self, not_false_eq_true])]
    rw [hsi, ← Finset.erase_insert_of_ne hne, hsi] at hs
    rw [ite_eq_left h, ite_eq_left h, Finset.erase_insert_of_ne hne, combine_insert hn,
      map_zsmul, smul_smul, hs, neg_smul, smul_smul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hne : tateNext i ≠ tateNext j := fun e => hj (next_injective e ▸ hi)
    simp only [Finset.mem_insert, hne, false_or]
    by_cases h : tateNext i ∈ E
    · rw [ite_eq_left h, ite_eq_left h, smul_zero, neg_zero]
    have hn : tateNext j ∉ insert (tateNext i) E :=
      fun h' => (Finset.mem_insert.mp h').elim (Ne.symm hne) he
    have ht (F : Ext) (k : Idx) : tateSign F k * tateSign F k = 1 := by
      rw [tateSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hs := congrArg (fun z => z * tateSign E (tateNext j) * tateSign (insert (tateNext i) E)
      (tateNext j)) (sign_flip he h (Ne.symm hne))
    rw [mul_assoc _ (tateSign E (tateNext j)) (tateSign E (tateNext j)), ht, mul_one, neg_mul, neg_mul,
      mul_right_comm _ (tateSign (insert (tateNext i) E) (tateNext j)),
      mul_assoc _ (tateSign (insert (tateNext i) E) (tateNext j))
        (tateSign (insert (tateNext i) E) (tateNext j)), ht, mul_one] at hs
    rw [ite_eq_right h, ite_eq_right h, Finset.insert_comm (tateNext i) (tateNext j),
      combine_insert hn, smul_smul, hs, neg_smul (_ : ℤ), smul_neg, smul_comm (tateSign E (tateNext j))
        (-lam i.2), smul_smul, mul_comm (tateSign E (tateNext j))]

private theorem combine_inj {j : Idx} {s : Ext} {n : ℤ} (hj : j ∉ s) {f g f' g' : Rows}
    (hf : ∀ E, ¬valid s (n+1) E → f E = 0) (hg : ∀ E, ¬valid s n E → g E = 0)
    (hf' : ∀ E, ¬valid s (n+1) E → f' E = 0) (hg' : ∀ E, ¬valid s n E → g' E = 0)
    (h : combine j f g = combine j f' g') : f = f' ∧ g = g' := by
  constructor
  · funext E
    by_cases he : valid s (n+1) E
    · have hn := valid_missing hj he
      have hh := congrFun h (insert (tateNext j) E)
      rw [combine_insert hn, combine_insert hn] at hh
      exact (sign_twice E (tateNext j) (f E)).symm.trans
        ((congrArg (tateSign E (tateNext j) • ·) hh).trans (sign_twice _ _ _))
    · rw [hf E he, hf' E he]
  · funext E
    by_cases he : valid s n E
    · have hh := congrFun h E
      rw [combine, combine, ite_eq_right (valid_missing hj he),
        ite_eq_right (valid_missing hj he)] at hh
      exact hh
    · rw [hg E he, hg' E he]

private theorem combine_onto {j : Idx} {s : Ext} {n : ℤ} (z : Rows)
    (hz : ∀ E, ¬valid (insert j s) n E → z E = 0) :
    ∃ f g : Rows, (∀ E, ¬valid s (n+1) E → f E = 0) ∧
      (∀ E, ¬valid s n E → g E = 0) ∧ combine j f g = z := by
  let f : Rows := fun E => if tateNext j ∈ E then 0 else
    tateSign E (tateNext j) • z (insert (tateNext j) E)
  let g : Rows := fun E => if tateNext j ∈ E then 0 else z E
  refine ⟨f, g, fun E he => ?_, fun E he => ?_, ?_⟩
  · dsimp only [f]
    split_ifs with h
    · rfl
    rw [hz _ (mt (valid_insert h).mp he), smul_zero]
  · dsimp only [g]
    split_ifs with h
    · rfl
    exact hz _ (mt (valid_of_missing h).mp he)
  · funext E
    by_cases h : tateNext j ∈ E
    · simp only [combine, h, ite_true, f, Finset.notMem_erase, ite_false,
        Finset.insert_erase h, sign_twice]
    · simp only [combine, h, ite_false, g]

private theorem coneSlots (Z : Fin l → Module.End V B) (lam : ℕ → V) {K : CC}
    {s : Ext} {j : Idx} (hj : j ∉ s) (u : Slots Z lam s K) :
    Nonempty (Slots Z lam (insert j s) (mappingCone ((-lam j.2) • 𝟙 K))) := by
  let φ := (-lam j.2) • 𝟙 K
  let L := mappingCone φ
  let p (n : ℤ) := (mappingCone.fst φ).val.v n (n+1) rfl
  let q (n : ℤ) := (mappingCone.snd φ).v n n (add_zero _)
  let a (n : ℤ) := (mappingCone.inl φ).v (n+1) n (by omega)
  let b (n : ℤ) := (mappingCone.inr φ).f n
  let c (n : ℤ) : L.X n →ₗ[V] Rows := {
    toFun x := combine j (u.coeff (n+1) (p n x)) (u.coeff n (q n x))
    map_add' x y := by
      funext E
      simp only [map_add, Pi.add_apply, combine, smul_add]
      split_ifs <;> rfl
    map_smul' r x := by
      funext E
      simp only [map_smul, Pi.smul_apply, combine, RingHom.id_apply]
      split_ifs
      · exact smul_comm _ _ _
      · rfl }
  refine ⟨⟨c, fun n x E h => ?_, fun n x y h => ?_, fun n f hf => ?_, fun n x E h => ?_⟩⟩
  · dsimp only [c, LinearMap.coe_mk, AddHom.coe_mk, combine]
    split_ifs with he
    · have hn := @valid_insert l s (E.erase (tateNext j)) j n (Finset.notMem_erase _ _)
      rw [Finset.insert_erase he] at hn
      rw [u.support _ _ _ (mt hn.mpr h), smul_zero]
    · exact u.support _ _ _ (mt (valid_of_missing he).mpr h)
  · have hh := combine_inj hj (u.support _ (p n x)) (u.support _ (q n x))
      (u.support _ (p n y)) (u.support _ (q n y)) h
    have hi : p n ≫ a n + q n ≫ b n = 𝟙 (L.X n) := mappingCone.id_X φ n (n+1) rfl
    have decomp (z : L.X n) : a n (p n z) + b n (q n z) = z :=
      congrArg (fun v : L.X n ⟶ L.X n => v z) hi
    exact (decomp x).symm.trans (by rw [u.inj _ hh.1, u.inj _ hh.2, decomp])
  · obtain ⟨g,k,hg,hk,rfl⟩ := combine_onto f hf
    obtain ⟨y,rfl⟩ := u.onto _ _ hg
    obtain ⟨z,rfl⟩ := u.onto _ _ hk
    refine ⟨a n y + b n z, ?_⟩
    have h₁ : p n (a n y) = y := congrArg (fun v : K.X (n+1) ⟶ K.X (n+1) => v y)
      (mappingCone.inl_v_fst_v φ _ _ rfl)
    have h₂ : p n (b n z) = 0 := congrArg (fun v : K.X n ⟶ K.X (n+1) => v z)
      (mappingCone.inr_f_fst_v φ _ _ rfl)
    have h₃ : q n (a n y) = 0 := congrArg (fun v : K.X (n+1) ⟶ K.X n => v y)
      (mappingCone.inl_v_snd_v φ _ _ (by omega))
    have h₄ : q n (b n z) = z := congrArg (fun v : K.X n ⟶ K.X n => v z)
      (mappingCone.inr_f_snd_v φ n)
    dsimp only [c, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_add, h₁, h₂, h₃, h₄, add_zero, zero_add]
  · have hp : p (n+1) (L.d n (n+1) x) = -K.d (n+1) (n+1+1) (p n x) := by
      have hp' : L.d n (n+1) ≫ p (n+1) = -(p n) ≫ K.d (n+1) (n+1+1) :=
        mappingCone.d_fst_v φ _ _ _ rfl rfl
      exact congrArg (fun v : L.X n ⟶ K.X (n+1+1) => v x) hp'
    have hq : q (n+1) (L.d n (n+1) x) =
        (-lam j.2) • p n x + K.d n (n+1) (q n x) :=
      congrArg (fun v : L.X n ⟶ K.X (n+1) => v x) (mappingCone.d_snd_v φ _ _ rfl)
    change c (n+1) (L.d n (n+1) x) E = diff Z lam (insert j s) (c n x) E
    dsimp only [c, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases he : tateNext j ∈ E
    · have hn := @valid_insert l s (E.erase (tateNext j)) j (n+1) (Finset.notMem_erase _ _)
      rw [Finset.insert_erase he] at hn
      have hd := combine_diff_left Z lam hj (Finset.notMem_erase _ E)
        (u.coeff (n+1) (p n x)) (u.coeff n (q n x))
      rw [Finset.insert_erase he] at hd
      rw [hd, combine, ite_eq_left he, hp, map_neg, Pi.neg_apply, u.differential _ _ _ (hn.mp h)]
    · rw [combine_diff_right Z lam hj he, combine, ite_eq_right he,
        hq, map_add, map_smul, Pi.add_apply, Pi.smul_apply, u.differential _ _ _ ((valid_of_missing he).mp h)]

private theorem coneListSlots (Z : Fin l → Module.End V B) (lam : ℕ → V)
    (K : CC) (e : ExteriorCoordinates Z K) (js : List Idx) (h : js.Nodup) :
    Nonempty (Slots Z lam js.toFinset
      (tatePairCones (fun i : Idx => lam i.2) K js)) := by
  induction js with
  | nil => exact emptySlots Z lam K e
  | cons j js ih =>
    rw [List.toFinset_cons, tatePairCones]
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp h
    exact coneSlots Z lam (fun he => hj (List.mem_toFinset.mp he)) (ih hn).some

private def shift (m : Mult) : ℤ := -(2 * m.sum (fun _ a => (a : ℤ)))

private structure Family (Z : Fin l → Module.End V B) (lam : ℕ → V) (m : Mult) (K : CC) where
  coeff : ∀ n : ℤ, K.X n →ₗ[V] Rows
  support : ∀ n x E, ¬valid m.support (n + shift m) E → coeff n x E = 0
  inj : ∀ n, Function.Injective (coeff n)
  onto : ∀ n (f : Rows), (∀ E, ¬valid m.support (n + shift m) E → f E = 0) → ∃ x, coeff n x = f
  differential : ∀ n x E, valid m.support (n+1 + shift m) E →
    coeff (n+1) (K.d n (n+1) x) E = diff Z lam m.support (coeff n x) E

private theorem family_block (Z : Fin l → Module.End V B) (lam : ℕ → V)
    (K : CC) (e : ExteriorCoordinates Z K) (m : Mult) :
    Nonempty (Family Z lam m (tatePairBlock (fun i : Idx => lam i.2) K m)) := by
  obtain ⟨u⟩ := coneListSlots Z lam K e m.support.toList (Finset.nodup_toList _)
  rw [Finset.toList_toFinset] at u
  let C := tatePairCones (fun i : Idx => lam i.2) K m.support.toList
  change Nonempty (Family Z lam m (C⟦shift m⟧))
  refine ⟨⟨fun n => u.coeff (n + shift m), fun n => u.support _, fun n => u.inj _,
    fun n => u.onto _, fun n x E he => ?_⟩⟩
  have hs : (shift m).negOnePow = 1 := by rw [shift, Int.negOnePow_neg, Int.negOnePow_two_mul]
  change u.coeff (n+1+shift m) ((C⟦shift m⟧).d n (n+1) x) E = _
  rw [shiftFunctor_obj_d', hs, one_smul]
  have hd (a b : ℤ) (h : a+1 = b) (z : C.X a) (hz : valid m.support b E) :
      u.coeff b (C.d a b z) E = diff Z lam m.support (u.coeff a z) E := by
    subst b
    exact u.differential a z E hz
  exact hd (n+shift m) (n+1+shift m) (by omega) x he

private theorem family_zero (Z : Fin l → Module.End V B) (lam : ℕ → V)
    (K : CC) (e : ExteriorCoordinates Z K) : Nonempty (Family Z lam 0 K) := by
  obtain ⟨u⟩ := emptySlots Z lam K e
  have hs (n : ℤ) : n + shift (0 : Mult) = n := by simp only [shift, Finsupp.sum_zero_index,
    mul_zero, neg_zero, add_zero]
  refine ⟨⟨u.coeff, ?_, u.inj, ?_, ?_⟩⟩
  · intro n
    rw [hs, Finsupp.support_zero]
    exact u.support n
  · intro n
    rw [hs, Finsupp.support_zero]
    exact u.onto n
  · intro n
    rw [hs, Finsupp.support_zero]
    exact u.differential n

/-- A positive exterior factor uses up one copy of its polynomial partner. -/
private def extra (E : Ext) : Mult where
  toFun j := if tateNext j ∈ E then 1 else 0
  support := E.preimage tateNext next_injective.injOn
  mem_support_toFun j := by
    rw [Finset.mem_preimage]
    split_ifs <;> simp_all only [one_ne_zero, ne_eq, not_true_eq_false, not_false_eq_true]

private theorem extra_apply (E : Ext) (i : Idx) :
    extra E i = if tateNext i ∈ E then 1 else 0 := rfl

private theorem extra_sum (E : Ext) :
    (extra E).sum (fun _ a => (a : ℤ)) = ((E.filter (fun i => i.2 ≠ 0)).card : ℤ) := by
  classical
  have h : Set.range (@tateNext l) = {i : Idx | i.2 ≠ 0} := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact next_pos _
    · intro hi
      change i.2 ≠ 0 at hi
      exact ⟨(i.1,i.2-1), Prod.ext rfl (show i.2-1+1 = i.2 by omega)⟩
  have hs : (extra E).support.card = (E.filter (fun i => i.2 ≠ 0)).card := by
    change (E.preimage tateNext next_injective.injOn).card = _
    rw [Finset.card_preimage]
    congr 1
    ext j
    rw [Finset.mem_filter, Finset.mem_filter, h]
    rfl
  rw [← hs, Finsupp.sum]
  calc
    _ = ∑ _ ∈ (extra E).support, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [extra_apply, ite_eq_left (Finset.mem_preimage.mp hj), Nat.cast_one]
      exact next_injective.injOn
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem degree_shift (E : Ext) (d : Mult) :
    tateDegree (E,d) + shift (d + extra E) = wt E := by
  rw [shift, Finsupp.sum_add_index' (fun _ => Nat.cast_zero)
    (fun _ _ _ => Nat.cast_add _ _), extra_sum, tateDegree, wt]
  dsimp only
  omega

private theorem valid_pack (E : Ext) (d : Mult) :
    valid (d + extra E).support (tateDegree (E,d) + shift (d + extra E)) E := by
  refine ⟨(degree_shift E d).symm, fun i hi => ?_⟩
  by_cases h : i.2 = 0
  · exact Or.inl h
  have he : tateNext (i.1,i.2-1) = i := Prod.ext rfl (show i.2-1+1 = i.2 by omega)
  refine Or.inr ⟨_, Finsupp.mem_support_iff.mpr ?_, he⟩
  rw [Finsupp.add_apply, extra_apply, he, ite_eq_left hi]
  exact Nat.succ_ne_zero _

private theorem valid_unpack {n : ℤ} {E : Ext} {m : Mult} (h : valid m.support (n + shift m) E) :
    (m - extra E) + extra E = m ∧ tateDegree (E,m - extra E) = n := by
  have he : (m - extra E) + extra E = m := by
    ext j
    rw [Finsupp.add_apply, Finsupp.tsub_apply, extra_apply]
    split_ifs with hj
    · obtain ⟨i,hi,e⟩ := (h.2 _ hj).resolve_left (next_pos j)
      obtain rfl := next_injective e
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    · rw [Nat.sub_zero, Nat.add_zero]
  have hh := degree_shift E (m - extra E)
  rw [he, h.1] at hh
  exact ⟨he, add_right_cancel hh⟩

private theorem valid_finite (m : Mult) (n : ℤ) : {E | valid m.support n E}.Finite := by
  apply (baseSet (Finset.univ : Finset (Fin l)) ∪ m.support.image tateNext).powerset.finite_toSet.subset
  intro E he
  refine Finset.mem_powerset.mpr fun i hi => ?_
  rcases he.2 i hi with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨i.1,Finset.mem_univ _,Prod.ext rfl h.symm⟩)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr h)

private theorem extra_erase (E : Ext) (j : Idx) (hj : j.2 = 0) :
    extra (E.erase j) = extra E := by
  ext i
  have hn : tateNext i ≠ j := fun h => next_pos i ((congrArg Prod.snd h).trans hj)
  simp only [extra_apply, Finset.mem_erase, hn, ne_eq, not_false_eq_true, true_and]

private theorem extra_update (E : Ext) (d : Mult) (j : Idx) (he : tateNext j ∉ E)
    (hj : j ∈ d.support) :
    d.update j (d j-1) + extra (insert (tateNext j) E) = d + extra E := by
  ext i
  by_cases hi : i = j
  · subst i
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.update_apply, ite_eq_left rfl, extra_apply, extra_apply,
      ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right he, Nat.add_zero,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)), Nat.add_zero]
  have hn : tateNext i ≠ tateNext j := fun h => hi (next_injective h)
  simp only [Finsupp.add_apply, Finsupp.update_apply, hi, ite_false, extra_apply,
    Finset.mem_insert, hn, false_or]

local notation "Mon" => (Ext × Mult)
local notation "Deg[" n "]" => {b : Mon // tateDegree b = n}
local notation "RF[" t ";" n "]" => restrictedFamilies t (fun _ : Deg[n] => B)

private def flatten (f : Mult → Rows) (b : Mon) : B := f (b.2 + extra b.1) b.1

private theorem flatten_diff (Z : Fin l → Module.End V B) (lam : ℕ → V)
    (f : Mult → Rows) (E : Ext) (d : Mult) :
    diff Z lam (d + extra E).support (f (d + extra E)) E =
      separatedDiff Z lam (flatten f) (E,d) := by
  rw [diff, separatedDiff]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.2 = 0
    · simp only [flatten, hi, ite_true, extra_erase E i hi]
    · simp only [hi, ite_false, LinearMap.zero_apply, smul_zero]
  have hsub : d.support ⊆ (d + extra E).support := by
    intro j hj
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    have := Finsupp.mem_support_iff.mp hj
    omega
  refine (Finset.sum_subset hsub ?_).symm.trans ?_
  · intro j hj h
    have hm : tateNext j ∈ E := by
      by_contra he
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, extra_apply, ite_eq_right he,
        Nat.add_zero] at hj
      exact h (Finsupp.mem_support_iff.mpr hj)
    rw [ite_eq_left hm]
  · refine Finset.sum_congr rfl fun j hj => ?_
    by_cases he : tateNext j ∈ E
    · rw [ite_eq_left he, ite_eq_left he, neg_zero, smul_zero]
    · simp only [he, ite_false, flatten, extra_update E d j he hj, neg_smul, smul_neg]

private def Sparse (t : V) (f : Mult → Rows) : Prop :=
  ∀ r : ℕ, {m : Mult | ¬ ∀ E, ∃ y, f m E = t ^ r • y}.Finite

private def Supported (n : ℤ) (f : Mult → Rows) : Prop :=
  ∀ m E, ¬valid m.support (n + shift m) E → f m E = 0

private theorem flatten_mem {t : V} {f : Mult → Rows} (h : Sparse t f) (n : ℤ) :
    (fun b : Deg[n] => flatten f b.val) ∈ RF[t;n] := by
  classical
  intro r
  let S := {m : Mult | ¬ ∀ E, ∃ y, f m E = t ^ r • y}
  have hS : S.Finite := h r
  have hF : (⋃ m ∈ S, (fun E : Ext => (E,m - extra E)) ''
      {E | valid m.support (n + shift m) E}).Finite :=
    hS.biUnion fun m _ => (valid_finite m _).image _
  apply (hF.preimage (Subtype.val_injective (p := fun b : Mon => tateDegree b = n)).injOn).subset
  rintro ⟨⟨E,d⟩,hd⟩ hb
  have hh : d + extra E ∈ S := fun hm => hb (hm E)
  have he := valid_pack E d
  rw [hd] at he
  exact Set.mem_iUnion₂.mpr ⟨_, hh, E, he, Prod.ext rfl (add_tsub_cancel_right _ _)⟩

private theorem flatten_coeff {t : V} {n : ℤ} {f : Mult → Rows}
    (hf : Supported n f) (x : RF[t;n]) (hx : ∀ b, x.val b = flatten f b.val) :
    tateCoeff x = flatten f := by
  funext b
  obtain ⟨E,d⟩ := b
  rw [tateCoeff]
  split_ifs with h
  · exact hx _
  · refine (hf (d + extra E) E ?_).symm
    intro hh
    exact h (add_right_cancel ((degree_shift E d).trans hh.1))

private def groupRows {t : V} {n : ℤ} (x : RF[t;n]) (m : Mult) (E : Ext) : B :=
  if (m - extra E) + extra E = m then tateCoeff x (E,m - extra E) else 0

private theorem groupRows_pack {t : V} {n : ℤ} (x : RF[t;n]) (E : Ext) (d : Mult) :
    groupRows x (d + extra E) E = tateCoeff x (E,d) := by
  simp only [groupRows, add_tsub_cancel_right, ite_true]

private theorem groupRows_supported {t : V} {n : ℤ} (x : RF[t;n]) :
    Supported n (groupRows x) := by
  intro m E he
  rw [groupRows]
  split_ifs with h
  · refine dite_eq_right (fun hd => he ?_)
    have hh := valid_pack E (m - extra E)
    rw [h, hd] at hh
    exact hh
  · rfl

private theorem groupRows_sparse {t : V} {n : ℤ} (x : RF[t;n]) :
    Sparse t (groupRows x) := by
  intro r
  apply ((x.property r).image (fun b : Deg[n] => b.val.2 + extra b.val.1)).subset
  intro m hm
  by_contra hn
  apply hm
  intro E
  by_cases h : valid m.support (n + shift m) E
  · obtain ⟨he,hd⟩ := valid_unpack h
    have hne : ∃ y, x.val ⟨(E,m - extra E),hd⟩ = t ^ r • y :=
      by_contradiction fun h' => hn ⟨_, h', he⟩
    rw [groupRows, ite_eq_left he, tateCoeff, dite_eq_left hd]
    exact hne
  · exact ⟨0, by rw [groupRows_supported x m E h, smul_zero]⟩

private structure Grouped (t : V) (Z : Fin l → Module.End V B) (lam : ℕ → V) (K : CC) where
  coeff : ∀ n, K.X n →ₗ[V] (Mult → Rows)
  support : ∀ n x, Supported n (coeff n x)
  sparse : ∀ n x, Sparse t (coeff n x)
  inj : ∀ n, Function.Injective (coeff n)
  onto : ∀ n f, Supported n f → Sparse t f → ∃ x, coeff n x = f
  differential : ∀ n x m E, valid m.support (n+1 + shift m) E →
    coeff (n+1) (K.d n (n+1) x) m E = diff Z lam m.support (coeff n x m) E

private theorem separate_grouped (t : V) (Z : Fin l → Module.End V B) (lam : ℕ → V) (K : CC)
    (u : Grouped t Z lam K) : Nonempty (SeparatedCoordinates t Z lam K) := by
  let F (n : ℤ) : K.X n →ₗ[V] RF[t;n] := {
    toFun x := ⟨fun b => flatten (u.coeff n x) b.val, flatten_mem (u.sparse n x) n⟩
    map_add' x y := Subtype.ext (funext fun b => congrFun (congrFun
      (map_add (u.coeff n) x y) (b.val.2 + extra b.val.1)) b.val.1)
    map_smul' a x := Subtype.ext (funext fun b => congrFun (congrFun
      (map_smul (u.coeff n) a x) (b.val.2 + extra b.val.1)) b.val.1) }
  have hb (n : ℤ) : Function.Bijective (F n) := by
    constructor
    · intro x y h
      apply u.inj n
      funext m E
      by_cases he : valid m.support (n + shift m) E
      · obtain ⟨hm,hd⟩ := valid_unpack he
        have hh : u.coeff n x (m - extra E + extra E) E = u.coeff n y (m - extra E + extra E) E :=
          congrArg (fun z : RF[t;n] => z.val ⟨(E,m - extra E),hd⟩) h
        rwa [hm] at hh
      · rw [u.support _ _ _ _ he, u.support _ _ _ _ he]
    · intro x
      obtain ⟨y,hy⟩ := u.onto _ _ (groupRows_supported x) (groupRows_sparse x)
      refine ⟨y, Subtype.ext ?_⟩
      funext b
      change flatten (u.coeff n y) b.val = x.val b
      rw [hy, flatten, groupRows_pack, tateCoeff, dite_eq_left b.property]
  refine ⟨⟨fun n => LinearEquiv.ofBijective (F n) (hb n), ?_⟩⟩
  intro n x b
  obtain ⟨⟨E,d⟩,hd⟩ := b
  have hv := valid_pack E d
  rw [hd] at hv
  change u.coeff (n+1) (K.d n (n+1) x) (d + extra E) E =
    separatedDiff Z lam (tateCoeff (F n x)) (E,d)
  rw [flatten_coeff (u.support n x) (F n x) (fun _ => rfl),
    u.differential n x _ _ hv, flatten_diff]

private theorem Family.divisible {t : V} {Z : Fin l → Module.End V B} {lam : ℕ → V}
    {m : Mult} {K : CC} (u : Family Z lam m K) {n : ℤ} (x : K.X n)
    (h : ∀ E, ∃ y, u.coeff n x E = t • y) : ∃ z, x = t • z := by
  classical
  choose y hy using h
  let f (E : Ext) := if valid m.support (n + shift m) E then y E else 0
  obtain ⟨z,hz⟩ := u.onto n f (fun E hE => ite_eq_right hE)
  refine ⟨z, u.inj n ?_⟩
  funext E
  rw [map_smul, hz, Pi.smul_apply]
  by_cases he : valid m.support (n + shift m) E
  · exact (hy E).trans (by rw [show f E = y E from ite_eq_left he])
  rw [u.support _ _ _ he, show f E = 0 from ite_eq_right he, smul_zero]

private theorem biprod_pair {K L : CC} (n : ℤ) (x : K.X n) (y : L.X n) :
    ∃ z : (biprod K L).X n,
      (biprod.fst : biprod K L ⟶ K).f n z = x ∧ (biprod.snd : biprod K L ⟶ L).f n z = y := by
  refine ⟨(biprod.inl : K ⟶ biprod K L).f n x + (biprod.inr : L ⟶ biprod K L).f n y, ?_, ?_⟩
  · rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, biprod.inl_fst, biprod.inr_fst, HomologicalComplex.id_f,
      HomologicalComplex.zero_f, ModuleCat.id_apply]
    exact add_zero _
  · rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, biprod.inl_snd, biprod.inr_snd, HomologicalComplex.id_f,
      HomologicalComplex.zero_f, ModuleCat.id_apply]
    exact zero_add _

private theorem biprod_detect {K L : CC} (n : ℤ) (x y : (biprod K L).X n)
    (h₁ : (biprod.fst : biprod K L ⟶ K).f n x = (biprod.fst : biprod K L ⟶ K).f n y)
    (h₂ : (biprod.snd : biprod K L ⟶ L).f n x = (biprod.snd : biprod K L ⟶ L).f n y) : x = y := by
  have hd (z : (biprod K L).X n) :
      (biprod.inl : K ⟶ biprod K L).f n ((biprod.fst : biprod K L ⟶ K).f n z) +
        (biprod.inr : L ⟶ biprod K L).f n ((biprod.snd : biprod K L ⟶ L).f n z) = z :=
    congrArg (fun f : biprod K L ⟶ biprod K L => f.f n z) biprod.total
  exact (hd x).symm.trans (by rw [h₁, h₂, hd])

private theorem group_blocks (t : V) (Z : Fin l → Module.End V B) (lam : ℕ → V)
    (K : CC) (L : {m : Mult // m ≠ 0} → CC) (e : Family Z lam 0 K)
    (u : ∀ m, Family Z lam m.val (L m)) :
    Nonempty (Grouped t Z lam (biprod K (restrictedBlockSum t L))) := by
  classical
  let T := restrictedBlockSum t L
  let C := biprod K T
  let p : C ⟶ K := biprod.fst
  let q : C ⟶ T := biprod.snd
  let Q (n : ℤ) : C.X n →ₗ[V] restrictedFamilies t (fun m => (L m).X n) := (q.f n).hom
  let c (n : ℤ) : C.X n →ₗ[V] (Mult → Rows) := {
    toFun x m := if h : m = 0 then e.coeff n (p.f n x)
      else (u ⟨m,h⟩).coeff n ((Q n x).val ⟨m,h⟩)
    map_add' x y := by
      funext m
      simp only [map_add, Submodule.coe_add, Pi.add_apply]
      split_ifs <;> rfl
    map_smul' a x := by
      funext m
      simp only [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply]
      split_ifs <;> rfl }
  have h0 (n : ℤ) (x : C.X n) : c n x 0 = e.coeff n (p.f n x) := by
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte]
  have hm (n : ℤ) (x : C.X n) (m : Mult) (h : m ≠ 0) :
      c n x m = (u ⟨m,h⟩).coeff n ((Q n x).val ⟨m,h⟩) := dite_eq_right h
  refine ⟨⟨c, fun n x m E he => ?_, fun n x r => ?_, fun n x y h => ?_,
    fun n f hf hs => ?_, fun n x m E he => ?_⟩⟩
  · by_cases h : m = 0
    · subst m
      rw [h0, e.support _ _ _ he]
    rw [hm _ _ _ h, (u _).support _ _ _ he]
  · apply ((Set.finite_singleton (0 : Mult)).union
      (((Q n x).property r).image Subtype.val)).subset
    intro m h
    by_cases h' : m = 0
    · exact Or.inl h'
    refine Or.inr ⟨⟨m,h'⟩, ?_, rfl⟩
    rintro ⟨z,hz⟩
    apply h
    intro E
    refine ⟨(u ⟨m,h'⟩).coeff n z E, ?_⟩
    rw [hm _ _ _ h', hz, map_smul, Pi.smul_apply]
  · apply biprod_detect n x y
    · have h' := congrFun h 0
      rw [h0, h0] at h'
      exact e.inj n h'
    · change Q n x = Q n y
      apply Subtype.ext
      funext m
      have h' := congrFun h m.val
      rw [hm _ _ _ m.property, hm _ _ _ m.property] at h'
      exact (u m).inj n h'
  · obtain ⟨x,hx⟩ := e.onto n (f 0) (hf 0)
    choose y hy using fun m => (u m).onto n (f m.val) (hf m.val)
    have hy' : y ∈ restrictedFamilies t (fun m => (L m).X n) := by
      intro r
      apply ((hs r).preimage (Subtype.val_injective (p := fun m => m ≠ 0)).injOn).subset
      intro m h hh
      apply h
      apply (u m).divisible
      rw [hy m]
      exact hh
    obtain ⟨z,hz,hz'⟩ := biprod_pair (K := K) (L := T) n x ⟨y,hy'⟩
    change p.f n z = x at hz
    change Q n z = ⟨y,hy'⟩ at hz'
    refine ⟨z, ?_⟩
    funext m
    by_cases h : m = 0
    · subst m
      rw [h0, hz, hx]
    rw [hm _ _ _ h, hz']
    exact hy ⟨m,h⟩
  · by_cases h : m = 0
    · subst m
      have hp : p.f (n+1) (C.d n (n+1) x) = K.d n (n+1) (p.f n x) :=
        congrArg (fun v : C.X n ⟶ K.X (n+1) => v x) (p.comm n (n+1)).symm
      rw [h0, h0, hp, e.differential _ _ _ he]
    let i := (⟨m,h⟩ : {m : Mult // m ≠ 0})
    have hq : q.f (n+1) (C.d n (n+1) x) = T.d n (n+1) (q.f n x) :=
      congrArg (fun v : C.X n ⟶ T.X (n+1) => v x) (q.comm n (n+1)).symm
    have hq' : (Q (n+1) (C.d n (n+1) x)).val i = (L i).d n (n+1) ((Q n x).val i) :=
      congrArg (fun z : restrictedFamilies t (fun m => (L m).X (n+1)) => z.val i) hq
    rw [hm _ _ _ h, hm _ _ _ h, hq', (u i).differential _ _ _ he]

variable (t : V)

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. Group separated monomials by
the multiplicities of the positive exterior generators and their polynomial
partners. Each fixed nonzero multiplicity vector is the indicated shifted
iterated cone, with the signs from permuting its exterior factors. -/
private theorem pairBlocks_coordinates (Z : Fin l → Module.End V B) (lam : ℕ → V) (K : CC)
    (e : ExteriorCoordinates Z K) :
    Nonempty (SeparatedCoordinates t Z lam
      (biprod K (tatePairComplement t (fun i : Idx => lam i.2) K))) := by
  obtain ⟨e₀⟩ := family_zero Z lam K e
  let L := fun m : {m : Mult // m ≠ 0} => tatePairBlock (fun i : Idx => lam i.2) K m.val
  obtain ⟨u⟩ := group_blocks t Z lam K L e₀
    (fun m => (family_block Z lam K e m.val).some)
  exact separate_grouped t Z lam _ u

/-- Recover the direct sum from separated coordinates and an identification
of the zeroth directions with the given finite exterior complex. -/
theorem SeparatedCoordinates.decomposition {Z : Fin l → Module.End V B} {lam : ℕ → V}
    {K L : CC} (hL : SeparatedCoordinates t Z lam L) (e : ExteriorCoordinates Z K) :
    Nonempty (L ≅ biprod K (tatePairComplement t (fun i : Idx => lam i.2) K)) := by
  obtain ⟨h⟩ := pairBlocks_coordinates t Z lam K e
  exact SeparatedCoordinates.iso t hL h

end Slots

end Masullo.ADIII.IntegralTate
