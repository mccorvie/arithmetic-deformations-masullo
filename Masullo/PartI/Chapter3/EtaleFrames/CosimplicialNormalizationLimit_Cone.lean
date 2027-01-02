module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_KInjective
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Simplices of a differential graded nerve on a join

A simplex on `n + m + 2` vertices is cut in a simplex on the first `n + 1` vertices, a simplex on
the last `m + 1` vertices and mixed coherences between them, subject to the equation of the nerve.
A coherent diagram gives a map from the nerve of its index category, and the projections of its
homotopy limit give a cone over this map.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim.Splice

variable {R : Type} [CommRing R]

section Product

/-- The composite of two morphisms of given degrees, in a degree which need not be the sum. -/
@[expose] def mul {X Y Z : KInj R} {a b : ℤ} (f : DGHom R a X Y) (g : DGHom R b Y Z) (c : ℤ) :
    DGHom R c X Z := if h : a + b = c then (a * b).negOnePow • dgComp R f g h else 0

variable {W X Y Z : KInj R} {a b c : ℤ}

theorem mul_eq (f : DGHom R a X Y) (g : DGHom R b Y Z) (h : a + b = c) :
    mul f g c = (a * b).negOnePow • dgComp R f g h := dite_eq_left h

theorem mul_zero_right (f : DGHom R a X Y) (c : ℤ) : mul f (0 : DGHom R b Y Z) c = 0 := by
  rw [mul]
  split_ifs
  · rw [dgComp_zero, smul_zero]
  · rfl

theorem mul_zero_left (g : DGHom R b Y Z) (c : ℤ) : mul (0 : DGHom R a X Y) g c = 0 := by
  rw [mul]
  split_ifs
  · rw [zero_dgComp, smul_zero]
  · rfl

theorem mul_sub_right (f : DGHom R a X Y) (g g' : DGHom R b Y Z) (c : ℤ) :
    mul f (g - g') c = mul f g c - mul f g' c := by
  simp only [mul]
  split_ifs
  · rw [sub_eq_add_neg, dgComp_add, dgComp_neg, smul_add, smul_neg, sub_eq_add_neg]
  · rw [sub_zero]

theorem mul_sub_left (f f' : DGHom R a X Y) (g : DGHom R b Y Z) (c : ℤ) :
    mul (f - f') g c = mul f g c - mul f' g c := by
  simp only [mul]
  split_ifs
  · rw [sub_eq_add_neg, add_dgComp, neg_dgComp, smul_add, smul_neg, sub_eq_add_neg]
  · rw [sub_zero]

theorem mul_smul_right (u : ℤˣ) (f : DGHom R a X Y) (g : DGHom R b Y Z) (c : ℤ) :
    mul f (u • g) c = u • mul f g c := by
  simp only [mul]
  split_ifs
  · rw [dgComp_units_smul, smul_comm]
  · rw [smul_zero]

theorem mul_smul_left (u : ℤˣ) (f : DGHom R a X Y) (g : DGHom R b Y Z) (c : ℤ) :
    mul (u • f) g c = u • mul f g c := by
  simp only [mul]
  split_ifs
  · rw [units_smul_dgComp, smul_comm]
  · rw [smul_zero]

theorem mul_sum_right {ι : Type} (s : Finset ι) (f : DGHom R a X Y)
    (g : ι → DGHom R b Y Z) (c : ℤ) :
    mul f (∑ i ∈ s, g i) c = ∑ i ∈ s, mul f (g i) c := by
  simp only [mul]
  split_ifs
  · rw [dgComp_sum, smul_sum]
  · rw [sum_const_zero]

theorem mul_sum_left {ι : Type} (s : Finset ι) (f : ι → DGHom R a X Y) (g : DGHom R b Y Z) (c : ℤ) :
    mul (∑ i ∈ s, f i) g c = ∑ i ∈ s, mul (f i) g c := by
  simp only [mul]
  split_ifs
  · rw [sum_dgComp, smul_sum]
  · rw [sum_const_zero]

theorem mul_mul {ab bc e : ℤ} (f : DGHom R a W X) (g : DGHom R b X Y) (k : DGHom R c Y Z)
    (h₁ : a + b = ab) (h₂ : b + c = bc) : mul (mul f g ab) k e = mul f (mul g k bc) e := by
  by_cases h : a + b + c = e
  · rw [mul_eq f g h₁, mul_eq g k h₂, mul_eq _ k (by omega), mul_eq f _ (by omega)]
    exact negOnePow_smul_dgComp_assoc R f g k h₁ h₂ h
  · rw [mul, dite_eq_right (by omega), mul, dite_eq_right (by omega)]

theorem d_mul (f : DGHom R a X Y) (g : DGHom R b Y Z) (h : a + b = c) :
    dgDifferential R c (mul f g c) = mul f (dgDifferential R b g) (c + 1) +
      b.negOnePow • mul (dgDifferential R a f) g (c + 1) := by
  rw [mul_eq f g h, mul_eq f _ (by omega), mul_eq _ g (by omega)]
  exact dgDifferential_negOnePow_smul_dgComp R f g h

end Product

section Total

variable {n m : ℕ}

/-- A coherence of a simplex, extended by zero to all indices. -/
@[expose] def tot (x : Simplex R (KInj R) n) (i j : Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (d : ℤ) : DGHom R d (x.obj i) (x.obj j) :=
  if h : i ≤ j ∧ S ⊆ Ioo i j ∧ d + #S = 0 then x.coh i j S d h.1 h.2.1 h.2.2 else 0

theorem tot_eq (x : Simplex R (KInj R) n) {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    {d : ℤ} (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    tot x i j S d = x.coh i j S d hij hS hd := dite_eq_left ⟨hij, hS, hd⟩

theorem tot_map (x : Simplex R (KInj R) n) (α : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)}
    {S : Finset (Fin (m + 1))} {d : ℤ} (hij : i ≤ j) (hS : S ⊆ Ioo i j) :
    tot (x.map α) i j S d = if Keeps α i j S then tot x (α i) (α j) (S.image α) d else 0 := by
  by_cases hd : d + #S = 0
  · rw [tot_eq _ hij hS hd, Simplex.map_coh]
    split_ifs with h
    · rw [tot_eq x (α.monotone hij) h.2 (by rw [h.1]; exact hd)]
      exact x.mapCoh_eq_coh α h
    · exact x.mapCoh_eq_zero α h
  · rw [tot, dite_eq_right (fun h ↦ hd h.2.2)]
    split_ifs with h
    · rw [tot, dite_eq_right (fun h' ↦ hd (by rw [← h.1]; exact h'.2.2))]
      rfl
    · rfl

theorem tot_self (x : Simplex R (KInj R) n) (i : Fin (n + 1)) :
    tot x i i ∅ 0 = dgId R (x.obj i) :=
  (tot_eq x le_rfl (empty_subset _) (by simp)).trans (x.coh_self i)

/-- The equation of the nerve for coherences defined at all indices. -/
@[expose] def TotalAt {O : Fin (n + 1) → KInj R}
    (F : ∀ (i j : Fin (n + 1)) (_ : Finset (Fin (n + 1))) (d : ℤ), DGHom R d (O i) (O j))
    (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ) : Prop :=
  dgDifferential R d (F i j S d) = ∑ t ∈ S, sg S t • (F i j (S.erase t) (d + 1) -
    mul (F i t {s ∈ S | s < t} (-#{s ∈ S | s < t}))
      (F t j {s ∈ S | t < s} (-#{s ∈ S | t < s})) (d + 1))

theorem boundary_total {O : Fin (n + 1) → KInj R}
    (F : ∀ (i j : Fin (n + 1)) (_ : Finset (Fin (n + 1))) (d : ℤ), DGHom R d (O i) (O j))
    {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ} (hij : i ≤ j) (hS : S ⊆ Ioo i j)
    (hd : d + #S = 0) :
    boundary R (fun i j S d _ _ _ ↦ F i j S d) i j S d hij hS hd =
      ∑ t ∈ S, sg S t • (F i j (S.erase t) (d + 1) -
        mul (F i t {s ∈ S | s < t} (-#{s ∈ S | s < t}))
          (F t j {s ∈ S | t < s} (-#{s ∈ S | t < s})) (d + 1)) := by
  rw [boundary_def, ← sum_attach S]
  refine sum_congr rfl fun t _ ↦ ?_
  have hc := Finset.card_filter_lt_add_card_filter_gt_add_one t.property
  rw [mul_eq _ _ (by omega), neg_mul_neg]
  rfl

/-- A simplex from coherences defined at all indices. -/
@[expose] def ofTotal {O : Fin (n + 1) → KInj R}
    (F : ∀ (i j : Fin (n + 1)) (_ : Finset (Fin (n + 1))) (d : ℤ), DGHom R d (O i) (O j))
    (h₁ : ∀ i, F i i ∅ 0 = dgId R (O i))
    (h₂ : ∀ i j S (d : ℤ), i ≤ j → S ⊆ Ioo i j → d + #S = 0 → TotalAt F i j S d) :
    Simplex R (KInj R) n where
  obj := O
  coh i j S d _ _ _ := F i j S d
  coh_self := h₁
  dgDifferential_coh i j S d hij hS hd :=
    (h₂ i j S d hij hS hd).trans (boundary_total F hij hS hd).symm

/-- The equation of the nerve for the extended coherences. -/
theorem d_tot (x : Simplex R (KInj R) n) {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    {d : ℤ} (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) : TotalAt (tot x) i j S d := by
  rw [TotalAt, tot_eq x hij hS hd, x.dgDifferential_coh, ← boundary_total (tot x) hij hS hd]
  congr 1
  funext i j S d hij hS hd
  exact (tot_eq x hij hS hd).symm

end Total

section Cut

variable {n m : ℕ}

/-- The vertices of the first part. -/
@[expose] def lv (i : Fin (n + 1)) : Fin (n + m + 1 + 1) := ⟨i, by omega⟩

/-- The vertices of the second part. -/
@[expose] def rv (j : Fin (m + 1)) : Fin (n + m + 1 + 1) := ⟨n + 1 + j, by omega⟩

/-- The retraction on the first part. -/
@[expose] def toL (n m : ℕ) : Fin (n + m + 1 + 1) →o Fin (n + 1) where
  toFun i := ⟨min i n, by omega⟩
  monotone' i j h := by
    have : i.val ≤ j.val := h
    simp only [Fin.mk_le_mk]
    omega

/-- The retraction on the second part. -/
@[expose] def toR (n m : ℕ) : Fin (n + m + 1 + 1) →o Fin (m + 1) where
  toFun i := ⟨i - (n + 1), by omega⟩
  monotone' i j h := by
    have : i.val ≤ j.val := h
    simp only [Fin.mk_le_mk]
    omega

/-- The part of a vertex. -/
@[expose] def cut (n m : ℕ) : Fin (n + m + 1 + 1) →o Fin 2 where
  toFun i := if i.val < n + 1 then 0 else 1
  monotone' i j h := by
    have : i.val ≤ j.val := h
    dsimp only
    split_ifs <;> omega

/-- The vertices of the first part in a set. -/
@[expose] def lp (S : Finset (Fin (n + m + 1 + 1))) : Finset (Fin (n + 1)) := {i | lv i ∈ S}

/-- The vertices of the second part in a set. -/
@[expose] def rp (S : Finset (Fin (n + m + 1 + 1))) : Finset (Fin (m + 1)) := {j | rv j ∈ S}

/-- The set with given parts. -/
@[expose] def jn (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) :
    Finset (Fin (n + m + 1 + 1)) := {i | if i.val < n + 1 then toL n m i ∈ S else toR n m i ∈ S'}

theorem mem_lp {S : Finset (Fin (n + m + 1 + 1))} {i : Fin (n + 1)} : i ∈ lp S ↔ lv i ∈ S := by
  simp [lp]

theorem mem_rp {S : Finset (Fin (n + m + 1 + 1))} {j : Fin (m + 1)} : j ∈ rp S ↔ rv j ∈ S := by
  simp [rp]

theorem lp_empty : lp (∅ : Finset (Fin (n + m + 1 + 1))) = ∅ := by
  ext i
  simp [mem_lp]

theorem rp_empty : rp (∅ : Finset (Fin (n + m + 1 + 1))) = ∅ := by
  ext i
  simp [mem_rp]

theorem lv_lt_rv (i : Fin (n + 1)) (j : Fin (m + 1)) : (lv i : Fin (n + m + 1 + 1)) < rv j := by
  simp only [lv, rv, Fin.mk_lt_mk]
  omega

theorem lv_lt_iff {i j : Fin (n + 1)} : (lv i : Fin (n + m + 1 + 1)) < lv j ↔ i < j := Iff.rfl

theorem rv_lt_iff {i j : Fin (m + 1)} : (rv i : Fin (n + m + 1 + 1)) < rv j ↔ i < j := by
  simp only [rv, Fin.lt_def]
  omega

theorem lv_inj {i j : Fin (n + 1)} : (lv i : Fin (n + m + 1 + 1)) = lv j ↔ i = j := by
  simp only [lv, Fin.ext_iff]

theorem rv_inj {i j : Fin (m + 1)} : (rv i : Fin (n + m + 1 + 1)) = rv j ↔ i = j := by
  simp only [rv, Fin.ext_iff]
  omega

theorem lv_ne_rv (i : Fin (n + 1)) (j : Fin (m + 1)) : (lv i : Fin (n + m + 1 + 1)) ≠ rv j :=
  (lv_lt_rv i j).ne

theorem toL_lv (i : Fin (n + 1)) : toL n m (lv i) = i :=
  Fin.ext (show min i.val n = i.val by omega)

theorem toR_rv (j : Fin (m + 1)) : toR n m (rv j) = j :=
  Fin.ext (show n + 1 + j.val - (n + 1) = j.val by omega)

theorem cut_lv (i : Fin (n + 1)) : cut n m (lv i) = 0 := ite_eq_left i.isLt

theorem cut_rv (j : Fin (m + 1)) : cut n m (rv j) = 1 :=
  ite_eq_right (show ¬ n + 1 + j.val < n + 1 by omega)

theorem eq_lv {i : Fin (n + m + 1 + 1)} (h : cut n m i = 0) : ∃ i', i = lv i' := by
  by_cases hi : i.val < n + 1
  · exact ⟨⟨i, hi⟩, rfl⟩
  · exact absurd ((ite_eq_right hi : cut n m i = 1).symm.trans h) (by decide)

theorem eq_rv {i : Fin (n + m + 1 + 1)} (h : cut n m i = 1) : ∃ j, i = rv j := by
  by_cases hi : i.val < n + 1
  · exact absurd ((ite_eq_left hi : cut n m i = 0).symm.trans h) (by decide)
  · exact ⟨⟨i - (n + 1), by omega⟩, Fin.ext (by simp only [rv]; omega)⟩

theorem lv_or_rv (i : Fin (n + m + 1 + 1)) : (∃ i', i = lv i') ∨ ∃ j, i = rv j := by
  by_cases hi : i.val < n + 1
  · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
  · exact Or.inr ⟨⟨i - (n + 1), by omega⟩, Fin.ext (by simp only [rv]; omega)⟩

theorem lv_mem_jn {S : Finset (Fin (n + 1))} {S' : Finset (Fin (m + 1))} {i : Fin (n + 1)} :
    (lv i : Fin (n + m + 1 + 1)) ∈ jn S S' ↔ i ∈ S := by
  rw [jn, mem_filter, ite_eq_left (by exact i.isLt), toL_lv]
  simp

theorem rv_mem_jn {S : Finset (Fin (n + 1))} {S' : Finset (Fin (m + 1))} {j : Fin (m + 1)} :
    (rv j : Fin (n + m + 1 + 1)) ∈ jn S S' ↔ j ∈ S' := by
  have h : ¬ (rv j : Fin (n + m + 1 + 1)).val < n + 1 := show ¬ n + 1 + j.val < n + 1 by omega
  rw [jn, mem_filter, ite_eq_right h, toR_rv]
  simp

theorem set_ext {S T : Finset (Fin (n + m + 1 + 1))} (h : lp S = lp T) (h' : rp S = rp T) :
    S = T := by
  ext i
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := lv_or_rv i
  · rw [← mem_lp, h, mem_lp]
  · rw [← mem_rp, h', mem_rp]

theorem lp_jn (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) : lp (jn S S') = S := by
  ext i
  rw [mem_lp, lv_mem_jn]

theorem rp_jn (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) : rp (jn S S') = S' := by
  ext i
  rw [mem_rp, rv_mem_jn]

theorem jn_lp_rp (S : Finset (Fin (n + m + 1 + 1))) : jn (lp S) (rp S) = S :=
  set_ext (lp_jn _ _) (rp_jn _ _)

theorem sum_cut {M : Type} [AddCommMonoid M] (S : Finset (Fin (n + m + 1 + 1)))
    (f : Fin (n + m + 1 + 1) → M) :
    ∑ s ∈ S, f s = ∑ t ∈ lp S, f (lv t) + ∑ t ∈ rp S, f (rv t) := by
  have hS : S = (lp S).image lv ∪ (rp S).image rv := by
    ext i
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := lv_or_rv i
    · simp [mem_lp, lv_inj, (lv_ne_rv _ _).symm]
    · simp [mem_rp, rv_inj, lv_ne_rv]
  conv_lhs => rw [hS]
  rw [sum_union, sum_image fun _ _ _ _ h ↦ lv_inj.1 h, sum_image fun _ _ _ _ h ↦ rv_inj.1 h]
  rw [disjoint_left]
  intro i hi hi'
  obtain ⟨a, -, rfl⟩ := mem_image.1 hi
  obtain ⟨b, -, h⟩ := mem_image.1 hi'
  exact lv_ne_rv _ _ h.symm

theorem card_cut (S : Finset (Fin (n + m + 1 + 1))) : #S = #(lp S) + #(rp S) := by
  rw [card_eq_sum_ones, card_eq_sum_ones, card_eq_sum_ones]
  exact sum_cut S fun _ ↦ 1

theorem lp_erase_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    lp (S.erase (lv t)) = (lp S).erase t := by
  ext i
  simp [mem_lp, lv_inj]

theorem rp_erase_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    rp (S.erase (lv t)) = rp S := by
  ext i
  simp [mem_rp, (lv_ne_rv _ _).symm]

theorem lp_erase_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    lp (S.erase (rv t)) = lp S := by
  ext i
  simp [mem_lp, lv_ne_rv]

theorem rp_erase_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    rp (S.erase (rv t)) = (rp S).erase t := by
  ext i
  simp [mem_rp, rv_inj]

theorem lp_lt_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    lp {s ∈ S | s < lv t} = {s ∈ lp S | s < t} := by
  ext i
  simp [mem_lp, lv_lt_iff]

theorem rp_lt_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    rp {s ∈ S | s < lv t} = ∅ := by
  ext i
  simp [mem_rp, (lv_lt_rv _ _).le]

theorem lp_gt_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    lp {s ∈ S | lv t < s} = {s ∈ lp S | t < s} := by
  ext i
  simp [mem_lp, lv_lt_iff]

theorem rp_gt_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    rp {s ∈ S | lv t < s} = rp S := by
  ext i
  simp [mem_rp, lv_lt_rv]

theorem lp_lt_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    lp {s ∈ S | s < rv t} = lp S := by
  ext i
  simp [mem_lp, lv_lt_rv]

theorem rp_lt_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    rp {s ∈ S | s < rv t} = {s ∈ rp S | s < t} := by
  ext i
  simp [mem_rp, rv_lt_iff]

theorem lp_gt_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    lp {s ∈ S | rv t < s} = ∅ := by
  ext i
  simp [mem_lp, (lv_lt_rv _ _).le]

theorem rp_gt_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    rp {s ∈ S | rv t < s} = {s ∈ rp S | t < s} := by
  ext i
  simp [mem_rp, rv_lt_iff]

theorem sg_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    sg S (lv t) = (#(rp S) : ℤ).negOnePow * sg (lp S) t := by
  have h₁ : lp {s ∈ S | lv t ≤ s} = {s ∈ lp S | t ≤ s} := by
    ext i
    simp only [mem_lp, mem_filter, ← not_lt, lv_lt_iff]
  have h₂ : rp {s ∈ S | lv t ≤ s} = rp S := by
    ext i
    simp [mem_rp, (lv_lt_rv _ _).le]
  rw [sg, sg, card_cut, h₁, h₂, ← Int.negOnePow_add]
  congr 1
  push_cast
  ring

theorem sg_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    sg S (rv t) = sg (rp S) t := by
  have h₁ : lp {s ∈ S | rv t ≤ s} = ∅ := by
    ext i
    simp [mem_lp, lv_lt_rv]
  have h₂ : rp {s ∈ S | rv t ≤ s} = {s ∈ rp S | t ≤ s} := by
    ext i
    simp only [mem_rp, mem_filter, ← not_lt, rv_lt_iff]
  rw [sg, sg, card_cut, h₁, h₂, card_empty, zero_add]

theorem card_lt_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    (#{s ∈ S | s < lv t} : ℤ) = #{s ∈ lp S | s < t} := by
  rw [card_cut, lp_lt_lv, rp_lt_lv, card_empty, add_zero]

theorem card_gt_lv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (n + 1)) :
    (#{s ∈ S | lv t < s} : ℤ) = #{s ∈ lp S | t < s} + #(rp S) := by
  rw [card_cut, lp_gt_lv, rp_gt_lv, Nat.cast_add]

theorem card_lt_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    (#{s ∈ S | s < rv t} : ℤ) = #(lp S) + #{s ∈ rp S | s < t} := by
  rw [card_cut, lp_lt_rv, rp_lt_rv, Nat.cast_add]

theorem card_gt_rv (S : Finset (Fin (n + m + 1 + 1))) (t : Fin (m + 1)) :
    (#{s ∈ S | rv t < s} : ℤ) = #{s ∈ rp S | t < s} := by
  rw [card_cut, lp_gt_rv, rp_gt_rv, card_empty, zero_add]

theorem rp_eq_empty {S : Finset (Fin (n + m + 1 + 1))} {i j : Fin (n + m + 1 + 1)}
    (hS : S ⊆ Ioo i j) (hj : cut n m j = 0) : rp S = ∅ := by
  obtain ⟨j, rfl⟩ := eq_lv hj
  refine eq_empty_of_forall_notMem fun a ha ↦ ?_
  exact (lv_lt_rv _ _).asymm (mem_Ioo.1 (hS (mem_rp.1 ha))).2

theorem lp_eq_empty {S : Finset (Fin (n + m + 1 + 1))} {i j : Fin (n + m + 1 + 1)}
    (hS : S ⊆ Ioo i j) (hi : cut n m i = 1) : lp S = ∅ := by
  obtain ⟨i, rfl⟩ := eq_rv hi
  refine eq_empty_of_forall_notMem fun a ha ↦ ?_
  exact (lv_lt_rv _ _).asymm (mem_Ioo.1 (hS (mem_lp.1 ha))).1

theorem lp_subset {S : Finset (Fin (n + m + 1 + 1))} {i j : Fin (n + m + 1 + 1)}
    (hS : S ⊆ Ioo i j) (hi : cut n m i = 0) (hj : cut n m j = 0) :
    lp S ⊆ Ioo (toL n m i) (toL n m j) := by
  obtain ⟨i, rfl⟩ := eq_lv hi
  obtain ⟨j, rfl⟩ := eq_lv hj
  intro a ha
  rw [toL_lv, toL_lv]
  have h := mem_Ioo.1 (hS (mem_lp.1 ha))
  exact mem_Ioo.2 ⟨lv_lt_iff.1 h.1, lv_lt_iff.1 h.2⟩

theorem rp_subset {S : Finset (Fin (n + m + 1 + 1))} {i j : Fin (n + m + 1 + 1)}
    (hS : S ⊆ Ioo i j) (hi : cut n m i = 1) (hj : cut n m j = 1) :
    rp S ⊆ Ioo (toR n m i) (toR n m j) := by
  obtain ⟨i, rfl⟩ := eq_rv hi
  obtain ⟨j, rfl⟩ := eq_rv hj
  intro a ha
  have h := mem_Ioo.1 (hS (mem_rp.1 ha))
  rw [toR_rv, toR_rv]
  exact mem_Ioo.2 ⟨rv_lt_iff.1 h.1, rv_lt_iff.1 h.2⟩

theorem subset_Ioo_iff {S : Finset (Fin (n + m + 1 + 1))} {i : Fin (n + 1)} {j : Fin (m + 1)} :
    S ⊆ Ioo (lv i) (rv j) ↔ lp S ⊆ Ioi i ∧ rp S ⊆ Iio j := by
  constructor
  · refine fun h ↦ ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · exact mem_Ioi.2 (lv_lt_iff.1 (mem_Ioo.1 (h (mem_lp.1 ha))).1)
    · exact mem_Iio.2 (rv_lt_iff.1 (mem_Ioo.1 (h (mem_rp.1 ha))).2)
  · rintro ⟨h, h'⟩ a ha
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := lv_or_rv a
    · exact mem_Ioo.2 ⟨lv_lt_iff.2 (mem_Ioi.1 (h (mem_lp.2 ha))), lv_lt_rv _ _⟩
    · exact mem_Ioo.2 ⟨lv_lt_rv _ _, rv_lt_iff.2 (mem_Iio.1 (h' (mem_rp.2 ha)))⟩

theorem subset_cut {S : Finset (Fin (n + m + 1 + 1))} {i j : Fin (n + m + 1 + 1)}
    (hS : S ⊆ Ioo i j) (hi : cut n m i = 0) (hj : cut n m j = 1) :
    lp S ⊆ Ioi (toL n m i) ∧ rp S ⊆ Iio (toR n m j) := by
  obtain ⟨i, rfl⟩ := eq_lv hi
  obtain ⟨j, rfl⟩ := eq_rv hj
  rw [toL_lv, toR_rv]
  exact subset_Ioo_iff.1 hS

theorem image_toL {S : Finset (Fin (n + m + 1 + 1))} (h : ∀ s ∈ S, cut n m s = 0) :
    S.image (toL n m) = lp S := by
  ext i
  rw [mem_image, mem_lp]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s, rfl⟩ := eq_lv (h s hs)
    rwa [toL_lv]
  · exact fun hi ↦ ⟨_, hi, toL_lv i⟩

theorem image_toR {S : Finset (Fin (n + m + 1 + 1))} (h : ∀ s ∈ S, cut n m s = 1) :
    S.image (toR n m) = rp S := by
  ext i
  rw [mem_image, mem_rp]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s, rfl⟩ := eq_rv (h s hs)
    rwa [toR_rv]
  · exact fun hi ↦ ⟨_, hi, toR_rv i⟩

end Cut

section Link

variable {n m : ℕ}

/-- Mixed coherences from the vertices of one simplex to those of another, indexed by the parts of
the set of interior vertices. -/
abbrev Link (x : Simplex R (KInj R) n) (z : Simplex R (KInj R) m) : Type :=
  ∀ (i : Fin (n + 1)) (_ : Finset (Fin (n + 1))) (j : Fin (m + 1)) (_ : Finset (Fin (m + 1)))
    (d : ℤ), DGHom R d (x.obj i) (z.obj j)

/-- The equation of the nerve for mixed coherences, at one index. -/
@[expose] def Link.At {x : Simplex R (KInj R) n} {z : Simplex R (KInj R) m} (v : Link x z)
    (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (j : Fin (m + 1)) (S' : Finset (Fin (m + 1)))
    (d : ℤ) : Prop :=
  dgDifferential R d (v i S j S' d) =
    ∑ t ∈ S, ((#S' : ℤ).negOnePow * sg S t) • (v i (S.erase t) j S' (d + 1) -
      mul (tot x i t {s ∈ S | s < t} (-#{s ∈ S | s < t}))
        (v t {s ∈ S | t < s} j S' (-(#{s ∈ S | t < s} + #S'))) (d + 1)) +
    ∑ t ∈ S', sg S' t • (v i S j (S'.erase t) (d + 1) -
      mul (v i S t {s ∈ S' | s < t} (-(#S + #{s ∈ S' | s < t})))
        (tot z t j {s ∈ S' | t < s} (-#{s ∈ S' | t < s})) (d + 1))

/-- The equation of the nerve for mixed coherences. -/
@[expose] def Link.IsCoherent {x : Simplex R (KInj R) n} {z : Simplex R (KInj R) m}
    (v : Link x z) : Prop :=
  ∀ (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (j : Fin (m + 1)) (S' : Finset (Fin (m + 1)))
    (d : ℤ), S ⊆ Ioi i → S' ⊆ Iio j → d + (#S + #S') = 0 → v.At i S j S' d

variable (x : Simplex R (KInj R) n) (z : Simplex R (KInj R) m)

/-- The two simplices, reindexed to all vertices. -/
@[expose] def objAt (i : Fin (n + m + 1 + 1)) : Fin 2 → KInj R
  | 0 => x.obj (toL n m i)
  | 1 => z.obj (toR n m i)

variable {x z}

/-- The coherences on given sides. -/
@[expose] def Link.side (v : Link x z) (i j : Fin (n + m + 1 + 1))
    (S : Finset (Fin (n + m + 1 + 1))) (d : ℤ) :
    ∀ a b : Fin 2, DGHom R d (objAt x z i a) (objAt x z j b)
  | 0, 0 => tot x (toL n m i) (toL n m j) (lp S) d
  | 0, 1 => v (toL n m i) (lp S) (toR n m j) (rp S) d
  | 1, 0 => 0
  | 1, 1 => tot z (toR n m i) (toR n m j) (rp S) d

theorem Link.totalAt_side {v : Link x z} (hv : v.IsCoherent) (i j : Fin (n + m + 1 + 1))
    (S : Finset (Fin (n + m + 1 + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j)
    (hd : d + #S = 0) :
    TotalAt (O := fun i ↦ objAt x z i (cut n m i))
      (fun i j S d ↦ v.side i j S d (cut n m i) (cut n m j)) i j S d := by
  have key : ∀ a b : Fin 2, cut n m i = a → cut n m j = b →
      dgDifferential R d (v.side i j S d a b) =
        ∑ t ∈ S, sg S t • (v.side i j (S.erase t) (d + 1) a b -
          mul (v.side i t {s ∈ S | s < t} (-#{s ∈ S | s < t}) a (cut n m t))
            (v.side t j {s ∈ S | t < s} (-#{s ∈ S | t < s}) (cut n m t) b) (d + 1)) := by
    intro a b ha hb
    have hab : a ≤ b := ha ▸ hb ▸ (cut n m).monotone hij
    rw [sum_cut]
    have hc := card_cut S
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · have h₀ := rp_eq_empty hS hb
        rw [h₀, sum_empty, add_zero]
        refine (d_tot x ((toL n m).monotone hij) (lp_subset hS ha hb)
          (by rw [h₀, card_empty] at hc; omega)).trans (sum_congr rfl fun t _ ↦ ?_)
        rw [cut_lv, sg_lv, h₀, card_empty, Nat.cast_zero, Int.negOnePow_zero, one_mul]
        dsimp only [Link.side, objAt]
        rw [lp_erase_lv, lp_lt_lv, lp_gt_lv, card_lt_lv, card_gt_lv, toL_lv, h₀, card_empty,
          Nat.cast_zero, add_zero]
        rfl
      · have hs := subset_cut hS ha hb
        refine (hv _ _ _ _ d hs.1 hs.2 (by omega)).trans (congrArg₂ (· + ·)
          (sum_congr rfl fun t _ ↦ ?_) (sum_congr rfl fun t _ ↦ ?_))
        · rw [cut_lv, sg_lv]
          dsimp only [Link.side, objAt]
          rw [lp_erase_lv, rp_erase_lv, lp_lt_lv, lp_gt_lv, rp_gt_lv, card_lt_lv, card_gt_lv,
            toL_lv]
          rfl
        · rw [cut_rv, sg_rv]
          dsimp only [Link.side, objAt]
          rw [lp_erase_rv, rp_erase_rv, rp_lt_rv, lp_lt_rv, rp_gt_rv, card_lt_rv, card_gt_rv,
            toR_rv]
          rfl
    · obtain rfl : b = 1 := by omega
      have h₀ := lp_eq_empty hS ha
      rw [h₀, sum_empty, zero_add]
      refine (d_tot z ((toR n m).monotone hij) (rp_subset hS ha hb)
        (by rw [h₀, card_empty] at hc; omega)).trans (sum_congr rfl fun t _ ↦ ?_)
      rw [cut_rv, sg_rv]
      dsimp only [Link.side, objAt]
      rw [rp_erase_rv, rp_lt_rv, rp_gt_rv, card_lt_rv, card_gt_rv, toR_rv, h₀, card_empty,
        Nat.cast_zero, zero_add]
      rfl
  exact key _ _ rfl rfl

theorem Link.side_self (v : Link x z) (i : Fin (n + m + 1 + 1)) (a : Fin 2) :
    v.side i i ∅ 0 a a = dgId R (objAt x z i a) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact (congrArg (fun S ↦ tot x (toL n m i) (toL n m i) S 0) lp_empty).trans (tot_self x _)
  · exact (congrArg (fun S ↦ tot z (toR n m i) (toR n m i) S 0) rp_empty).trans (tot_self z _)

/-- The simplex on the two given simplices and coherent mixed coherences. -/
@[expose] def joined (v : Link x z) (hv : v.IsCoherent) : Simplex R (KInj R) (n + m + 1) :=
  ofTotal (O := fun i ↦ objAt x z i (cut n m i))
    (fun i j S d ↦ v.side i j S d (cut n m i) (cut n m j)) (fun i ↦ v.side_self i _)
    (Link.totalAt_side hv)

/-- The inclusion of the first part. -/
@[expose] def lh (n m : ℕ) : Fin (n + 1) →o Fin (n + m + 1 + 1) where
  toFun := lv
  monotone' _ _ h := h

/-- The inclusion of the second part. -/
@[expose] def rh (n m : ℕ) : Fin (m + 1) →o Fin (n + m + 1 + 1) where
  toFun := rv
  monotone' i j h := by
    have : i.val ≤ j.val := h
    simp only [rv, Fin.mk_le_mk]
    omega

theorem tot_joined (v : Link x z) (hv : v.IsCoherent) {i j : Fin (n + m + 1 + 1)}
    {S : Finset (Fin (n + m + 1 + 1))} {d : ℤ} (hij : i ≤ j) (hS : S ⊆ Ioo i j)
    (hd : d + #S = 0) :
    tot (joined v hv) i j S d = v.side i j S d (cut n m i) (cut n m j) := tot_eq _ hij hS hd

theorem heq_side (v : Link x z) {i j : Fin (n + m + 1 + 1)} (S : Finset (Fin (n + m + 1 + 1)))
    (d : ℤ) {a b : Fin 2} (ha : cut n m i = a) (hb : cut n m j = b) :
    v.side i j S d (cut n m i) (cut n m j) ≍ v.side i j S d a b := by
  subst ha hb
  rfl

theorem joined_cross (v : Link x z) (hv : v.IsCoherent) {i : Fin (n + 1)}
    {S : Finset (Fin (n + 1))} {j : Fin (m + 1)} {S' : Finset (Fin (m + 1))} {d : ℤ}
    (hS : S ⊆ Ioi i) (hS' : S' ⊆ Iio j) (hd : d + (#S + #S') = 0) :
    tot (joined v hv) (lv i) (rv j) (jn S S') d ≍ v i S j S' d := by
  rw [tot_joined v hv (lv_lt_rv i j).le (subset_Ioo_iff.2 (by rw [lp_jn, rp_jn]; exact ⟨hS, hS'⟩))
    (by rw [card_cut, lp_jn, rp_jn]; omega)]
  refine (heq_side v _ d (cut_lv i) (cut_rv j)).trans ?_
  dsimp only [Link.side, objAt]
  rw [toL_lv, toR_rv, lp_jn, rp_jn]

theorem image_lh (T : Finset (Fin (n + 1))) : T.image (lh n m) = jn T ∅ := by
  refine set_ext ?_ ?_
  · ext i
    rw [mem_lp, mem_image, lp_jn]
    exact ⟨fun ⟨a, ha, h⟩ ↦ lv_inj.1 h ▸ ha, fun h ↦ ⟨i, h, rfl⟩⟩
  · rw [rp_jn]
    refine eq_empty_of_forall_notMem fun a ha ↦ ?_
    obtain ⟨b, -, h⟩ := mem_image.1 (mem_rp.1 ha)
    exact lv_ne_rv _ _ h

theorem image_rh (T : Finset (Fin (m + 1))) : T.image (rh n m) = jn ∅ T := by
  refine set_ext ?_ ?_
  · rw [lp_jn]
    refine eq_empty_of_forall_notMem fun a ha ↦ ?_
    obtain ⟨b, -, h⟩ := mem_image.1 (mem_lp.1 ha)
    exact lv_ne_rv _ _ h.symm
  · ext i
    rw [mem_rp, mem_image, rp_jn]
    exact ⟨fun ⟨a, ha, h⟩ ↦ rv_inj.1 h ▸ ha, fun h ↦ ⟨i, h, rfl⟩⟩

theorem tot_left (g : Simplex R (KInj R) (n + m + 1)) {i j : Fin (n + 1)}
    {T : Finset (Fin (n + 1))} (d : ℤ) (hij : i ≤ j) (hT : T ⊆ Ioo i j) :
    tot (g.map (lh n m)) i j T d = tot g (lv i) (lv j) (jn T ∅) d := by
  have hk : Keeps (lh n m) i j T := by
    refine ⟨card_image_of_injective _ fun a b h ↦ lv_inj.1 h, fun a ha ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    have h := mem_Ioo.1 (hT hb)
    exact mem_Ioo.2 ⟨lv_lt_iff.2 h.1, lv_lt_iff.2 h.2⟩
  exact ((tot_map g (lh n m) hij hT).trans (ite_eq_left hk)).trans
    (congrArg (fun S ↦ tot g (lv i) (lv j) S d) (image_lh T))

theorem tot_right (g : Simplex R (KInj R) (n + m + 1)) {i j : Fin (m + 1)}
    {T : Finset (Fin (m + 1))} (d : ℤ) (hij : i ≤ j) (hT : T ⊆ Ioo i j) :
    tot (g.map (rh n m)) i j T d = tot g (rv i) (rv j) (jn ∅ T) d := by
  have hk : Keeps (rh n m) i j T := by
    refine ⟨card_image_of_injective _ fun a b h ↦ rv_inj.1 h, fun a ha ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    have h := mem_Ioo.1 (hT hb)
    exact mem_Ioo.2 ⟨rv_lt_iff.2 h.1, rv_lt_iff.2 h.2⟩
  exact ((tot_map g (rh n m) hij hT).trans (ite_eq_left hk)).trans
    (congrArg (fun S ↦ tot g (rv i) (rv j) S d) (image_rh T))

/-- Two simplices agree if their extended coherences agree. -/
theorem ext_tot {x y : Simplex R (KInj R) n} (ho : x.obj = y.obj)
    (h : ∀ i j S (d : ℤ), i ≤ j → S ⊆ Ioo i j → d + #S = 0 → tot x i j S d ≍ tot y i j S d) :
    x = y :=
  Simplex.ext ho fun i j S d hij hS hd ↦ (heq_of_eq (tot_eq x hij hS hd).symm).trans
    ((h i j S d hij hS hd).trans (heq_of_eq (tot_eq y hij hS hd)))

theorem tot_congr {x y : Simplex R (KInj R) n} (h : x = y) (i j : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (d : ℤ) : tot x i j S d ≍ tot y i j S d := by
  subst h
  rfl

/-- A simplex is determined by its two parts and the mixed coherences. -/
theorem ext_joined {g g' : Simplex R (KInj R) (n + m + 1)}
    (hl : g.map (lh n m) = g'.map (lh n m)) (hr : g.map (rh n m) = g'.map (rh n m))
    (hc : ∀ (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (j : Fin (m + 1))
      (S' : Finset (Fin (m + 1))) (d : ℤ), S ⊆ Ioi i → S' ⊆ Iio j → d + (#S + #S') = 0 →
        tot g (lv i) (rv j) (jn S S') d ≍ tot g' (lv i) (rv j) (jn S S') d) : g = g' := by
  refine ext_tot (funext fun i ↦ ?_) fun i j S d hij hS hd ↦ ?_
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := lv_or_rv i
    · exact congrFun (congrArg Simplex.obj hl) i
    · exact congrFun (congrArg Simplex.obj hr) i
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := lv_or_rv i
    · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := lv_or_rv j
      · have h := lp_subset hS (cut_lv i) (cut_lv j)
        rw [toL_lv, toL_lv] at h
        have hS' : S = jn (lp S) ∅ := by
          rw [← rp_eq_empty hS (cut_lv j), jn_lp_rp]
        rw [hS']
        exact (heq_of_eq (tot_left g d hij h).symm).trans
          ((tot_congr hl i j _ d).trans (heq_of_eq (tot_left g' d hij h)))
      · rw [← jn_lp_rp S]
        rw [← jn_lp_rp S] at hS hd
        have h := subset_Ioo_iff.1 hS
        rw [lp_jn, rp_jn] at h
        exact hc i _ j _ d h.1 h.2 (by rw [card_cut, lp_jn, rp_jn] at hd; omega)
    · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := lv_or_rv j
      · exact absurd hij (lv_lt_rv _ _).not_ge
      · have h := rp_subset hS (cut_rv i) (cut_rv j)
        rw [toR_rv, toR_rv] at h
        have hS' : S = jn ∅ (rp S) := by
          rw [← lp_eq_empty hS (cut_rv i), jn_lp_rp]
        rw [hS']
        have hij' : i ≤ j := not_lt.1 fun h' ↦ (rv_lt_iff.2 h').not_ge hij
        exact (heq_of_eq (tot_right g d hij' h).symm).trans
          ((tot_congr hr i j _ d).trans (heq_of_eq (tot_right g' d hij' h)))

theorem objAt_lv (x : Simplex R (KInj R) n) (z : Simplex R (KInj R) m) (i : Fin (n + 1)) :
    objAt x z (lv i) (cut n m (lv i)) = x.obj i :=
  (congrArg (objAt x z (lv i)) (cut_lv i)).trans (congrArg x.obj (toL_lv i))

theorem objAt_rv (x : Simplex R (KInj R) n) (z : Simplex R (KInj R) m) (i : Fin (m + 1)) :
    objAt x z (rv i) (cut n m (rv i)) = z.obj i :=
  (congrArg (objAt x z (rv i)) (cut_rv i)).trans (congrArg z.obj (toR_rv i))

theorem joined_left (v : Link x z) (hv : v.IsCoherent) : (joined v hv).map (lh n m) = x := by
  refine ext_tot (funext fun i ↦ objAt_lv x z i) fun i j S d hij hS hd ↦ ?_
  have hS' : (jn S ∅ : Finset (Fin (n + m + 1 + 1))) ⊆ Ioo (lv i) (lv j) := by
    rw [← image_lh]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    have h := mem_Ioo.1 (hS hb)
    exact mem_Ioo.2 ⟨lv_lt_iff.2 h.1, lv_lt_iff.2 h.2⟩
  refine (heq_of_eq ((tot_left _ d hij hS).trans (tot_joined v hv (show lv i ≤ lv j from hij) hS'
    (by rw [card_cut, lp_jn, rp_jn, card_empty]; omega)))).trans
    ((heq_side v _ d (cut_lv i) (cut_lv j)).trans ?_)
  dsimp only [Link.side, objAt]
  rw [toL_lv, toL_lv, lp_jn]

theorem joined_right (v : Link x z) (hv : v.IsCoherent) : (joined v hv).map (rh n m) = z := by
  refine ext_tot (funext fun i ↦ objAt_rv x z i) fun i j S d hij hS hd ↦ ?_
  have hS' : (jn ∅ S : Finset (Fin (n + m + 1 + 1))) ⊆ Ioo (rv i) (rv j) := by
    rw [← image_rh]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    have h := mem_Ioo.1 (hS hb)
    exact mem_Ioo.2 ⟨rv_lt_iff.2 h.1, rv_lt_iff.2 h.2⟩
  refine (heq_of_eq ((tot_right _ d hij hS).trans (tot_joined v hv
    ((rh n m).monotone hij) hS'
    (by rw [card_cut, lp_jn, rp_jn, card_empty]; omega)))).trans
    ((heq_side v _ d (cut_rv i) (cut_rv j)).trans ?_)
  dsimp only [Link.side, objAt]
  rw [toR_rv, toR_rv, rp_jn]

/-- The mixed coherences of a simplex cut in two parts. -/
@[expose] def unlink (g : Simplex R (KInj R) (n + m + 1)) :
    Link (g.map (lh n m)) (g.map (rh n m)) :=
  fun i S j S' d ↦ tot g (lv i) (rv j) (jn S S') d

theorem jn_erase_lv (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) (t : Fin (n + 1)) :
    (jn S S').erase (lv t) = jn (S.erase t) S' :=
  set_ext (by rw [lp_erase_lv, lp_jn, lp_jn]) (by rw [rp_erase_lv, rp_jn, rp_jn])

theorem jn_erase_rv (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) (t : Fin (m + 1)) :
    (jn S S').erase (rv t) = jn S (S'.erase t) :=
  set_ext (by rw [lp_erase_rv, lp_jn, lp_jn]) (by rw [rp_erase_rv, rp_jn, rp_jn])

theorem jn_lt_lv (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) (t : Fin (n + 1)) :
    ({s ∈ jn S S' | s < lv t} : Finset (Fin (n + m + 1 + 1))) = jn {s ∈ S | s < t} ∅ :=
  set_ext (by rw [lp_lt_lv, lp_jn, lp_jn]) (by rw [rp_lt_lv, rp_jn])

theorem jn_gt_lv (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) (t : Fin (n + 1)) :
    ({s ∈ jn S S' | lv t < s} : Finset (Fin (n + m + 1 + 1))) = jn {s ∈ S | t < s} S' :=
  set_ext (by rw [lp_gt_lv, lp_jn, lp_jn]) (by rw [rp_gt_lv, rp_jn, rp_jn])

theorem jn_lt_rv (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) (t : Fin (m + 1)) :
    ({s ∈ jn S S' | s < rv t} : Finset (Fin (n + m + 1 + 1))) = jn S {s ∈ S' | s < t} :=
  set_ext (by rw [lp_lt_rv, lp_jn, lp_jn]) (by rw [rp_lt_rv, rp_jn, rp_jn])

theorem jn_gt_rv (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) (t : Fin (m + 1)) :
    ({s ∈ jn S S' | rv t < s} : Finset (Fin (n + m + 1 + 1))) = jn ∅ {s ∈ S' | t < s} :=
  set_ext (by rw [lp_gt_rv, lp_jn]) (by rw [rp_gt_rv, rp_jn, rp_jn])

theorem card_jn (S : Finset (Fin (n + 1))) (S' : Finset (Fin (m + 1))) :
    (#(jn S S' : Finset (Fin (n + m + 1 + 1))) : ℤ) = #S + #S' := by
  rw [card_cut, lp_jn, rp_jn, Nat.cast_add]

theorem card_jn_left (S : Finset (Fin (n + 1))) :
    (#(jn S ∅ : Finset (Fin (n + m + 1 + 1))) : ℤ) = #S := by
  rw [card_jn, card_empty, Nat.cast_zero, add_zero]

theorem card_jn_right (S' : Finset (Fin (m + 1))) :
    (#(jn ∅ S' : Finset (Fin (n + m + 1 + 1))) : ℤ) = #S' := by
  rw [card_jn, card_empty, Nat.cast_zero, zero_add]

theorem unlink_isCoherent (g : Simplex R (KInj R) (n + m + 1)) : (unlink g).IsCoherent := by
  intro i S j S' d hS hS' hd
  have h := d_tot g (lv_lt_rv i j).le (S := jn S S') (d := d)
    (subset_Ioo_iff.2 (by rw [lp_jn, rp_jn]; exact ⟨hS, hS'⟩)) (by rw [card_jn]; omega)
  rw [TotalAt, sum_cut, lp_jn, rp_jn] at h
  refine h.trans (congrArg₂ (· + ·) (sum_congr rfl fun t ht ↦ ?_) (sum_congr rfl fun t ht ↦ ?_))
  · have e := tot_left g (-#{s ∈ S | s < t}) (mem_Ioi.1 (hS ht)).le
      (T := {s ∈ S | s < t}) fun a ha ↦
        mem_Ioo.2 ⟨mem_Ioi.1 (hS (mem_filter.1 ha).1), (mem_filter.1 ha).2⟩
    rw [e, sg_lv, lp_jn, rp_jn, jn_erase_lv, jn_lt_lv, jn_gt_lv, card_jn_left, card_jn]
    rfl
  · have e := tot_right g (-#{s ∈ S' | t < s}) (mem_Iio.1 (hS' ht)).le
      (T := {s ∈ S' | t < s}) fun a ha ↦
        mem_Ioo.2 ⟨(mem_filter.1 ha).2, mem_Iio.1 (hS' (mem_filter.1 ha).1)⟩
    rw [e, sg_rv, rp_jn, jn_erase_rv, jn_lt_rv, jn_gt_rv, card_jn_right, card_jn]
    rfl

theorem joined_unlink (g : Simplex R (KInj R) (n + m + 1)) :
    joined (unlink g) (unlink_isCoherent g) = g :=
  ext_joined (joined_left _ _) (joined_right _ _) fun _ _ _ _ _ hS hS' hd ↦
    joined_cross (unlink g) (unlink_isCoherent g) hS hS' hd

end Link

section Star

variable {n m n' m' : ℕ}

/-- A monotone map carries the vertices `S` injectively to vertices after the image of `i`. -/
@[expose] def KeepsFrom (α : Fin (n' + 1) →o Fin (n + 1)) (i : Fin (n' + 1))
    (S : Finset (Fin (n' + 1))) : Prop :=
  #(S.image α) = #S ∧ S.image α ⊆ Ioi (α i)

instance decidableKeepsFrom (α : Fin (n' + 1) →o Fin (n + 1)) (i : Fin (n' + 1))
    (S : Finset (Fin (n' + 1))) : Decidable (KeepsFrom α i S) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The monotone map given on the two parts. -/
@[expose] def star (α : Fin (n' + 1) →o Fin (n + 1)) (β : Fin (m' + 1) →o Fin (m + 1)) :
    Fin (n' + m' + 1 + 1) →o Fin (n + m + 1 + 1) where
  toFun i := if i.val < n' + 1 then lv (α (toL n' m' i)) else rv (β (toR n' m' i))
  monotone' i j h := by
    have h₀ : i.val ≤ j.val := h
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact α.monotone ((toL n' m').monotone h)
    · exact (lv_lt_rv _ _).le
    · omega
    · exact (rh n m).monotone (β.monotone ((toR n' m').monotone h))

variable (α : Fin (n' + 1) →o Fin (n + 1)) (β : Fin (m' + 1) →o Fin (m + 1))

theorem star_lv (i : Fin (n' + 1)) : star α β (lv i) = lv (α i) :=
  (ite_eq_left (show (lv i : Fin (n' + m' + 1 + 1)).val < n' + 1 from i.isLt)).trans
    (congrArg (fun a ↦ lv (α a)) (toL_lv i))

theorem star_rv (j : Fin (m' + 1)) : star α β (rv j) = rv (β j) :=
  (ite_eq_right (show ¬ n' + 1 + j.val < n' + 1 by omega)).trans
    (congrArg (fun a ↦ rv (β a)) (toR_rv j))

theorem star_comp_lh : (star α β).comp (lh n' m') = (lh n m).comp α :=
  OrderHom.ext _ _ (funext fun i ↦ star_lv α β i)

theorem star_comp_rh : (star α β).comp (rh n' m') = (rh n m).comp β :=
  OrderHom.ext _ _ (funext fun i ↦ star_rv α β i)

theorem image_star (S : Finset (Fin (n' + 1))) (S' : Finset (Fin (m' + 1))) :
    (jn S S').image (star α β) = jn (S.image α) (S'.image β) := by
  refine set_ext ?_ ?_
  · ext a
    rw [lp_jn, mem_lp, mem_image, mem_image]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := lv_or_rv b
      · rw [star_lv] at h
        exact ⟨b, lv_mem_jn.1 hb, lv_inj.1 h⟩
      · rw [star_rv] at h
        exact absurd h.symm (lv_ne_rv _ _)
    · rintro ⟨b, hb, rfl⟩
      exact ⟨lv b, lv_mem_jn.2 hb, star_lv α β b⟩
  · ext a
    rw [rp_jn, mem_rp, mem_image, mem_image]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := lv_or_rv b
      · rw [star_lv] at h
        exact absurd h (lv_ne_rv _ _)
      · rw [star_rv] at h
        exact ⟨b, rv_mem_jn.1 hb, rv_inj.1 h⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨rv b, rv_mem_jn.2 hb, star_rv α β b⟩

theorem keeps_star (i : Fin (n' + 1)) (S : Finset (Fin (n' + 1))) (j : Fin (m' + 1))
    (S' : Finset (Fin (m' + 1))) : Keeps (star α β) (lv i) (rv j) (jn S S') ↔
      KeepsFrom α i S ∧ KeepsTo β j S' := by
  have h₁ : #(S.image α) ≤ #S := card_image_le
  have h₂ : #(S'.image β) ≤ #S' := card_image_le
  rw [Keeps, KeepsFrom, KeepsTo, image_star, star_lv, star_rv, subset_Ioo_iff, lp_jn, rp_jn,
    card_cut, card_cut, lp_jn, rp_jn, lp_jn, rp_jn]
  constructor
  · rintro ⟨h, h', h''⟩
    exact ⟨⟨by omega, h'⟩, by omega, h''⟩
  · rintro ⟨⟨h, h'⟩, h₃, h''⟩
    exact ⟨by omega, h', h''⟩

theorem tot_heq {k : ℕ} (g : Simplex R (KInj R) k) {i i' j j' : Fin (k + 1)}
    {S S' : Finset (Fin (k + 1))} (d : ℤ) (hi : i = i') (hj : j = j') (hS : S = S') :
    tot g i j S d ≍ tot g i' j' S' d := by
  subst hi hj hS
  rfl

theorem zero_heq {X X' Y Y' : KInj R} (d : ℤ) (h : X = X') (h' : Y = Y') :
    (0 : DGHom R d X Y) ≍ (0 : DGHom R d X' Y') := by
  subst h h'
  rfl

/-- Reindexing a joined simplex. -/
theorem joined_map {x : Simplex R (KInj R) n} {z : Simplex R (KInj R) m} (v : Link x z)
    (hv : v.IsCoherent) {x' : Simplex R (KInj R) n'} {z' : Simplex R (KInj R) m'}
    (v' : Link x' z') (hv' : v'.IsCoherent) (hx : x.map α = x') (hz : z.map β = z')
    (h : ∀ (i : Fin (n' + 1)) (S : Finset (Fin (n' + 1))) (j : Fin (m' + 1))
      (S' : Finset (Fin (m' + 1))) (d : ℤ), S ⊆ Ioi i → S' ⊆ Iio j → d + (#S + #S') = 0 →
        v' i S j S' d ≍ if KeepsFrom α i S ∧ KeepsTo β j S' then
          v (α i) (S.image α) (β j) (S'.image β) d else 0) :
    (joined v hv).map (star α β) = joined v' hv' := by
  subst hx hz
  refine ext_joined ?_ ?_ fun i S j S' d hS hS' hd ↦ ?_
  · rw [joined_left, Simplex.map_map, star_comp_lh, ← Simplex.map_map, joined_left]
  · rw [joined_right, Simplex.map_map, star_comp_rh, ← Simplex.map_map, joined_right]
  · refine HEq.trans ?_ (joined_cross v' hv' hS hS' hd).symm
    refine HEq.trans ?_ (h i S j S' d hS hS' hd).symm
    refine (heq_of_eq (tot_map (joined v hv) (star α β) (lv_lt_rv i j).le
      (subset_Ioo_iff.2 (by rw [lp_jn, rp_jn]; exact ⟨hS, hS'⟩)))).trans ?_
    by_cases hk : KeepsFrom α i S ∧ KeepsTo β j S'
    · rw [ite_eq_left ((keeps_star α β i S j S').2 hk), ite_eq_left hk]
      refine (tot_heq _ d (star_lv α β i) (star_rv α β j) (image_star α β S S')).trans ?_
      exact joined_cross v hv hk.1.2 hk.2.2 (by rw [hk.1.1, hk.2.1]; exact hd)
    · rw [ite_eq_right fun h ↦ hk ((keeps_star α β i S j S').1 h), ite_eq_right hk]
      exact zero_heq d ((congrArg (joined v hv).obj (star_lv α β i)).trans (objAt_lv x z _))
        ((congrArg (joined v hv).obj (star_rv α β j)).trans (objAt_rv x z _))

end Star

end Masullo.Complete.EInfinity.Holim.Splice

open CategoryTheory Finset TauCeti TauCeti.DGNerve Simplicial SSet Opposite

namespace Masullo.Complete.EInfinity.Holim.Splice

variable {R : Type} [CommRing R]

section Join

variable {n m n' m' : ℕ}

theorem inl_stdSimplexIso (n m : ℕ) :
    join.inl Δ[n] Δ[m] ≫ (join.stdSimplexIso.{1} n m).hom =
      stdSimplex.map (SimplexCategory.mkHom (lh n m)) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [join.yonedaEquiv_inl_comp_stdSimplexIso_hom]
  rfl

theorem inr_stdSimplexIso (n m : ℕ) :
    join.inr Δ[n] Δ[m] ≫ (join.stdSimplexIso.{1} n m).hom =
      stdSimplex.map (SimplexCategory.mkHom (rh n m)) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  rw [join.yonedaEquiv_inr_comp_stdSimplexIso_hom]
  rfl

theorem map_stdSimplexIso (α : ⦋n'⦌ ⟶ ⦋n⦌) (β : ⦋m'⦌ ⟶ ⦋m⦌) :
    join.map (stdSimplex.map α) (stdSimplex.map β) ≫ (join.stdSimplexIso.{1} n m).hom =
      (join.stdSimplexIso n' m').hom ≫
        stdSimplex.map (SimplexCategory.mkHom (star α.toOrderHom β.toOrderHom)) := by
  refine join.hom_ext_stdSimplex ?_ ?_
  · rw [join.inl_map_assoc, inl_stdSimplexIso, ← Category.assoc, inl_stdSimplexIso,
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f ↦ stdSimplex.map (SimplexCategory.mkHom f))
      (star_comp_lh α.toOrderHom β.toOrderHom).symm
  · rw [join.inr_map_assoc, inr_stdSimplexIso, ← Category.assoc, inr_stdSimplexIso,
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f ↦ stdSimplex.map (SimplexCategory.mkHom f))
      (star_comp_rh α.toOrderHom β.toOrderHom).symm

theorem yonedaEquiv_symm_map {X : SSet.{1}} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    stdSimplex.map f ≫ yonedaEquiv.symm x = yonedaEquiv.symm (X.map f.op x) := by
  refine yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]

/-- The map from a standard simplex given by a simplex of the nerve. -/
@[expose] def cell (g : Simplex R (KInj R) n) : Δ[n] ⟶ dgNerve R (KInj R) := yonedaEquiv.symm g

theorem yonedaEquiv_cell (g : Simplex R (KInj R) n) : yonedaEquiv (cell g) = g :=
  yonedaEquiv.apply_symm_apply _

theorem cell_yonedaEquiv (f : Δ[n] ⟶ dgNerve R (KInj R)) : cell (yonedaEquiv f) = f :=
  yonedaEquiv.symm_apply_apply _

theorem map_cell (f : ⦋m⦌ ⟶ ⦋n⦌) (g : Simplex R (KInj R) n) :
    stdSimplex.map f ≫ cell g = cell (g.map f.toOrderHom) := yonedaEquiv_symm_map f _

/-- The simplex of the nerve given by a map from the join of two simplices. -/
@[expose] def ofJoin (τ : join Δ[n] Δ[m] ⟶ dgNerve R (KInj R)) : Simplex R (KInj R) (n + m + 1) :=
  yonedaEquiv ((join.stdSimplexIso n m).inv ≫ τ)

/-- The map from the join of two simplices given by a simplex of the nerve. -/
@[expose] def toJoin (g : Simplex R (KInj R) (n + m + 1)) :
    join Δ[n] Δ[m] ⟶ dgNerve R (KInj R) :=
  (join.stdSimplexIso n m).hom ≫ cell g

theorem ofJoin_toJoin (g : Simplex R (KInj R) (n + m + 1)) : ofJoin (toJoin g) = g := by
  rw [ofJoin, toJoin, Iso.inv_hom_id_assoc, yonedaEquiv_cell]

theorem toJoin_ofJoin (τ : join Δ[n] Δ[m] ⟶ dgNerve R (KInj R)) : toJoin (ofJoin τ) = τ := by
  rw [toJoin, ofJoin, cell_yonedaEquiv, Iso.hom_inv_id_assoc]

theorem ofJoin_injective : Function.Injective
    (ofJoin : (join Δ[n] Δ[m] ⟶ dgNerve R (KInj R)) → Simplex R (KInj R) (n + m + 1)) :=
  Function.LeftInverse.injective toJoin_ofJoin

theorem map_toJoin (α : ⦋n'⦌ ⟶ ⦋n⦌) (β : ⦋m'⦌ ⟶ ⦋m⦌) (g : Simplex R (KInj R) (n + m + 1)) :
    join.map (stdSimplex.map α) (stdSimplex.map β) ≫ toJoin g =
      toJoin (g.map (star α.toOrderHom β.toOrderHom)) := by
  rw [toJoin, ← Category.assoc, map_stdSimplexIso, Category.assoc, map_cell]
  rfl

theorem ofJoin_map (α : ⦋n'⦌ ⟶ ⦋n⦌) (β : ⦋m'⦌ ⟶ ⦋m⦌)
    (τ : join Δ[n] Δ[m] ⟶ dgNerve R (KInj R)) :
    ofJoin (join.map (stdSimplex.map α) (stdSimplex.map β) ≫ τ) =
      (ofJoin τ).map (star α.toOrderHom β.toOrderHom) := by
  rw [← toJoin_ofJoin τ, map_toJoin, ofJoin_toJoin, ofJoin_toJoin]

theorem inl_toJoin (g : Simplex R (KInj R) (n + m + 1)) :
    join.inl Δ[n] Δ[m] ≫ toJoin g =
      cell (g.map (lh n m)) := by
  rw [toJoin, ← Category.assoc, inl_stdSimplexIso, map_cell]
  rfl

theorem inr_toJoin (g : Simplex R (KInj R) (n + m + 1)) :
    join.inr Δ[n] Δ[m] ≫ toJoin g =
      cell (g.map (rh n m)) := by
  rw [toJoin, ← Category.assoc, inr_stdSimplexIso, map_cell]
  rfl

theorem ofJoin_left (τ : join Δ[n] Δ[m] ⟶ dgNerve R (KInj R)) :
    (ofJoin τ).map (lh n m) = yonedaEquiv (join.inl Δ[n] Δ[m] ≫ τ) := by
  conv_rhs => rw [← toJoin_ofJoin τ, inl_toJoin, yonedaEquiv_cell]

theorem ofJoin_right (τ : join Δ[n] Δ[m] ⟶ dgNerve R (KInj R)) :
    (ofJoin τ).map (rh n m) = yonedaEquiv (join.inr Δ[n] Δ[m] ≫ τ) := by
  conv_rhs => rw [← toJoin_ofJoin τ, inr_toJoin, yonedaEquiv_cell]

theorem star_id : star (OrderHom.id : Fin (n + 1) →o Fin (n + 1))
    (OrderHom.id : Fin (m + 1) →o Fin (m + 1)) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun i ↦ ?_)
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := lv_or_rv i
  · exact star_lv _ _ i
  · exact star_rv _ _ i

end Join

section Assemble

variable {n : ℕ} {K : SSet.{1}}

/-- The simplices of a map from the join of a simplex and a simplicial set. -/
@[expose] def part (τ : join Δ[n] K ⟶ dgNerve R (KInj R)) {k : ℕ} (κ : K _⦋k⦌) :
    Simplex R (KInj R) (n + k + 1) :=
  ofJoin (join.map (𝟙 Δ[n]) (yonedaEquiv.symm κ) ≫ τ)

theorem part_right (τ : join Δ[n] K ⟶ dgNerve R (KInj R)) {k : ℕ} (κ : K _⦋k⦌) :
    (part τ κ).map (rh n k) = (join.inr Δ[n] K ≫ τ).app _ κ := by
  rw [part, ofJoin_right, join.inr_map_assoc]
  exact (yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv.apply_symm_apply κ))

theorem part_left (τ : join Δ[n] K ⟶ dgNerve R (KInj R)) {k : ℕ} (κ : K _⦋k⦌) :
    (part τ κ).map (lh n k) = yonedaEquiv (join.inl Δ[n] K ≫ τ) := by
  rw [part, ofJoin_left, join.inl_map_assoc, Category.id_comp]

/-- Two maps from a join agree if they agree on the simplex and have the same parts. -/
theorem ext_part {τ τ' : join Δ[n] K ⟶ dgNerve R (KInj R)}
    (h₀ : join.inl Δ[n] K ≫ τ = join.inl Δ[n] K ≫ τ')
    (h : ∀ (k : ℕ) (κ : K _⦋k⦌), part τ κ = part τ' κ) : τ = τ' := by
  have e : (coslice.homEquiv (p := join.inl Δ[n] K ≫ τ')).symm ⟨τ, h₀⟩ =
      coslice.homEquiv.symm ⟨τ', rfl⟩ := by
    ext ⟨⟨k⟩⟩ κ
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    exact (coslice.homEquiv_symm_app_coe ⟨τ, h₀⟩ κ).trans
      ((ofJoin_injective (h k κ)).trans (coslice.homEquiv_symm_app_coe ⟨τ', rfl⟩ κ).symm)
  exact congrArg Subtype.val (coslice.homEquiv.symm.injective e)

theorem part_map (τ : join Δ[n] K ⟶ dgNerve R (KInj R)) {k l n' : ℕ} (α : ⦋n'⦌ ⟶ ⦋n⦌)
    (β : ⦋l⦌ ⟶ ⦋k⦌) (κ : K _⦋k⦌) :
    part (join.map (stdSimplex.map α) (𝟙 K) ≫ τ) (K.map β.op κ) =
      (part τ κ).map (star α.toOrderHom β.toOrderHom) := by
  rw [part, part, ← ofJoin_map, ← yonedaEquiv_symm_map, ← join.map_comp_assoc,
    ← join.map_comp_assoc, Category.id_comp, Category.comp_id, Category.comp_id]

theorem part_reindex (τ : join Δ[n] K ⟶ dgNerve R (KInj R)) {k l : ℕ}
    (β : ⦋l⦌ ⟶ ⦋k⦌) (κ : K _⦋k⦌) :
    part τ (K.map β.op κ) = (part τ κ).map (star OrderHom.id β.toOrderHom) := by
  have := part_map τ (𝟙 _) β κ
  rwa [CategoryTheory.Functor.map_id, join.map_id, Category.id_comp] at this

/-- The map from a join with given parts. -/
@[expose] def assemble (x : Simplex R (KInj R) n)
    (G : ∀ {k : ℕ}, K _⦋k⦌ → Simplex R (KInj R) (n + k + 1))
    (h₀ : ∀ {k : ℕ} (κ : K _⦋k⦌), (G κ).map (lh n k) = x)
    (h : ∀ {k l : ℕ} (β : ⦋l⦌ ⟶ ⦋k⦌) (κ : K _⦋k⦌),
      G (K.map β.op κ) = (G κ).map (star OrderHom.id β.toOrderHom)) :
    join Δ[n] K ⟶ dgNerve R (KInj R) :=
  (coslice.homEquiv (p := cell x)
    { app := fun Δ ↦ TypeCat.ofHom fun κ ↦ coslice.objEquiv.symm ⟨toJoin (G (k := Δ.unop.len) κ), by
        refine (inl_toJoin _).trans ?_
        rw [h₀]⟩
      naturality := fun Δ Δ' f ↦ by
        ext κ
        refine coslice.objEquiv.injective (Subtype.ext ?_)
        refine Eq.trans ?_ (coslice.objEquiv_map_coe f _).symm
        refine (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).trans
          (Eq.trans ?_ (congrArg (fun t ↦ join.map (𝟙 _) (stdSimplex.map f.unop) ≫ Subtype.val t)
            (Equiv.apply_symm_apply _ _)).symm)
        have e := map_toJoin (𝟙 _) f.unop (G (k := Δ.unop.len) κ)
        rw [CategoryTheory.Functor.map_id] at e
        exact (congrArg toJoin (h f.unop κ)).trans e.symm }).val

theorem part_assemble (x : Simplex R (KInj R) n)
    (G : ∀ {k : ℕ}, K _⦋k⦌ → Simplex R (KInj R) (n + k + 1))
    (h₀ : ∀ {k : ℕ} (κ : K _⦋k⦌), (G κ).map (lh n k) = x)
    (h : ∀ {k l : ℕ} (β : ⦋l⦌ ⟶ ⦋k⦌) (κ : K _⦋k⦌),
      G (K.map β.op κ) = (G κ).map (star OrderHom.id β.toOrderHom)) {k : ℕ} (κ : K _⦋k⦌) :
    part (assemble x G h₀ h) κ = G κ := by
  rw [part, assemble, ← coslice.objEquiv_app_coe]
  exact (congrArg (fun t ↦ ofJoin (Subtype.val t)) (Equiv.apply_symm_apply _ _)).trans
    (ofJoin_toJoin _)

theorem inl_assemble (x : Simplex R (KInj R) n)
    (G : ∀ {k : ℕ}, K _⦋k⦌ → Simplex R (KInj R) (n + k + 1))
    (h₀ : ∀ {k : ℕ} (κ : K _⦋k⦌), (G κ).map (lh n k) = x)
    (h : ∀ {k l : ℕ} (β : ⦋l⦌ ⟶ ⦋k⦌) (κ : K _⦋k⦌),
      G (K.map β.op κ) = (G κ).map (star OrderHom.id β.toOrderHom)) :
    join.inl Δ[n] K ≫ assemble x G h₀ h = cell x := (coslice.homEquiv _).property

theorem inr_assemble_app (x : Simplex R (KInj R) n)
    (G : ∀ {k : ℕ}, K _⦋k⦌ → Simplex R (KInj R) (n + k + 1))
    (h₀ : ∀ {k : ℕ} (κ : K _⦋k⦌), (G κ).map (lh n k) = x)
    (h : ∀ {k l : ℕ} (β : ⦋l⦌ ⟶ ⦋k⦌) (κ : K _⦋k⦌),
      G (K.map β.op κ) = (G κ).map (star OrderHom.id β.toOrderHom)) {k : ℕ} (κ : K _⦋k⦌) :
    (join.inr Δ[n] K ≫ assemble x G h₀ h).app _ κ = (G κ).map (rh n k) := by
  rw [← part_right, part_assemble]

/-- An edge cut in its two vertices is the edge of its mixed coherence. -/
theorem eq_edge_of_heq (g : Simplex R (KInj R) (0 + 0 + 1)) {X Y : KInj R} (f : dgCycles R X Y)
    (h₀ : g.obj (lv 0) = X) (h₁ : g.obj (rv 0) = Y) (h : tot g (lv 0) (rv 0) (jn ∅ ∅) 0 ≍ f.val) :
    g = Simplex.edge f := by
  subst h₀ h₁
  have h' : jn (n := 0) (m := 0) ∅ ∅ = ∅ := by decide
  rw [h', tot_eq g (lv_lt_rv _ _).le (empty_subset _) (by simp)] at h
  exact (Simplex.eq_edge g).trans (congrArg Simplex.edge (Subtype.ext (eq_of_heq h)))

end Assemble

end Splice

open Splice

attribute [local instance] uliftCategory

namespace Diagram

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J] (D : Diagram R J)

/-- The string of a simplex of the nerve of a lifted category. -/
abbrev down {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) : ComposableArrows J k :=
  (show ComposableArrows (ULift.{1} J) k from κ) ⋙ ULift.downFunctor

/-- The map from the nerve of the index category given by a coherent diagram.

Paper: Complete, I.1.6.4.3, p. 46. -/
@[expose] def toNerve : nerve (ULift.{1} J) ⟶ dgNerve R (KInj R) where
  app Δ := TypeCat.ofHom fun κ ↦ D.simplex (down (k := Δ.unop.len) κ)
  naturality Δ Δ' f := by
    ext κ
    exact (D.simplex_map (down (k := Δ.unop.len) κ) f.unop.toOrderHom).symm

theorem toNerve_app {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) :
    D.toNerve.app _ κ = D.simplex (down κ) := rfl

/-- Restriction of diagrams is precomposition with the map of nerves. -/
theorem toNerve_comap {J' : Type} [Category.{0} J'] (u : J' ⥤ J) :
    (D.comap u).toNerve =
      nerveMap (ULift.downFunctor ⋙ u ⋙ ULift.upFunctor : ULift.{1} J' ⥤ ULift.{1} J) ≫
        D.toNerve := rfl

/-- The homotopy limit of a coherent diagram, as an object. -/
abbrev limit : KInj R := D.holim D.isKInjective_lim

/-- The projections of the homotopy limit. -/
abbrev pr {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
    (d : ℤ) : DGHom R d D.limit (D.X (κ.obj j)) := D.proj D.isKInjective_lim κ j S d

/-- The equation of the nerve for the projections. -/
theorem pr_d {k : ℕ} (κ : ComposableArrows J k) {j : Fin (k + 1)} {S : Finset (Fin (k + 1))}
    {d : ℤ} (hS : S ⊆ Iio j) (hd : d + #S = 0) :
    dgDifferential R d (D.pr κ j S d) = ∑ t ∈ S, sg S t • (D.pr κ j (S.erase t) (d + 1) -
      mul (Z := D.X (κ.obj j)) (D.pr κ t {s ∈ S | s < t} (-#{s ∈ S | s < t}))
        (tot (D.simplex κ) t j {s ∈ S | t < s} (-#{s ∈ S | t < s})) (d + 1)) := by
  rw [← sum_attach S]
  refine (D.proj_d D.isKInjective_lim κ j S d hS hd).trans (sum_congr rfl fun t _ ↦ ?_)
  have hc := Finset.card_filter_lt_add_card_filter_gt_add_one t.property
  have e := tot_eq (D.simplex κ) (mem_Iio.1 (hS t.property)).le
    (fun s hs ↦ mem_Ioo.2 ⟨(mem_filter.1 hs).2, mem_Iio.1 (hS (mem_filter.1 hs).1)⟩)
    (neg_add_cancel (#{s ∈ S | t.val < s} : ℤ))
  refine congrArg (fun z ↦ sg S t.val • (D.pr κ j (S.erase t.val) (d + 1) - z)) ?_
  refine Eq.trans ?_ (mul_eq (Y := D.X (κ.obj t.val)) (Z := D.X (κ.obj j)) _ _ (by omega)).symm
  rw [neg_mul_neg]
  exact congrArg (fun z : DGHom R (-#{s ∈ S | t.val < s}) (D.X (κ.obj t.val)) (D.X (κ.obj j)) ↦
    (#{s ∈ S | s < t.val} * #{s ∈ S | t.val < s} : ℤ).negOnePow •
      dgComp R (D.pr κ t.val {s ∈ S | s < t.val} (-#{s ∈ S | s < t.val})) z (by omega)) e.symm

/-- The projections from the homotopy limit as mixed coherences. -/
@[expose] def projLink {k : ℕ} (κ : ComposableArrows J k) :
    Link (Simplex.vertex (R := R) D.limit) (D.simplex κ) :=
  fun _ S j S' d ↦ if S = ∅ then D.pr κ j S' d else 0

theorem projLink_empty {k : ℕ} (κ : ComposableArrows J k) (i : Fin (0 + 1)) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) : D.projLink κ i ∅ j S d = D.pr κ j S d := ite_eq_left rfl

theorem eq_empty_of_subset_Ioi {S : Finset (Fin 1)} {i : Fin 1} (h : S ⊆ Ioi i) : S = ∅ :=
  eq_empty_of_forall_notMem fun a ha ↦ by
    have := mem_Ioi.1 (h ha)
    omega

theorem projLink_isCoherent {k : ℕ} (κ : ComposableArrows J k) : (D.projLink κ).IsCoherent := by
  intro i S j S' d hS hS' hd
  obtain rfl := eq_empty_of_subset_Ioi hS
  rw [card_empty, Nat.cast_zero, zero_add] at hd
  rw [Link.At, sum_empty, zero_add]
  rw [D.projLink_empty]
  refine (D.pr_d κ hS' hd).trans (sum_congr rfl fun t _ ↦ ?_)
  rw [card_empty, Nat.cast_zero, zero_add, D.projLink_empty, D.projLink_empty]
  rfl

theorem projLink_pull {k l : ℕ} (κ : ComposableArrows J k) (β : Fin (l + 1) →o Fin (k + 1)) :
    joined (D.projLink (pull κ β)) (D.projLink_isCoherent _) =
      (joined (D.projLink κ) (D.projLink_isCoherent κ)).map (star OrderHom.id β) := by
  refine (joined_map _ _ _ _ _ _ (Simplex.map_id _) (D.simplex_map κ β)
    fun i S j S' d hS hS' hd ↦ ?_).symm
  obtain rfl := eq_empty_of_subset_Ioi hS
  have hk : KeepsFrom OrderHom.id i (∅ : Finset (Fin (0 + 1))) := ⟨by simp, by simp⟩
  simp only [projLink, image_empty, hk, true_and]
  exact heq_of_eq (D.proj_pull D.isKInjective_lim κ β j S' d hS')

theorem cone_left {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) :
    (joined (D.projLink (down κ)) (D.projLink_isCoherent _)).map (lh 0 k) =
      Simplex.vertex (R := R) D.limit := joined_left _ _

theorem cone_natural {k l : ℕ} (β : ⦋l⦌ ⟶ ⦋k⦌) (κ : (nerve (ULift.{1} J)) _⦋k⦌) :
    joined (D.projLink (down ((nerve (ULift.{1} J)).map β.op κ))) (D.projLink_isCoherent _) =
      (joined (D.projLink (down κ)) (D.projLink_isCoherent _)).map
        (star OrderHom.id β.toOrderHom) := D.projLink_pull (down κ) β.toOrderHom

/-- The cone of the projections from the homotopy limit of a coherent diagram.

Paper: Complete, I.1.6.4.3, p. 46. -/
@[expose] def cone : join Δ[0] (nerve (ULift.{1} J)) ⟶ dgNerve R (KInj R) :=
  assemble (Simplex.vertex (R := R) D.limit)
    (fun κ ↦ joined (D.projLink (down κ)) (D.projLink_isCoherent _))
    D.cone_left D.cone_natural

/-- The simplices of the cone are given by the projections. -/
theorem part_cone {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) :
    part D.cone κ = joined (D.projLink (down κ)) (D.projLink_isCoherent _) :=
  part_assemble _ _ D.cone_left D.cone_natural κ

/-- The coherences of the cone from the cone vertex are the projections. -/
theorem cone_coh {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) (hS : S ⊆ Iio j) (hd : d + #S = 0) :
    tot (part D.cone κ) (lv 0) (rv j) (jn ∅ S) d ≍ D.pr (down κ) j S d := by
  rw [part_cone]
  exact joined_cross _ (D.projLink_isCoherent _) (empty_subset _) hS
    (by rw [card_empty]; omega)

/-- The cone vertex is the homotopy limit. -/
theorem inl_cone : join.inl _ _ ≫ D.cone = cell (Simplex.vertex (R := R) D.limit) :=
  inl_assemble _ _ D.cone_left D.cone_natural

/-- The cone vertex is the homotopy limit. -/
theorem inl_cone_app : yonedaEquiv (join.inl _ _ ≫ D.cone) = (dgNerveEquiv R _).symm D.limit := by
  rw [inl_cone, yonedaEquiv_cell, dgNerveEquiv_symm_apply]

/-- The cone restricts to the diagram. -/
theorem inr_cone : join.inr _ _ ≫ D.cone = D.toNerve := by
  ext ⟨⟨k⟩⟩ κ
  exact (inr_assemble_app _ _ D.cone_left D.cone_natural κ).trans (joined_right _ _)

theorem pr_zero_mem (j : J) :
    D.pr (ComposableArrows.mk₀ j) 0 ∅ 0 ∈ dgCycles R D.limit (D.X j) :=
  (mem_dgCycles R).2 ((D.pr_d (ComposableArrows.mk₀ j) (empty_subset _) (by simp)).trans
    sum_empty)

/-- The edge of the cone to an object is the edge of the projection. -/
theorem part_cone_vertex (j : J) :
    part D.cone (k := 0) (ComposableArrows.mk₀ (ULift.up.{1} j)) =
      Simplex.edge ⟨D.pr (ComposableArrows.mk₀ j) 0 ∅ 0, D.pr_zero_mem j⟩ := by
  have e := D.part_cone (k := 0) (ComposableArrows.mk₀ (ULift.up.{1} j))
  exact eq_edge_of_heq _ _ ((congrFun (congrArg Simplex.obj e) _).trans
      (objAt_lv (Simplex.vertex D.limit) (D.simplex (down (ComposableArrows.mk₀ ⟨j⟩))) 0))
    ((congrFun (congrArg Simplex.obj e) _).trans
      (objAt_rv (Simplex.vertex D.limit) (D.simplex (down (ComposableArrows.mk₀ ⟨j⟩))) 0))
    (D.cone_coh (k := 0) (ComposableArrows.mk₀ (ULift.up.{1} j)) 0 ∅ 0 (empty_subset _) (by simp))

/-- The restriction of a cone to a vertex, in terms of the edges of the nerve. -/
theorem part_cone_vertex_edgeMk (j : J) :
    part D.cone (k := 0) (ComposableArrows.mk₀ (ULift.up.{1} j)) =
      (dgNerve.edgeMk R (KInj R)
        ⟨D.pr (ComposableArrows.mk₀ j) 0 ∅ 0, D.pr_zero_mem j⟩).edge :=
  (D.part_cone_vertex j).trans (dgNerve.edgeMk_edge R _ _).symm

end Diagram

end Masullo.Complete.EInfinity.Holim
