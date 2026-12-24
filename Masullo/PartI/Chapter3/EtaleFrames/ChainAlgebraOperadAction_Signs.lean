module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesOperad

/-!
# Koszul signs for permutation vertices

Permutations send inputs to output positions. The sign of a block
substitution factors into the sign of ordering the leaves by block,
the sign for permuting whole blocks, and the signs within each block.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open Equiv BarrattEccles
variable {r m : ℕ} {k : Fin r → ℕ}

/-- Sign of changing one order of homogeneous factors to another. -/
@[expose] def changeSign (a b : Perm (Fin r)) (p : Fin r → ℕ) : ℤ :=
  ∏ i, ∏ j, if a i < a j ∧ b j < b i then (-1 : ℤ)^(p i * p j) else 1

/-- Koszul sign for a permutation sending each input to its output position. -/
@[expose] def koszul (b : Perm (Fin r)) (p : Fin r → ℕ) : ℤ :=
  changeSign 1 b p

theorem koszul_one (p : Fin r → ℕ) : koszul 1 p = 1 := by
  simp only [koszul, changeSign, Perm.one_apply]
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  exact ite_eq_right (show ¬(i < j ∧ j < i) by omega)

section

private theorem upper (f : Fin r → Fin r → ℤ) (h : ∀ i, f i i = 1) :
    ∏ i, ∏ j, f i j = ∏ i, ∏ j, if i < j then f i j * f j i else 1 := by
  let g (i j : Fin r) := if i < j then f i j else 1
  let l (i j : Fin r) := if i < j then f j i else 1
  have split (i j : Fin r) : f i j = g i j * l j i := by
    rcases lt_trichotomy i j with ht | rfl | ht
    · simp [g, l, ht, not_lt_of_ge ht.le]
    · simp [g, l, h]
    · simp [g, l, ht, not_lt_of_ge ht.le]
  calc
    _ = ∏ i, ∏ j, g i j * l j i := by simp_rw [← split]
    _ = ∏ i, ∏ j, g i j * l i j := by
      simp only [Finset.prod_mul_distrib]
      rw [Finset.prod_comm (f := fun i j ↦ l j i)]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      by_cases ht : i < j <;> simp [g, l, ht]

private theorem sign_pair (a b : Perm (Fin r)) (p : Fin r → ℕ) (i j : Fin r) (h : i < j) :
    (if a i < a j ∧ b j < b i then (-1 : ℤ)^(p i * p j) else 1) *
    (if a j < a i ∧ b i < b j then (-1 : ℤ)^(p j * p i) else 1) =
    (if a j < a i then (-1 : ℤ)^(p i * p j) else 1) *
    (if b j < b i then (-1 : ℤ)^(p i * p j) else 1) := by
  rw [Nat.mul_comm (p j)]
  rcases lt_or_gt_of_ne (a.injective.ne h.ne) with ha | ha <;>
    rcases lt_or_gt_of_ne (b.injective.ne h.ne) with hb | hb <;>
    simp only [ha, hb, not_lt_of_ge ha.le, not_lt_of_ge hb.le, and_true, and_false,
      ite_true, ite_false, mul_one, one_mul, ← mul_pow, neg_mul_neg, one_pow]

private theorem changeSign_factor (a b : Perm (Fin r)) (p : Fin r → ℕ) :
    changeSign a b p = koszul a p * koszul b p := by
  unfold koszul changeSign
  rw [upper _ (by intro i; simp)]
  simp only [Perm.one_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i < j
  · simp only [h, true_and, ite_true, sign_pair a b p i j h]
  · simp only [h, false_and, ite_false, one_mul]

end

theorem koszul_factor (a b : Perm (Fin r)) (p : Fin r → ℕ) :
    koszul b p = koszul a p * changeSign a b p := by
  have h : koszul a p * koszul a p = 1 := by
    rw [← changeSign_factor, changeSign]
    apply Finset.prod_eq_one
    intro i _
    apply Finset.prod_eq_one
    intro j _
    rw [ite_eq_right (fun e ↦ (not_lt_of_ge e.1.le) e.2)]
  rw [changeSign_factor, ← mul_assoc, h, one_mul]

theorem koszul_mul (a b : Perm (Fin r)) (p : Fin r → ℕ) :
    koszul (a * b) p = koszul b p * koszul a (p ∘ b.symm) := by
  rw [koszul_factor b (a * b)]
  congr 1
  unfold koszul changeSign
  refine Fintype.prod_equiv b _ _ ?_
  intro i
  refine Fintype.prod_equiv b _ _ ?_
  intro j
  simp only [Perm.mul_apply, Function.comp_apply, Perm.one_apply, symm_apply_apply]
  rfl

/-- Compatibility with the homogeneous tensor convention of `TensorSymmetry`. -/
theorem koszul_inversions (b : Perm (Fin r)) (p : Fin r → ℕ) :
    koszul b p = (-1 : ℤ) ^ inversions b.symm p := by
  rw [inversions]
  simp only [← Finset.prod_pow_eq_pow_sum]
  unfold koszul changeSign
  rw [Finset.prod_comm]
  refine Fintype.prod_equiv b _ _ ?_
  intro i
  refine Fintype.prod_equiv b _ _ ?_
  intro j
  simp only [Perm.one_apply, symm_apply_apply]
  rw [Nat.mul_comm (p i)]
  by_cases h : b i < b j ∧ j < i
  · simp only [h.1, h.2, and_self, ite_true]
  · simp only [h, show ¬(j < i ∧ b i < b j) from fun k ↦ h k.symm, ite_false, pow_zero]

variable (b : (Σ i, Fin (k i)) ≃ Fin m) (σ : Perm (Fin r))
  (τ : ∀ i, Perm (Fin (k i))) (p : Fin m → ℕ)

/-- Degree of a block of cochains. -/
@[expose] def blockDegree (i : Fin r) : ℕ := ∑ a, p (b ⟨i, a⟩)

/-- Leaf permutation from the given numbering to the lexicographic order. -/
@[expose] def blockOrder : Perm (Fin m) := substitute b 1 (fun _ ↦ 1)

section

private theorem factors (i j : Fin r) :
    (∏ u : Fin (k i), ∏ v : Fin (k j),
      if blockOrder b (b ⟨i,u⟩) < blockOrder b (b ⟨j,v⟩) ∧
        substitute b σ τ (b ⟨j,v⟩) < substitute b σ τ (b ⟨i,u⟩)
      then (-1 : ℤ) ^ (p (b ⟨i,u⟩) * p (b ⟨j,v⟩)) else 1) =
    (if i < j ∧ σ j < σ i then (-1 : ℤ) ^ (blockDegree b p i * blockDegree b p j) else 1) *
    (if i = j then koszul (τ i) (fun u ↦ p (b ⟨i,u⟩)) else 1) := by
  by_cases h : i = j
  · subst j
    simp only [blockOrder, substitute_same, koszul, changeSign, Perm.one_apply,
      lt_self_iff_false, false_and, ite_false, ite_true, one_mul]
    rfl
  · simp only [blockOrder, substitute_diff b _ _ h, substitute_diff b _ _ (Ne.symm h),
      Perm.one_apply, h, ite_false, mul_one]
    by_cases g : i < j ∧ σ j < σ i
    · simp only [g, true_and, ite_true, blockDegree, Finset.sum_mul, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
      rw [Finset.sum_comm]
    · simp only [g, ite_false, Finset.prod_const_one]

private theorem grouped_change :
    changeSign (blockOrder b) (substitute b σ τ) p =
      koszul σ (blockDegree b p) * ∏ i, koszul (τ i) (fun u ↦ p (b ⟨i,u⟩)) := by
  let F (a c : Fin m) : ℤ := if blockOrder b a < blockOrder b c ∧
    substitute b σ τ c < substitute b σ τ a then (-1 : ℤ)^(p a * p c) else 1
  change (∏ a, ∏ c, F a c) = _
  rw [← Equiv.prod_comp b (fun a ↦ ∏ c, F a c), Fintype.prod_sigma]
  unfold koszul changeSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have step (u : Fin (k i)) :
      ∏ c, F (b ⟨i,u⟩) c = ∏ j, ∏ v, F (b ⟨i,u⟩) (b ⟨j,v⟩) := by
    rw [← Equiv.prod_comp b (F (b ⟨i,u⟩)), Fintype.prod_sigma]
  simp_rw [step]
  rw [Finset.prod_comm]
  simp only [F, factors, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
  rfl

end

theorem koszul_substitute :
    koszul (substitute b σ τ) p = koszul (blockOrder b) p *
      (koszul σ (blockDegree b p) * ∏ i, koszul (τ i) (fun u ↦ p (b ⟨i,u⟩))) := by
  rw [koszul_factor (blockOrder b) (substitute b σ τ), grouped_change]

end Masullo.Complete.EInfinity
