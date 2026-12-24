module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Vertices

/-!
# Differential of the degree-zero action

Differentiating one tensor factor changes the exponent of its Koszul
sign by the degrees of all inputs it crosses. We first prove the Leibniz
rule in the identity order, then compare the two signs under reordering.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory SimplexCategory Equiv BarrattEccles
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped Simplicial

variable {R : Type} [CommRing R] {r n : ℕ}

section Increment

private def inc (p : Fin r → ℕ) (k i : Fin r) := p i + if k = i then 1 else 0

private def inversion (σ : Perm (Fin r)) (i j : Fin r) (v : ℕ) :=
  if i < j ∧ σ j < σ i then (-1 : ℤ)^v else 1

private theorem inversion_inc (σ : Perm (Fin r)) (p : Fin r → ℕ) (k i j : Fin r) :
    inversion σ i j (inc p k i * inc p k j) =
      inversion σ i j (p i * p j) *
      (if k = i then inversion σ i j (p j) else 1) *
      (if k = j then inversion σ i j (p i) else 1) := by
  by_cases hi : k = i
  · subst i
    by_cases hj : k = j
    · subst j
      simp [inversion]
    simp [inversion, inc, hj, add_mul, pow_add]
    split <;> simp
  by_cases hj : k = j
  · subst j
    simp [inversion, inc, hi, mul_add, pow_add]
    split <;> simp
  simp [inc, hi, hj]

private theorem inversion_sign (σ : Perm (Fin r)) (p : Fin r → ℕ) (k i : Fin r) :
    (inversion σ k i (p i) * inversion σ i k (p i)) *
      (-1 : ℤ)^(if i < k then p i else 0) = (-1)^(if σ i < σ k then p i else 0) := by
  have h : (-1 : ℤ)^(p i) * (-1)^(p i) = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
    simp
  by_cases he : i = k
  · subst i
    simp [inversion]
  have hne := σ.injective.ne he
  unfold inversion
  split_ifs <;> first | omega | simp [h]

private theorem sign_inc (σ : Perm (Fin r)) (p : Fin r → ℕ) (k : Fin r) :
    (-1 : ℤ)^(offset 1 p k) * koszul σ (inc p k) =
      koszul σ p * (-1 : ℤ)^(offset σ p k) := by
  have aux : koszul σ (inc p k) = koszul σ p *
      ((∏ i, inversion σ k i (p i)) * ∏ i, inversion σ i k (p i)) := by
    change (∏ i, ∏ j, inversion σ i j (inc p k i * inc p k j)) =
      (∏ i, ∏ j, inversion σ i j (p i * p j)) * _
    simp only [inversion_inc, Finset.prod_mul_distrib, Fintype.prod_ite_eq,
      ← mul_assoc]
    have step (i : Fin r) : (∏ j, if k = i then inversion σ i j (p j) else 1) =
        if k = i then ∏ j, inversion σ i j (p j) else 1 := by
      by_cases h : k = i <;> simp [h]
    simp only [step, Fintype.prod_ite_eq]
  rw [aux, mul_comm, mul_assoc]
  simp only [offset, Perm.one_apply, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact congrArg (koszul σ p * ·) (Finset.prod_congr rfl fun i _ ↦ inversion_sign σ p k i)

end Increment

section Leibniz

variable (A : CosimplicialObject (CommAlgCat.{0} R))
local notation "Inputs" r => Fin r → Σ i, normalized A i

/-- Apply the differential in just one slot, recording the changed degree. -/
@[expose] def deriveAt (x : Inputs r) (k j : Fin r) : Σ i, normalized A i :=
  if k = j then ⟨(x j).1 + 1, differential A _ (x j).2⟩ else x j

theorem deriveAt_sum (x : Inputs r) (e : ∑ i, (x i).1 = n) (k : Fin r) :
    ∑ i, (deriveAt A x k i).1 = n+1 := by
  have h (i : Fin r) : (deriveAt A x k i).1 = (x i).1 + if k = i then 1 else 0 := by
    by_cases hi : k = i <;> simp [deriveAt, hi]
  simp only [h, Finset.sum_add_distrib, Fintype.sum_ite_eq, e]

section

private def ordered (x : Inputs r) (e : ∑ i, (x i).1 = n) :=
  vertexOp A 1 (fun i ↦ (x i).1) e (fun i ↦ (x i).2)

private theorem offset_tail (p : Fin (r+1) → ℕ) (i : Fin r) :
    offset 1 p i.succ = offset 1 (p ∘ Fin.succ) i + p 0 := by
  have h : (0 : Fin (r+1)) < i.succ := Nat.succ_pos _
  simp only [offset, Fin.sum_univ_succ, Perm.one_apply, h, ite_true,
    Fin.succ_lt_succ_iff, Function.comp_apply, add_comm]
  rfl

private theorem ordered_succ {m : ℕ} (x : Inputs (r+1)) (e : ∑ i, (x i).1 = n)
    (h : ∑ i : Fin r, (x i.succ).1 = m) (g : (x 0).1 + m = n) :
    ordered A x e = product A g (x 0).2 (ordered A (x ∘ Fin.succ) h) := by
  apply Subtype.ext
  rw [ordered, vertexOp_val, koszul_one, one_zsmul, Fin.prod_univ_succ,
    product_val, aw, ordered, vertexOp_val, koszul_one, one_zsmul, map_prod]
  have h₀ : offset 1 (fun i ↦ (x i).1) 0 = 0 := by simp [offset]
  have fst : interval 1 (fun i ↦ (x i).1) e 0 = subinterval 0 (x 0).1 (by omega : 0+(x 0).1 ≤ n) := by
    simp only [interval, h₀]
  rw [fst]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  have he : interval 1 (fun i : Fin r ↦ (x i.succ).1) h i ≫ subinterval (x 0).1 m g.le =
      interval 1 (fun i ↦ (x i).1) e i.succ :=
    interval_comp _ _ _ (offset_tail (fun i ↦ (x i).1) i).symm
  rw [← he]
  exact ConcreteCategory.congr_hom (A.map_comp _ _) _

private theorem ordered_uncons {m : ℕ} (x : Inputs (r+1)) (e : ∑ i, (x i).1 = n)
    (a : Σ i, normalized A i) (y : Inputs r) (h : ∑ i, (y i).1 = m) (g : a.1 + m = n)
    (ha : x 0 = a) (hy : x ∘ Fin.succ = y) :
    ordered A x e = product A g a.2 (ordered A y h) := by
  subst a y
  exact ordered_succ A _ _ _ _

private theorem ordered_d (x : Inputs r) (e : ∑ i, (x i).1 = n) :
    differential A n (ordered A x e) =
      ∑ k, (-1 : ℤ)^(offset 1 (fun i ↦ (x i).1) k) •
        ordered A (deriveAt A x k) (deriveAt_sum A x e k) := by
  induction r generalizing n with
  | zero =>
    obtain rfl : n = 0 := e.symm.trans (Fintype.sum_empty _)
    have h : ordered A x e = one A := by
      apply Subtype.ext
      rw [ordered, vertexOp_val, koszul_one, one_zsmul, Fintype.prod_empty]
      rfl
    rw [h, one_d, Fintype.sum_empty]
  | succ r ih =>
    let y := x ∘ Fin.succ
    let m := ∑ i, (y i).1
    have g : (x 0).1 + m = n := (Fin.sum_univ_succ (fun i ↦ (x i).1)).symm.trans e
    rw [ordered_succ A x e (rfl : _ = m) g, product_d, ih y (rfl : _ = m),
      Fin.sum_univ_succ, map_sum, Finset.smul_sum,
      show offset 1 (fun i ↦ (x i).1) 0 = 0 by simp [offset], pow_zero, one_zsmul]
    congr 1
    · symm
      exact ordered_uncons A _ _ ⟨(x 0).1 + 1, differential A _ (x 0).2⟩ y
        (rfl : _ = m) (by dsimp; omega) (by simp [deriveAt])
        (by funext i; simp [deriveAt, y, Ne.symm (Fin.succ_ne_zero i)])
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, smul_smul, offset_tail, Nat.add_comm _ (x 0).1, pow_add]
    symm
    exact congrArg (_ • ·) (ordered_uncons A _ _ (x 0) (deriveAt A y i)
      (deriveAt_sum A y (rfl : _ = m) i) (by omega) (by simp [deriveAt])
      (by funext j; simp [deriveAt, y]))

private def evalVertex (σ : Perm (Fin r)) (x : Inputs r) (e : ∑ i, (x i).1 = n) :=
  vertexOp A σ (fun i ↦ (x i).1) e (fun i ↦ (x i).2)

private theorem eval_eq (σ : Perm (Fin r)) (x : Inputs r) (e : ∑ i, (x i).1 = n) :
    evalVertex A σ x e = koszul σ (fun i ↦ (x i).1) •
      ordered A (x ∘ σ.symm) ((Equiv.sum_comp σ.symm (fun i ↦ (x i).1)).trans e) := by
  exact (congrArg (fun g ↦ evalVertex A g x e) (one_mul σ).symm).trans
    (vertexOp_equivariant A 1 (fun i ↦ (x i).1) σ e (fun i ↦ (x i).2))

private theorem derive_sign (σ : Perm (Fin r)) (x : Inputs r) (k : Fin r) :
    (-1 : ℤ)^(offset 1 (fun i ↦ (x i).1) k) * koszul σ (fun i ↦ (deriveAt A x k i).1) =
    koszul σ (fun i ↦ (x i).1) * (-1 : ℤ)^(offset 1 (fun i ↦ (x (σ.symm i)).1) (σ k)) := by
  have h : (fun i ↦ (deriveAt A x k i).1) = inc (fun i ↦ (x i).1) k := by
    funext i
    by_cases he : k = i <;> simp [inc, deriveAt, he]
  rw [h, sign_inc]
  have hs := offset_mul 1 (fun i ↦ (x i).1) σ k
  rw [one_mul] at hs
  rw [hs]
  rfl

private theorem vertex_d (σ : Perm (Fin r)) (x : Inputs r) (e : ∑ i, (x i).1 = n) :
    differential A n (evalVertex A σ x e) =
      ∑ k, (-1 : ℤ)^(offset 1 (fun i ↦ (x i).1) k) •
        evalVertex A σ (deriveAt A x k) (deriveAt_sum A x e k) := by
  rw [eval_eq, map_zsmul, ordered_d, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv σ _ _ ?_
  intro k
  rw [eval_eq, smul_smul, smul_smul, derive_sign]
  have he : deriveAt A x k ∘ σ.symm = deriveAt A (x ∘ σ.symm) (σ k) := by
    funext j
    simp only [Function.comp_apply, deriveAt, ← Equiv.eq_symm_apply]
  congr 1
  exact (show ∀ (u v : Inputs r) (hu : ∑ i, (u i).1 = n+1) (hv : ∑ i, (v i).1 = n+1),
      u = v → ordered A u hu = ordered A v hv by
    rintro u _ hu hv rfl
    rfl) _ _ _ _ he

end

/-- The action of every degree-zero chain commutes with the tensor
differential. The sign in slot k counts all preceding input degrees. -/
theorem actionZero_d (x : Inputs r) (e : ∑ i, (x i).1 = n) (a : (BE R r).X 0) :
    differential A n (actionZero A (fun i ↦ (x i).1) e a (fun i ↦ (x i).2)) =
      ∑ k, (-1 : ℤ)^(offset 1 (fun i ↦ (x i).1) k) •
        actionZero A (fun i ↦ (deriveAt A x k i).1) (deriveAt_sum A x e k) a
          (fun i ↦ (deriveAt A x k i).2) := by
  obtain ⟨a,rfl⟩ := (simplexCoordinates R r 0).symm.surjective a
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_apply, smul_add, Finset.sum_add_distrib, ha, hb]
  | single t c =>
    rw [← simplexCoordinates_generator, LinearEquiv.symm_apply_apply]
    simp only [actionZero_generator, smul_apply, map_smul, ← smul_comm c, ← Finset.smul_sum]
    exact congrArg (c • ·) (vertex_d A (first t) x e)

end Leibniz

end Masullo.Complete.EInfinity
