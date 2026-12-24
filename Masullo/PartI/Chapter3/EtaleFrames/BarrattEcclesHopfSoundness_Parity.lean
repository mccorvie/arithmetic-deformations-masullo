module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesShuffle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Parity_Imports

/-!
# Koszul signs for separating two layers of operations

All computations here take place in ℤ/2. We compare the order in which
two copies of a family are read with the order in which all the first
factors precede all the second factors.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Parity
open BarrattEccles Equiv
variable {r m : ℕ} {k : Fin r → ℕ}
local notation "F" => ZMod 2

/-- Sign exponent for collecting first and second factors in two blocks. -/
@[expose] def sep (p q : Fin r → F) : F :=
  ∑ i, ∑ j, if i < j then q i * p j else 0

theorem sep_succ (p q : Fin (r+1) → F) :
    sep p q = q 0 * (∑ i : Fin r, p i.succ) +
      sep (fun i : Fin r => p i.succ) (fun i => q i.succ) := by
  rw [sep, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.succ_pos, ite_true, not_lt_zero, ite_false, zero_add,
    Fin.succ_lt_succ_iff, Finset.mul_sum, sep]

section
variable {α : Type} [LinearOrder α] [Fintype α] {β : Type} [LinearOrder β]

private def before (f : α → β) (p q : α → F) :=
  ∑ i, ∑ j, if f i < f j then q i * p j else 0

private def inv (f : α → β) (p : α → F) :=
  ∑ i, ∑ j, if i < j ∧ f j < f i then p i * p j else 0

private theorem reorder (f : α → β) (hf : Function.Injective f) (p q : α → F) :
    inv f (p + q) + before f p q = inv f p + inv f q + before id p q := by
  let w := fun i j => if i < j ∧ f j < f i then p i * q j else 0
  suffices inv f (p + q) + before f p q + (∑ i, ∑ j, w i j) =
      inv f p + inv f q + before id p q + (∑ j, ∑ i, w i j) by
    rw [Finset.sum_comm (f := w)] at this
    exact add_right_cancel this
  simp only [inv, before, ← Finset.sum_add_distrib, Pi.add_apply, id_eq, w]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · rcases lt_or_gt_of_ne (hf.ne h.ne) with g | g
    · simp [h, g, g.not_gt, h.not_gt]
    · simp only [h, g, g.not_gt, h.not_gt, and_self, ite_true, ite_false, add_zero]
      linear_combination (CharTwo.add_self_eq_zero (p i * q j))
  · subst j; simp
  · simp only [h, h.not_gt, false_and, true_and, ite_false, zero_add, add_zero]
    split <;> simp [*, mul_comm]

end

/-- Inversion sign, evaluated directly on parity classes. -/
@[expose] def perm (ρ : Perm (Fin r)) (p : Fin r → F) : F :=
  ∑ i, ∑ j, if i < j ∧ ρ j < ρ i then p (ρ i) * p (ρ j) else 0

theorem perm_cast (ρ : Perm (Fin r)) (p : Fin r → ℕ) :
    (inversions ρ p : F) = perm ρ (fun i => p i) := by
  simp only [inversions, perm, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero]

theorem perm_sep (ρ : Perm (Fin r)) (p q : Fin r → F) :
    perm ρ (p+q) + sep (p ∘ ρ) (q ∘ ρ) = sep p q + (perm ρ p + perm ρ q) := by
  have h : before ρ (p ∘ ρ) (q ∘ ρ) = sep p q := by
    unfold before sep
    rw [← Equiv.sum_comp ρ (fun i => ∑ j, if i < j then q i * p j else 0)]
    exact Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp ρ (fun j => if ρ i < j then q (ρ i) * p j else 0)
  have e := reorder ρ ρ.injective (p ∘ ρ) (q ∘ ρ)
  rw [h] at e
  change perm ρ (p+q) + sep p q = perm ρ p + perm ρ q + sep (p ∘ ρ) (q ∘ ρ) at e
  apply add_right_cancel (b := sep p q)
  rw [add_right_comm, e]
  linear_combination CharTwo.add_self_eq_zero (sep (p ∘ ρ) (q ∘ ρ)) -
    CharTwo.add_self_eq_zero (sep p q)

variable (b : (Σ i, Fin (k i)) ≃ Fin m)

/-- Degrees contributed by the leaves of a given parent. -/
@[expose] def block (u : Fin m → F) (i : Fin r) : F := ∑ j, u (b ⟨i,j⟩)

/-- Exponent for regrouping parents and leaves. -/
@[expose] def cross (p : Fin r → F) (u : Fin m → F) : F :=
  (∑ i, ∑ a, if (b.symm a).1 < i then p i * u a else 0) +
    ∑ a, ∑ a', if a < a' ∧ slots k (b.symm a') < slots k (b.symm a) then u a * u a' else 0

theorem cross_cast (p : Fin r → ℕ) (u : Fin m → ℕ) :
    (crossings b p u : F) = cross b (fun i => p i) (fun a => u a) := by
  simp only [crossings, cross, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul,
    Nat.cast_zero]

theorem block_sum (u : Fin m → F) : ∑ i, block b u i = ∑ a, u a := by
  rw [← b.sum_comp u, Fintype.sum_sigma]
  rfl

private theorem grouped (u v : Fin m → F) :
    before (slots k ∘ b.symm) u v =
    sep (block b u) (block b v) +
      ∑ i, sep (fun j => u (b ⟨i,j⟩)) (fun j => v (b ⟨i,j⟩)) := by
  let f := fun a a' => if slots k (b.symm a) < slots k (b.symm a') then v a * u a' else 0
  change ∑ a, ∑ a', f a a' = _
  rw [← b.sum_comp (fun a => ∑ a', f a a'), Fintype.sum_sigma, sep, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : Fin (k i)) :
      (∑ a', f (b ⟨i,j⟩) a') =
        (∑ i', if i < i' then v (b ⟨i,j⟩) * block b u i' else 0) +
          ∑ j', if j < j' then v (b ⟨i,j⟩) * u (b ⟨i,j'⟩) else 0 := by
    rw [← b.sum_comp (f (b ⟨i,j⟩)), Fintype.sum_sigma]
    have e₀ := Finset.sum_ite_eq' Finset.univ i (fun i' : Fin r =>
      ∑ j' : Fin (k i'), if j.val < j'.val then v (b ⟨i,j⟩) * u (b ⟨i',j'⟩) else 0)
    rw [ite_eq_left (Finset.mem_univ _)] at e₀
    erw [← e₀]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases e : i = i'
    · subst i'
      simp [f, slots_lt]
    · by_cases g : i < i' <;> simp [f, slots_lt, e, Ne.symm e, g, block, Finset.mul_sum]
  simp only [h, Finset.sum_add_distrib, sep]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  split <;> simp [*, block, Finset.sum_mul]

private theorem cross_eq (p : Fin r → F) (u : Fin m → F) :
    cross b p u = sep p (block b u) + inv (slots k ∘ b.symm) u := by
  unfold cross
  congr 1
  rw [sep, Finset.sum_comm (f := fun i j => if i < j then block b u i * p j else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b.sum_comp (fun a => if (b.symm a).1 < i then p i * u a else 0), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j < i <;> simp [h, block, Finset.mul_sum, mul_comm]

private theorem add_sep (p q u : Fin r → F) : sep (p+q) u = sep p u + sep q u := by
  simp only [sep, Pi.add_apply, mul_add, ← Finset.sum_add_distrib, ite_add_ite, add_zero]

private theorem sep_add (p q u : Fin r → F) : sep p (q+u) = sep p q + sep p u := by
  simp only [sep, Pi.add_apply, add_mul, ← Finset.sum_add_distrib, ite_add_ite, add_zero]

private theorem opposite (p q : Fin r → F) :
    sep p q + sep q p + (∑ i, q i * p i) = (∑ i, q i) * (∑ i, p i) := by
  rw [sep, sep, Finset.sum_comm (f := fun i j => if i < j then p i * q j else 0),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Finset.sum_ite_eq' Finset.univ i (fun j => q i * p j)
  rw [ite_eq_left (Finset.mem_univ _)] at h
  rw [← h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with g | g | g
  · simp [g, g.not_gt, g.ne.symm]
  · subst i; simp
  · simp [g, g.not_gt, g.ne, mul_comm]

/-- Separating two layers commutes with regrouping the two-level tree.
The common parent above this tree contributes the same sign on both sides. -/
theorem cross_sep (p q : Fin r → F) (u v : Fin m → F) :
    cross b (p+q) (u+v) +
      (∑ i, (q i * block b u i +
        sep (fun j => u (b ⟨i,j⟩)) (fun j => v (b ⟨i,j⟩)))) +
      sep (p + block b u) (q + block b v) =
    sep p q + ((∑ i, q i) * (∑ i, u i) + sep u v) + (cross b p u + cross b q v) := by
  have h := reorder (slots k ∘ b.symm) ((slots k).injective.comp b.symm.injective) u v
  rw [grouped] at h
  have add : block b (u+v) = block b u + block b v := by
    funext i
    simp only [block, Pi.add_apply, Finset.sum_add_distrib]
  rw [cross_eq, cross_eq, cross_eq, add, Finset.sum_add_distrib, ← block_sum b u]
  simp only [add_sep, sep_add]
  change _ + _ + _ = _ + (_ + before id u v) + _
  linear_combination h + opposite (block b u) q + CharTwo.add_self_eq_zero (sep p (block b v))

end Masullo.Complete.EInfinity.Parity
