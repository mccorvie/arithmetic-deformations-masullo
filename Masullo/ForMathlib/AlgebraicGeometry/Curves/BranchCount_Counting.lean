module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fibre counts on a punctured curve

The fibres are indexed by a finite set of affine values together with
one point at infinity. Only an upper bound on the sum of the defects is
needed, so extra unramified values in the finite set cause no problem.
-/

public section
noncomputable section

namespace Masullo.BranchCount

/-- Restrict a nonnegative finite sum to a finite family of distinct terms. -/
theorem sum_le {α β : Type*} [Fintype α] (z : α → β) (hz : Function.Injective z)
    (w : β → ℕ) (hw : (Function.support w).Finite) :
    ∑ a, w (z a) ≤ ∑ᶠ b, w b := by
  classical
  let T := Finset.univ.map (⟨z, hz⟩ : α ↪ β)
  rw [finsum_eq_sum_of_support_subset w (s := T ∪ hw.toFinset) (by
    intro x hx
    exact Finset.mem_union_right _ (hw.mem_toFinset.mpr hx))]
  calc
    _ = ∑ b ∈ T, w b := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_union_left)

/-- Riemann–Hurwitz with the contribution of the deleted fibre absorbed in the rank.
Each term of the different bounds the excess of the local degree over one. -/
theorem rank_bound {ι : Type*} [Fintype ι] (F : Option ι → Type*) [∀ i, Fintype (F i)]
    {B : Type*} (z : (Σ i, F i) → B) (hz : Function.Injective z)
    (w : B → ℕ) (hw : (Function.support w).Finite)
    {g n d : ℕ} (hrh : 2 * (g : ℤ) - 2 = -2 * (d : ℤ) + (↑(∑ᶠ b, w b) : ℤ))
    (hn : n + 1 = 2 * g + Nat.card (F none))
    (hf : ∀ i, d ≤ ∑ a : F i, (w (z ⟨i,a⟩) + 1)) :
    Fintype.card ι * d + 1 ≤ n + d + ∑ i, Nat.card (F (some i)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
  have he := sum_le z hz w hw
  rw [Fintype.sum_sigma] at he
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Fintype.card_option, add_mul, one_mul] at h
  rw [Fintype.sum_option (fun i => Fintype.card (F i))] at h
  simp only [Nat.card_eq_fintype_card] at hn ⊢
  omega

end Masullo.BranchCount
