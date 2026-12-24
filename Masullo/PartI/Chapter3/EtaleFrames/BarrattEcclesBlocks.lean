module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesBlocks_Imports

/-!
# Block substitution for the Barratt–Eccles operad

RS (2.4), p. 7. A permutation sends an input to its output position. We
rank the pairs (block, slot) lexicographically after permuting both labels.
The block lengths may vanish. An explicit numbering of the inputs lets us
state associativity without transporting operations across equalities of sums.
-/

public section
noncomputable section
namespace Masullo.Complete.BarrattEccles

open Equiv

variable {r m n : ℕ} {k : Fin r → ℕ}

section

private def key (σ : Perm (Fin r)) (τ : ∀ i, Perm (Fin (k i)))
    (x : Σ i, Fin (k i)) : Fin r ×ₗ ℕ := toLex (σ x.1, (τ x.1 x.2).val)

private theorem key_injective (σ : Perm (Fin r)) (τ : ∀ i, Perm (Fin (k i))) :
    Function.Injective (key σ τ) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hij : i = j := σ.injective (congrArg (fun z ↦ (ofLex z).1) h)
  subst j
  exact congrArg (Sigma.mk i) ((τ i).injective (Fin.ext (congrArg (fun z ↦ (ofLex z).2) h)))

private def rank (σ : Perm (Fin r)) (τ : ∀ i, Perm (Fin (k i)))
    (h : Fintype.card (Σ i, Fin (k i)) = m) : (Σ i, Fin (k i)) ≃ Fin m :=
  letI := LinearOrder.lift' _ (key_injective σ τ)
  (Fintype.orderIsoFinOfCardEq _ h).symm.toEquiv

private theorem rank_lt (σ : Perm (Fin r)) (τ : ∀ i, Perm (Fin (k i)))
    (h : Fintype.card (Σ i, Fin (k i)) = m) (i j : Fin r) (a : Fin (k i)) (b : Fin (k j)) :
    rank σ τ h ⟨i, a⟩ < rank σ τ h ⟨j, b⟩ ↔
      σ i < σ j ∨ i = j ∧ (τ i a).val < (τ j b).val := by
  let _ := LinearOrder.lift' _ (key_injective σ τ)
  refine (Fintype.orderIsoFinOfCardEq _ h).symm.lt_iff_lt.trans ?_
  change key σ τ ⟨i, a⟩ < key σ τ ⟨j, b⟩ ↔ _
  rw [Prod.Lex.lt_iff]
  exact or_congr Iff.rfl (and_congr σ.injective.eq_iff Iff.rfl)

end

/-- The usual consecutive numbering of a concatenation, including empty blocks. -/
def slots (k : Fin r → ℕ) : (Σ i, Fin (k i)) ≃ Fin (∑ i, k i) :=
  rank (k := k) 1 (fun _ ↦ 1) (by simp only [Fintype.card_sigma, Fintype.card_fin])

theorem slots_lt (i j : Fin r) (a : Fin (k i)) (b : Fin (k j)) :
    slots k ⟨i, a⟩ < slots k ⟨j, b⟩ ↔ i < j ∨ i = j ∧ a.val < b.val :=
  rank_lt (k := k) 1 (fun _ ↦ 1) _ i j a b

/-- Paper: RS (2.4), p. 7. Move block `i` to position `σ i`, then permute
its slots by `τ i`. Take `b = slots k` for the printed input order. -/
def substitute (b : (Σ i, Fin (k i)) ≃ Fin m) (σ : Perm (Fin r))
    (τ : ∀ i, Perm (Fin (k i))) : Perm (Fin m) :=
  b.symm.trans (rank σ τ ((Fintype.card_congr b).trans (Fintype.card_fin m)))

variable (b : (Σ i, Fin (k i)) ≃ Fin m) (σ : Perm (Fin r))
variable (τ : (i : Fin r) → Perm (Fin (k i)))

theorem substitute_lt (i j : Fin r) (a : Fin (k i)) (a' : Fin (k j)) :
    substitute b σ τ (b ⟨i, a⟩) < substitute b σ τ (b ⟨j, a'⟩) ↔
      σ i < σ j ∨ i = j ∧ (τ i a).val < (τ j a').val := by
  simp only [substitute, Equiv.trans_apply, Equiv.symm_apply_apply, rank_lt]

theorem substitute_same (i : Fin r) (a a' : Fin (k i)) :
    substitute b σ τ (b ⟨i, a⟩) < substitute b σ τ (b ⟨i, a'⟩) ↔ τ i a < τ i a' := by
  rw [substitute_lt, lt_self_iff_false, false_or, and_iff_right rfl]
  rfl

theorem substitute_diff {i j : Fin r} (h : i ≠ j) (a : Fin (k i)) (a' : Fin (k j)) :
    substitute b σ τ (b ⟨i, a⟩) < substitute b σ τ (b ⟨j, a'⟩) ↔ σ i < σ j := by
  simp only [substitute_lt, h, false_and, or_false]

section

private theorem perm_ext_lt {p q : Perm (Fin n)} (h : ∀ x y, p x < p y ↔ q x < q y) :
    p = q := by
  have hs : StrictMono (fun x ↦ q (p.symm x)) := by
    intro x y hxy
    exact (h _ _).mp (by rwa [p.apply_symm_apply, p.apply_symm_apply])
  ext i : 1
  simpa only [p.symm_apply_apply, id_eq] using (congrFun hs.eq_id (p i)).symm

end

/-- The numbering when there is only one block. -/
@[expose] def singleBlock (r : ℕ) : (Σ _ : Fin 1, Fin r) ≃ Fin r where
  toFun x := x.2
  invFun a := ⟨0, a⟩
  left_inv := by rintro ⟨i, a⟩; have := Subsingleton.elim i 0; subst i; rfl
  right_inv _ := rfl

/-- The numbering when every block is a singleton. -/
@[expose] def singleSlots (r : ℕ) : (Σ _ : Fin r, Fin 1) ≃ Fin r where
  toFun x := x.1
  invFun a := ⟨a, 0⟩
  left_inv := by rintro ⟨i, a⟩; have := Subsingleton.elim a 0; subst a; rfl
  right_inv _ := rfl

theorem substitute_unit_left : substitute (singleBlock r) 1 (fun _ ↦ σ) = σ :=
  perm_ext_lt fun x y ↦ substitute_same (singleBlock r) 1 (fun _ ↦ σ) 0 x y

theorem substitute_unit_right : substitute (singleSlots r) σ (fun _ ↦ 1) = σ := by
  apply perm_ext_lt
  intro x y
  by_cases h : x = y
  · subst y; simp
  exact substitute_diff (singleSlots r) σ (fun _ ↦ 1) h 0 0

/-- The permutation of inputs induced by reindexing blocks and changing
coordinates in each block. The source numbering is `b'` and the target is `b`. -/
def inputPerm (ρ : Perm (Fin r)) (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m)
    (u : ∀ i, Perm (Fin (k (ρ i)))) : Perm (Fin m) :=
  b'.symm.trans ((Equiv.sigmaCongr ρ u).trans b)

theorem inputPerm_apply (ρ : Perm (Fin r)) (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m)
    (u : ∀ i, Perm (Fin (k (ρ i)))) (i : Fin r) (a : Fin (k (ρ i))) :
    inputPerm b ρ b' u (b' ⟨i, a⟩) = b ⟨ρ i, u i a⟩ := by
  simp only [inputPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Both symmetric operad equivariance laws in one equation, for a right action. -/
theorem substitute_equivariant (ρ : Perm (Fin r)) (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m)
    (u : ∀ i, Perm (Fin (k (ρ i)))) :
    substitute b' (σ * ρ) (fun i ↦ τ (ρ i) * u i) =
      substitute b σ τ * inputPerm b ρ b' u := by
  apply perm_ext_lt
  intro x y
  obtain ⟨⟨i, a⟩, rfl⟩ := b'.surjective x
  obtain ⟨⟨j, a'⟩, rfl⟩ := b'.surjective y
  simp only [Perm.mul_apply, inputPerm_apply, substitute_lt, ρ.injective.eq_iff]

/-- Flatten three levels of slots via the outer pair first. -/
def flatten {l : Fin m → ℕ} {p : Fin r → ℕ}
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n) : (Σ i, Fin (p i)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun i ↦ (c i).symm).trans
    ((Equiv.sigmaAssoc (fun i j ↦ Fin (l (b ⟨i, j⟩)))).symm.trans
      ((Equiv.sigmaCongrLeft b).trans d))

theorem flatten_apply {l : Fin m → ℕ} {p : Fin r → ℕ}
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n) (i : Fin r) (j : Fin (k i)) (a : Fin (l (b ⟨i, j⟩))) :
    flatten b c d ⟨i, c i ⟨j, a⟩⟩ = d ⟨b ⟨i, j⟩, a⟩ := by
  simp only [flatten, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.symm_apply_apply]
  rfl

/-- Paper: RS (2.4), p. 7. Both parenthesizations sort by the three successive labels. -/
theorem substitute_assoc {l : Fin m → ℕ} {p : Fin r → ℕ}
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n) (υ : ∀ a, Perm (Fin (l a))) :
    substitute d (substitute b σ τ) υ =
      substitute (flatten b c d) σ
        (fun i ↦ substitute (c i) (τ i) (fun j ↦ υ (b ⟨i, j⟩))) := by
  apply perm_ext_lt
  intro x y
  obtain ⟨⟨i, s⟩, rfl⟩ := (flatten b c d).surjective x
  obtain ⟨⟨i', t⟩, rfl⟩ := (flatten b c d).surjective y
  obtain ⟨⟨j, a⟩, rfl⟩ := (c i).surjective s
  obtain ⟨⟨j', a'⟩, rfl⟩ := (c i').surjective t
  by_cases hi : i = i'
  · subst i'
    rw [substitute_same (flatten b c d), flatten_apply, flatten_apply, substitute_lt d,
      substitute_same b, substitute_lt (c i), b.injective.eq_iff, Sigma.mk.injEq]
    simp only [true_and, heq_iff_eq]
  · have hn : b ⟨i, j⟩ ≠ b ⟨i', j'⟩ :=
      fun h ↦ hi (congrArg Sigma.fst (b.injective h))
    rw [substitute_diff (flatten b c d) _ _ hi, flatten_apply, flatten_apply,
      substitute_diff d _ _ hn, substitute_diff b _ _ hi]

/-- A numbering respects the lexicographic order on the disjoint union of slots. -/
@[expose] def Consecutive (b : (Σ i, Fin (k i)) ≃ Fin m) : Prop :=
  ∀ i j (a : Fin (k i)) (a' : Fin (k j)),
    b ⟨i, a⟩ < b ⟨j, a'⟩ ↔ i < j ∨ i = j ∧ a.val < a'.val

theorem slots_consecutive (k : Fin r → ℕ) : Consecutive (slots k) := slots_lt

theorem consecutive_iff : Consecutive b ↔ substitute b 1 (fun _ ↦ 1) = 1 := by
  constructor
  · intro h
    apply perm_ext_lt
    intro x y
    obtain ⟨⟨i, a⟩, rfl⟩ := b.surjective x
    obtain ⟨⟨j, a'⟩, rfl⟩ := b.surjective y
    exact (substitute_lt b 1 (fun _ ↦ 1) i j a a').trans (h i j a a').symm
  · intro h i j a a'
    have hl := substitute_lt b 1 (fun _ ↦ 1) i j a a'
    rw [h] at hl
    exact hl

/-- Consecutive numbering of the output after permuting blocks, with
the same total arity as the given input numbering. -/
def outputSlots : (Σ j, Fin (k (σ.symm j))) ≃ Fin m :=
  rank (k := fun j ↦ k (σ.symm j)) 1 (fun _ ↦ 1)
    ((Fintype.card_congr ((Equiv.sigmaCongrLeft σ.symm).trans b)).trans (Fintype.card_fin m))

theorem outputSlots_consecutive : Consecutive (outputSlots b σ) :=
  rank_lt (k := fun j ↦ k (σ.symm j)) 1 (fun _ ↦ 1) _

/-- Paper: RS (2.4), p. 7. In output block `j` lies the block from
`σ⁻¹ j`, with its slots permuted by `τ (σ⁻¹ j)`. This form avoids casts
between the original and permuted sums. -/
theorem substitute_apply (j : Fin r) (a : Fin (k (σ.symm j))) :
    substitute b σ τ (b ⟨σ.symm j, a⟩) = outputSlots b σ ⟨j, τ (σ.symm j) a⟩ := by
  let out := outputSlots b σ
  have h := substitute_equivariant b σ τ σ.symm out (fun i ↦ (τ (σ.symm i))⁻¹)
  simp only [show σ * σ.symm = 1 from mul_inv_cancel σ, mul_inv_cancel] at h
  rw [(consecutive_iff out).mp (outputSlots_consecutive b σ)] at h
  have he := Equiv.congr_fun h.symm (out ⟨j, τ (σ.symm j) a⟩)
  rw [Perm.mul_apply, inputPerm_apply, show (τ (σ.symm j))⁻¹ (τ (σ.symm j) a) = a from
    (τ (σ.symm j)).symm_apply_apply a] at he
  exact he

/-- The iterated numbering in the associativity law is again consecutive
when the three input numberings are consecutive. -/
theorem flatten_consecutive {l : Fin m → ℕ} {p : Fin r → ℕ}
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n) (hb : Consecutive b) (hc : ∀ i, Consecutive (c i))
    (hd : Consecutive d) : Consecutive (flatten b c d) := by
  have h := substitute_assoc b 1 (fun _ ↦ 1) c d (fun _ ↦ 1)
  rw [(consecutive_iff _).mp hb, (consecutive_iff _).mp hd,
    show (fun i ↦ substitute (c i) 1 (fun _ ↦ 1)) = (fun _ ↦ 1) from
      funext fun i ↦ (consecutive_iff _).mp (hc i)] at h
  exact (consecutive_iff _).mpr h.symm

end Masullo.Complete.BarrattEccles
