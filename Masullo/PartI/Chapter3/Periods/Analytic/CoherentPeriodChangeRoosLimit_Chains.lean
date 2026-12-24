module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Finite-width normalized Roos total complexes for finite posets

Over a finite poset `I`, the normalized Roos cochains of a diagram of modules are indexed by
strictly increasing chains `i₀ < i₁ < … < iₚ` in `I`, vanishing identically for `p ≥ Nat.card I`.
For a cochain complex of diagrams `K : CochainComplex (I ⥤ ModuleCat A) ℤ`, the normalized Roos
total complex `roosNormTotal I K` has degree-`n` term
`∀ c : Chain I, (K.X (n - c.1)).obj c.2.last`
and total differential `d_Roos + (-1)^p • d_K`.

This module defines `StrictChain`, `Chain`, `roosNormTotal`, the augmentation `roosNormAug`
from ordinary limits, vertex projections `roosNormProj`, reindexing `roosNormPull` along any
poset functor `u : J ⥤ I`, and strict commutation `roosNormTotalCommAdditive` with any additive
functor on modules.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.RoosLimit

open CategoryTheory Limits

section StrictChains

variable {I : Type} [PartialOrder I]

/-- A strictly increasing chain of length `p` (with `p + 1` vertices) in a poset `I`. -/
@[ext]
structure StrictChain (I : Type) [PartialOrder I] (p : ℕ) where
  /-- The underlying strictly increasing vertex sequence. -/
  toFun : Fin (p + 1) → I
  /-- Strict monotonicity of the vertex sequence. -/
  strictMono : StrictMono toFun

namespace StrictChain

/-- First vertex of a strict chain. -/
@[expose] def first {p : ℕ} (σ : StrictChain I p) : I := σ.toFun 0

/-- Last vertex of a strict chain. -/
@[expose] def last {p : ℕ} (σ : StrictChain I p) : I := σ.toFun (Fin.last p)

/-- Singleton strict chain of length `0` at a vertex `i`. -/
@[expose] def singleton (i : I) : StrictChain I 0 where
  toFun _ := i
  strictMono a b h := absurd h (by omega)

@[simp] theorem singleton_first (i : I) : (singleton i).first = i := rfl
@[simp] theorem singleton_last (i : I) : (singleton i).last = i := rfl

theorem first_eq_last_zero (σ : StrictChain I 0) : σ.first = σ.last := rfl

theorem singleton_of_zero (σ : StrictChain I 0) : σ = singleton σ.last := by
  ext i
  have hi : i = Fin.last 0 := Fin.ext (by omega)
  subst hi
  rfl

/-- Deleting the `j`-th vertex of a strict chain of length `p + 1`. -/
@[expose] def face {p : ℕ} (σ : StrictChain I (p + 1)) (j : Fin (p + 2)) : StrictChain I p where
  toFun i := σ.toFun (j.succAbove i)
  strictMono := σ.strictMono.comp (Fin.strictMono_succAbove j)

theorem first_le_face {p : ℕ} (σ : StrictChain I (p + 1)) (j : Fin (p + 2)) :
    σ.first ≤ (σ.face j).first :=
  σ.strictMono.monotone (Fin.zero_le _)

theorem faceLastLe {p : ℕ} (σ : StrictChain I (p + 1)) (j : Fin (p + 2)) :
    (σ.face j).last ≤ σ.last :=
  σ.strictMono.monotone (Fin.le_last _)

/-- Poset morphism from the last vertex of a face to the last vertex of the chain. -/
@[expose] def faceLastHom {p : ℕ} (σ : StrictChain I (p + 1)) (j : Fin (p + 2)) :
    (σ.face j).last ⟶ σ.last :=
  homOfLE (σ.faceLastLe j)

private theorem succAbove_succAbove_eq {p : ℕ} (i j : Fin (p + 2)) (h : i ≤ j)
    (m : Fin (p + 1)) :
    j.succ.succAbove (i.succAbove m) = i.castSucc.succAbove (j.succAbove m) := by
  have hle : i.val ≤ j.val := h
  by_cases h1 : m.val < i.val
  · have hm1 : m.castSucc < i := h1
    have hm2 : m.castSucc < j := lt_of_lt_of_le h1 hle
    rw [Fin.succAbove_of_castSucc_lt _ _ hm1, Fin.succAbove_of_castSucc_lt _ _ hm2]
    rw [Fin.succAbove_of_castSucc_lt _ _ (show m.castSucc.castSucc < j.succ by
      change m.val < j.val + 1; omega)]
    rw [Fin.succAbove_of_castSucc_lt _ _ (show m.castSucc.castSucc < i.castSucc by
      change m.val < i.val; exact h1)]
  · by_cases h2 : m.val < j.val
    · have hm1 : i ≤ m.castSucc := by change i.val ≤ m.val; omega
      have hm2 : m.castSucc < j := h2
      rw [Fin.succAbove_of_le_castSucc _ _ hm1, Fin.succAbove_of_castSucc_lt _ _ hm2]
      rw [Fin.succAbove_of_castSucc_lt _ _ (show m.succ.castSucc < j.succ by
        change m.val + 1 < j.val + 1; omega)]
      rw [Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ m.castSucc.castSucc by
        change i.val ≤ m.val; omega)]
      ext; simp
    · have hm1 : i ≤ m.castSucc := by change i.val ≤ m.val; omega
      have hm2 : j ≤ m.castSucc := by change j.val ≤ m.val; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hm1, Fin.succAbove_of_le_castSucc _ _ hm2]
      rw [Fin.succAbove_of_le_castSucc _ _ (show j.succ ≤ m.succ.castSucc by
        change j.val + 1 ≤ m.val + 1; omega)]
      rw [Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ m.succ.castSucc by
        change i.val ≤ m.val + 1; omega)]

theorem face_face {p : ℕ} (σ : StrictChain I (p + 2)) (i j : Fin (p + 2)) (h : i ≤ j) :
    (σ.face j.succ).face i = (σ.face i.castSucc).face j := by
  ext m
  exact congrArg σ.toFun (succAbove_succAbove_eq i j h m)

/-- Prepending a strictly smaller initial vertex `k < σ.first`. -/
@[expose] def cons {p : ℕ} (σ : StrictChain I p) (k : I) (hk : k < σ.first) :
    StrictChain I (p + 1) where
  toFun := Fin.cons (α := fun _ => I) k σ.toFun
  strictMono := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b => exact lt_of_lt_of_le hk (σ.strictMono.monotone (Fin.zero_le b))
    | succ a =>
      cases b using Fin.cases with
      | zero => exact absurd hab (not_lt_of_ge (Fin.zero_le _))
      | succ b => exact σ.strictMono (Fin.succ_lt_succ_iff.mp hab)

@[simp] theorem cons_first {p : ℕ} (σ : StrictChain I p) (k : I) (hk : k < σ.first) :
    (σ.cons k hk).first = k := rfl

@[simp] theorem cons_last {p : ℕ} (σ : StrictChain I p) (k : I) (hk : k < σ.first) :
    (σ.cons k hk).last = σ.last := rfl

@[simp] theorem cons_face_zero {p : ℕ} (σ : StrictChain I p) (k : I) (hk : k < σ.first) :
    (σ.cons k hk).face 0 = σ := by
  ext m
  simp [face, cons]

theorem cons_face_succ {p : ℕ} (σ : StrictChain I (p + 1)) (k : I) (hk : k < σ.first)
    (j : Fin (p + 2)) :
    (σ.cons k hk).face j.succ = (σ.face j).cons k (lt_of_lt_of_le hk (σ.first_le_face j)) := by
  ext m
  cases m using Fin.cases with
  | zero =>
    have h0 : j.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]
      rfl
    change (σ.cons k hk).toFun (j.succ.succAbove 0) = k
    rw [h0]
    rfl
  | succ m =>
    have hs : j.succ.succAbove m.succ = (j.succAbove m).succ := by
      by_cases h : m.castSucc < j
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_lt_succ_iff.mpr h),
          Fin.succAbove_of_castSucc_lt _ _ h]
        rfl
      · have hle : j ≤ m.castSucc := le_of_not_gt h
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_succ_iff.mpr hle),
          Fin.succAbove_of_le_castSucc _ _ hle]
    change (σ.cons k hk).toFun (j.succ.succAbove m.succ) = σ.toFun (j.succAbove m)
    rw [hs]
    rfl

theorem cons_face_zero_of_first_eq {p : ℕ} (σ : StrictChain I (p + 1)) (k : I)
    (hk : k = σ.first) :
    (σ.face 0).cons k (by
      rw [hk]
      exact σ.strictMono (by simp)) = σ := by
  ext m
  cases m using Fin.cases with
  | zero => exact hk
  | succ m =>
    change σ.toFun ((0 : Fin (p + 2)).succAbove m) = σ.toFun m.succ
    rw [Fin.succAbove_zero]

/-- Appending a strictly larger terminal vertex `σ.last < k`. -/
@[expose] def snoc {p : ℕ} (σ : StrictChain I p) (k : I) (hk : σ.last < k) :
    StrictChain I (p + 1) where
  toFun := Fin.snoc (α := fun _ => I) σ.toFun k
  strictMono := by
    intro a b hab
    cases b using Fin.lastCases with
    | last =>
      cases a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a =>
        rw [Fin.snoc_castSucc (α := fun _ => I), Fin.snoc_last (α := fun _ => I)]
        exact lt_of_le_of_lt (σ.strictMono.monotone (Fin.le_last a)) hk
    | cast b =>
      cases a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
      | cast a =>
        rw [Fin.snoc_castSucc (α := fun _ => I), Fin.snoc_castSucc (α := fun _ => I)]
        exact σ.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)

@[simp] theorem snoc_first {p : ℕ} (σ : StrictChain I p) (k : I) (hk : σ.last < k) :
    (σ.snoc k hk).first = σ.first := by
  change Fin.snoc (α := fun _ => I) σ.toFun k (0 : Fin (p + 1)).castSucc = σ.toFun 0
  exact Fin.snoc_castSucc (α := fun _ => I) _ _ _

@[simp] theorem snoc_last {p : ℕ} (σ : StrictChain I p) (k : I) (hk : σ.last < k) :
    (σ.snoc k hk).last = k :=
  Fin.snoc_last (α := fun _ => I) k σ.toFun

@[simp] theorem snoc_face_last {p : ℕ} (σ : StrictChain I p) (k : I) (hk : σ.last < k) :
    (σ.snoc k hk).face (Fin.last (p + 1)) = σ := by
  ext m
  change Fin.snoc (α := fun _ => I) σ.toFun k ((Fin.last (p + 1)).succAbove m) = σ.toFun m
  rw [Fin.succAbove_last, Fin.snoc_castSucc (α := fun _ => I)]

theorem snoc_face_castSucc {p : ℕ} (σ : StrictChain I (p + 1)) (k : I) (hk : σ.last < k)
    (j : Fin (p + 2)) :
    (σ.snoc k hk).face j.castSucc =
      (σ.face j).snoc k (lt_of_le_of_lt (σ.faceLastLe j) hk) := by
  ext m
  cases m using Fin.lastCases with
  | last =>
    have hl : j.castSucc.succAbove (Fin.last (p + 1)) = Fin.last (p + 2) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (show j.castSucc ≤ (Fin.last (p + 1)).castSucc by
        change j.val ≤ p + 1; omega)]
      rfl
    change Fin.snoc (α := fun _ => I) σ.toFun k (j.castSucc.succAbove (Fin.last (p + 1))) =
      Fin.snoc (α := fun _ => I) (σ.face j).toFun k (Fin.last (p + 1))
    rw [hl, Fin.snoc_last (α := fun _ => I), Fin.snoc_last (α := fun _ => I)]
  | cast m =>
    have hc : j.castSucc.succAbove m.castSucc = (j.succAbove m).castSucc := by
      by_cases h : m.castSucc < j
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h),
          Fin.succAbove_of_castSucc_lt _ _ h]
      · have hle : j ≤ m.castSucc := le_of_not_gt h
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hle),
          Fin.succAbove_of_le_castSucc _ _ hle]
        rfl
    change Fin.snoc (α := fun _ => I) σ.toFun k (j.castSucc.succAbove m.castSucc) =
      Fin.snoc (α := fun _ => I) (σ.face j).toFun k m.castSucc
    rw [hc, Fin.snoc_castSucc (α := fun _ => I), Fin.snoc_castSucc (α := fun _ => I)]
    rfl

theorem snoc_face_last_of_last_eq {p : ℕ} (σ : StrictChain I (p + 1)) (k : I)
    (hk : σ.last = k) :
    (σ.face (Fin.last (p + 1))).snoc k (by
      rw [← hk]
      exact σ.strictMono (by
        rw [Fin.succAbove_last]
        exact Fin.castSucc_lt_last _)) = σ := by
  ext m
  cases m using Fin.lastCases with
  | last =>
    change Fin.snoc (α := fun _ => I) (σ.face (Fin.last (p + 1))).toFun k (Fin.last (p + 1)) =
      σ.last
    rw [Fin.snoc_last (α := fun _ => I)]
    exact hk.symm
  | cast m =>
    change Fin.snoc (α := fun _ => I) (σ.face (Fin.last (p + 1))).toFun k m.castSucc =
      σ.toFun m.castSucc
    rw [Fin.snoc_castSucc (α := fun _ => I)]
    change σ.toFun ((Fin.last (p + 1)).succAbove m) = σ.toFun m.castSucc
    rw [Fin.succAbove_last]

/-- Every strict chain in a finite poset has length strictly less than `Nat.card I`. -/
theorem length_lt [Finite I] {p : ℕ} (σ : StrictChain I p) : p < Nat.card I := by
  have hle : Nat.card (Fin (p + 1)) ≤ Nat.card I :=
    Nat.card_le_card_of_injective σ.toFun σ.strictMono.injective
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- Strict chains of length `≥ Nat.card I` do not exist in a finite poset. -/
theorem isEmpty_of_ge [Finite I] {p : ℕ} (hp : Nat.card I ≤ p) : IsEmpty (StrictChain I p) :=
  ⟨fun σ => absurd σ.length_lt (not_lt_of_ge hp)⟩

end StrictChain

/-- The type of all strict chains of all lengths in a poset `I`. -/
abbrev Chain (I : Type) [PartialOrder I] : Type := Σ p : ℕ, StrictChain I p

instance finiteStrictChain [Finite I] (p : ℕ) : Finite (StrictChain I p) :=
  Finite.of_injective (fun σ : StrictChain I p => σ.toFun) (fun _ _ h => StrictChain.ext h)

instance finiteChain [Finite I] : Finite (Chain I) := by
  let f : Chain I → Σ p : Fin (Nat.card I), (Fin (p.val + 1) → I) :=
    fun ⟨p, σ⟩ => ⟨⟨p, σ.length_lt⟩, σ.toFun⟩
  have hf : Function.Injective f := by
    rintro ⟨p, σ⟩ ⟨q, τ⟩ h
    have hpq : p = q := congrArg (fun x => x.1.val) h
    subst hpq
    have hfun : σ.toFun = τ.toFun := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk p) (StrictChain.ext hfun)
  let _ := Fintype.ofFinite I
  exact Finite.of_injective f hf

/-- Reusable alternating double sum cancellation for simplicial face identities. -/
theorem alt_double_sum_zero {M : Type*} [AddCommGroup M] {p : ℕ}
    (f : Fin (p + 3) → Fin (p + 2) → M)
    (hf : ∀ (i j : Fin (p + 2)), i ≤ j → f j.succ i = f i.castSucc j) :
    ∑ j : Fin (p + 3), ∑ i : Fin (p + 2),
      (((j.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f j i = 0 := by
  have hsplit : ∀ i : Fin (p + 2),
      ∑ j : Fin (p + 3),
          (((j.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f j i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 2) => k ≤ i),
          (((k.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.castSucc i +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 2) => i ≤ k),
          ((((k.val + 1 : ℕ) : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.succ i := by
    intro i
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ k : Fin (p + 2),
        (((k.castSucc.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.castSucc i =
          (if k ≤ i then
            (((k.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.castSucc i else 0) +
          (if i < k then
            (((k.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.castSucc i else 0) := by
      intro k
      by_cases hki : k ≤ i
      · simp [hki, not_lt_of_ge hki]
      · have hik : i < k := lt_of_not_ge hki
        simp [hki, hik]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [add_assoc]
    congr 1
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 2) => i ≤ k),
        ((((k.val + 1 : ℕ) : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.succ i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 2) => i < k),
          (((k.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.castSucc i +
        ((((Fin.last (p + 2)).val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) •
          f (Fin.last (p + 2)) i := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun k : Fin (p + 2) => i ≤ k))
        (p := fun k => k = Fin.last (p + 1))]
      rw [add_comm]
      congr 1
      · refine Finset.sum_bij (fun k hk => ⟨k.val + 1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hne : k.val ≠ p + 1 := fun h => hk.2 (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact Nat.lt_succ_of_le hk.1
        · intro a _ b _ hab
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val hab))
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hblt : i.val < b.val := hb
          have hbis : b.val < p + 2 := b.isLt
          refine ⟨⟨b.val - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by change i.val ≤ b.val - 1; omega, fun h => ?_⟩
          have hb' : b.val - 1 = p + 1 := congrArg Fin.val h
          omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have heq : (⟨k.val + 1, by
            have hne : k.val ≠ p + 1 := fun h => hk.2 (Fin.ext h)
            omega⟩ : Fin (p + 2)).castSucc = k.succ := Fin.ext rfl
          rw [heq]
      · have hsub : (Finset.univ.filter (fun k : Fin (p + 2) => i ≤ k)).filter
            (fun k => k = Fin.last (p + 1)) = {Fin.last (p + 1)} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ Fin.le_last i, h⟩⟩
        rw [hsub, Finset.sum_singleton]
        rfl
    exact h2.symm
  rw [Finset.sum_comm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      ∑ i : Fin (p + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 2) => i ≤ k),
        ((((k.val + 1 : ℕ) : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.succ i =
      - ∑ i : Fin (p + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 2) => k ≤ i),
        (((k.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.castSucc i := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    have h1 : ∑ i : Fin (p + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 2) => i ≤ k),
        ((((k.val + 1 : ℕ) : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.succ i =
      ∑ i : Fin (p + 2), ∑ k : Fin (p + 2),
        if i ≤ k then
          ((((k.val + 1 : ℕ) : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.succ i
        else 0 := by
      simp_rw [Finset.sum_filter]
    have h2 : ∑ i : Fin (p + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 2) => k ≤ i),
        -((((k.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.castSucc i) =
      ∑ i : Fin (p + 2), ∑ k : Fin (p + 2),
        if k ≤ i then
          -((((k.val : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) • f k.castSucc i)
        else 0 := by
      simp_rw [Finset.sum_filter]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceIte, hf i k hik]
      have hs : ((((k.val + 1 : ℕ) : ℤ).negOnePow * (i.val : ℤ).negOnePow : ℤˣ) : ℤ) =
          -((((i.val : ℤ).negOnePow * (k.val : ℤ).negOnePow : ℤˣ) : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ]
        simp [mul_comm]
      rw [hs, neg_smul]
    · simp [hik]
  rw [hswap, add_neg_cancel]

end StrictChains

section Transport

universe v

variable {A : Type} [CommRing A] {I : Type} [PartialOrder I]

/-- Degree transport for a complex of diagrams along an integer equality. -/
@[expose] def transport (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {a b : ℤ} (h : a = b) (i : I) :
    (K.X a).obj i →ₗ[A] (K.X b).obj i :=
  ((K.XIsoOfEq h).hom.app i).hom

@[simp] theorem transport_rfl (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (a : ℤ) (i : I)
    (x : (K.X a).obj i) : transport K rfl i x = x := by
  simp [transport]

@[simp] theorem transport_trans (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {a b c : ℤ}
    (h₁ : a = b) (h₂ : b = c) (i : I) (x : (K.X a).obj i) :
    transport K h₂ i (transport K h₁ i x) = transport K (h₁.trans h₂) i x := by
  subst h₁; subst h₂; simp

theorem transport_map (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {a b : ℤ} (h : a = b)
    {i j : I} (f : i ⟶ j) (x : (K.X a).obj i) :
    ((K.X b).map f).hom (transport K h i x) = transport K h j (((K.X a).map f).hom x) := by
  subst h; simp

theorem transport_d (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {a b a' b' : ℤ}
    (h : a = b) (h' : a' = b') (i : I) (x : (K.X a).obj i) :
    ((K.d b b').app i).hom (transport K h i x) =
      transport K h' i (((K.d a a').app i).hom x) := by
  subst h; subst h'; simp

theorem transport_f {K L : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ} (φ : K ⟶ L)
    {a b : ℤ} (h : a = b) (i : I) (x : (K.X a).obj i) :
    ((φ.f b).app i).hom (transport K h i x) = transport L h i (((φ.f a).app i).hom x) := by
  subst h; simp

theorem transport_whiskerLeft {J : Type} [PartialOrder J] (u : J ⥤ I)
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {a b : ℤ} (h : a = b) (j : J)
    (x : (K.X a).obj (u.obj j)) :
    transport ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex
      (.up ℤ)).obj K) h j x = transport K h (u.obj j) x := by
  subst h; simp

end Transport

section RoosNormTotal

universe v

variable {A : Type} [CommRing A] (I : Type) [PartialOrder I]

/-- Degree-`n` carrier of the normalized Roos total complex (indexed by all strict chains). -/
abbrev RoosNormCarr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) : Type v :=
  ∀ c : Chain I, (K.X (n - (c.1 : ℤ))).obj c.2.last

variable {I}

/-- Total differential of the normalized Roos complex on a single chain component. -/
@[expose] def roosNormDComp (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n m : ℤ)
    (hnm : n + 1 = m) :
    ∀ c : Chain I, RoosNormCarr I K n →ₗ[A] (K.X (m - (c.1 : ℤ))).obj c.2.last
  | ⟨0, σ⟩ =>
    (((K.d (n - (0 : ℕ)) (m - (0 : ℕ))).app σ.last).hom.comp
      (LinearMap.proj (⟨0, σ⟩ : Chain I)))
  | ⟨p' + 1, σ⟩ =>
    ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
      (((K.d (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom.comp
        (LinearMap.proj (⟨p' + 1, σ⟩ : Chain I)))) +
    ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
      (((K.X (m - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom.comp
        ((transport K (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ)) (σ.face j).last).comp
          (LinearMap.proj (⟨p', σ.face j⟩ : Chain I))))

/-- Total differential of the normalized Roos complex between degrees `n` and `m`. -/
@[expose] def roosNormD (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n m : ℤ) :
    ModuleCat.of A (RoosNormCarr I K n) ⟶ ModuleCat.of A (RoosNormCarr I K m) :=
  if hnm : n + 1 = m then
    ModuleCat.ofHom (LinearMap.pi fun c => roosNormDComp K n m hnm c)
  else 0

theorem roosNormD_apply_zero (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {n m : ℤ}
    (hnm : n + 1 = m) (x : RoosNormCarr I K n) (σ : StrictChain I 0) :
    ((roosNormD K n m).hom x) ⟨0, σ⟩ =
      ((K.d (n - (0 : ℕ)) (m - (0 : ℕ))).app σ.last).hom (x ⟨0, σ⟩) := by
  simp only [roosNormD, hnm, ↓reduceDIte]
  rfl

theorem roosNormD_apply_succ (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) {n m : ℤ}
    (hnm : n + 1 = m) (x : RoosNormCarr I K n) (p' : ℕ) (σ : StrictChain I (p' + 1)) :
    ((roosNormD K n m).hom x) ⟨p' + 1, σ⟩ =
      (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
        ((K.d (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom (x ⟨p' + 1, σ⟩) +
      ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
        ((K.X (m - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
          (transport K (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
            (σ.face j).last (x ⟨p', σ.face j⟩)) := by
  simp only [roosNormD, hnm, ↓reduceDIte, ModuleCat.hom_ofHom, LinearMap.pi_apply, roosNormDComp,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

private theorem map_transport_congr (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    {n b : ℤ} {p : ℕ} (h : n - (p : ℤ) = b) {i₀ : I} {τ₁ τ₂ : StrictChain I p} (hτ : τ₁ = τ₂)
    (g₁ : τ₁.last ⟶ i₀) (g₂ : τ₂.last ⟶ i₀) (x : RoosNormCarr I K n) :
    ((K.X b).map g₁).hom (transport K h τ₁.last (x ⟨p, τ₁⟩)) =
      ((K.X b).map g₂).hom (transport K h τ₂.last (x ⟨p, τ₂⟩)) := by
  subst hτ
  rw [Subsingleton.elim g₁ g₂]

theorem roosNormD_comp_d (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ)
    {n m l : ℤ} (hnm : n + 1 = m) (hml : m + 1 = l) :
    roosNormD K n m ≫ roosNormD K m l = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun c => ?_)
  rcases c with ⟨p, σ⟩
  change ((roosNormD K m l).hom ((roosNormD K n m).hom x)) ⟨p, σ⟩ = 0
  cases p with
  | zero =>
    rw [roosNormD_apply_zero K hml, roosNormD_apply_zero K hnm]
    have hdd : ((K.d (n - (0 : ℕ)) (m - (0 : ℕ)) ≫
        K.d (m - (0 : ℕ)) (l - (0 : ℕ))).app σ.last).hom (x ⟨0, σ⟩) = 0 := by
      rw [K.d_comp_d]
      rfl
    exact hdd
  | succ p' =>
    rw [roosNormD_apply_succ K hml]
    have hv : ((K.d (m - ((p' + 1 : ℕ) : ℤ)) (l - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom
        (((K.d (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom
          (x ⟨p' + 1, σ⟩)) = 0 := by
      have hdd := congrArg (fun f => (f.app σ.last).hom (x ⟨p' + 1, σ⟩))
        (K.d_comp_d (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ)) (l - ((p' + 1 : ℕ) : ℤ)))
      exact hdd
    cases p' with
    | zero =>
      rw [roosNormD_apply_succ K hnm]
      simp_rw [roosNormD_apply_zero K hnm]
      simp only [map_add, map_zsmul, map_sum, smul_add, smul_smul, Finset.smul_sum]
      have hv0 : (((((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) * (((0 + 1 : ℕ) : ℤ).negOnePow : ℤ)) •
          ((K.d (m - ((0 + 1 : ℕ) : ℤ)) (l - ((0 + 1 : ℕ) : ℤ))).app σ.last).hom
            (((K.d (n - ((0 + 1 : ℕ) : ℤ)) (m - ((0 + 1 : ℕ) : ℤ))).app σ.last).hom
              (x ⟨0 + 1, σ⟩))) = 0 := by
        rw [hv, smul_zero]
      rw [hv0, zero_add (M := (K.X (l - ((0 + 1 : ℕ) : ℤ))).obj σ.last)]
      have hcomm : ∀ j : Fin 2,
          ((K.d (m - ((0 + 1 : ℕ) : ℤ)) (l - ((0 + 1 : ℕ) : ℤ))).app σ.last).hom
            (((K.X (m - ((0 + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
              (transport K (by omega : n - (0 : ℕ) = m - ((0 + 1 : ℕ) : ℤ)) (σ.face j).last
                (x ⟨0, σ.face j⟩))) =
          ((K.X (l - ((0 + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
            (transport K (by omega : m - (0 : ℕ) = l - ((0 + 1 : ℕ) : ℤ)) (σ.face j).last
              (((K.d (n - (0 : ℕ)) (m - (0 : ℕ))).app (σ.face j).last).hom (x ⟨0, σ.face j⟩))) := by
        intro j
        have hnat := congrArg (fun f => f.hom
          (transport K (by omega : n - (0 : ℕ) = m - ((0 + 1 : ℕ) : ℤ)) (σ.face j).last
            (x ⟨0, σ.face j⟩)))
          ((K.d (m - ((0 + 1 : ℕ) : ℤ)) (l - ((0 + 1 : ℕ) : ℤ))).naturality (σ.faceLastHom j))
        dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        rw [hnat, transport_d K (by omega : n - (0 : ℕ) = m - ((0 + 1 : ℕ) : ℤ))
          (by omega : m - (0 : ℕ) = l - ((0 + 1 : ℕ) : ℤ))]
      simp_rw [hcomm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : (((0 + 1 : ℕ) : ℤ).negOnePow : ℤ) * ((j.val : ℤ).negOnePow : ℤ) =
          -((j.val : ℤ).negOnePow : ℤ) := by simp
      rw [h1, neg_smul, neg_add_cancel]
    | succ p'' =>
      rw [roosNormD_apply_succ K hnm]
      simp_rw [roosNormD_apply_succ K hnm]
      simp only [map_add, map_zsmul, map_sum, smul_add, smul_smul, Finset.smul_sum,
        Finset.sum_add_distrib]
      erw [hv]
      rw [smul_zero, zero_add]
      have hcross : ∀ j : Fin (p'' + 3),
          ((K.d (m - ((p'' + 1 + 1 : ℕ) : ℤ)) (l - ((p'' + 1 + 1 : ℕ) : ℤ))).app σ.last).hom
            (((K.X (m - ((p'' + 1 + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
              (transport K (by omega : n - ((p'' + 1 : ℕ) : ℤ) = m - ((p'' + 1 + 1 : ℕ) : ℤ))
                (σ.face j).last (x ⟨p'' + 1, σ.face j⟩))) =
          ((K.X (l - ((p'' + 1 + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
            (transport K (by omega : m - ((p'' + 1 : ℕ) : ℤ) = l - ((p'' + 1 + 1 : ℕ) : ℤ))
              (σ.face j).last
              (((K.d (n - ((p'' + 1 : ℕ) : ℤ)) (m - ((p'' + 1 : ℕ) : ℤ))).app
                (σ.face j).last).hom (x ⟨p'' + 1, σ.face j⟩))) := by
        intro j
        have hnat := congrArg (fun f => f.hom
          (transport K (by omega : n - ((p'' + 1 : ℕ) : ℤ) = m - ((p'' + 1 + 1 : ℕ) : ℤ))
            (σ.face j).last (x ⟨p'' + 1, σ.face j⟩)))
          ((K.d (m - ((p'' + 1 + 1 : ℕ) : ℤ)) (l - ((p'' + 1 + 1 : ℕ) : ℤ))).naturality
            (σ.faceLastHom j))
        dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        rw [hnat, transport_d K (by omega : n - ((p'' + 1 : ℕ) : ℤ) = m - ((p'' + 1 + 1 : ℕ) : ℤ))
          (by omega : m - ((p'' + 1 : ℕ) : ℤ) = l - ((p'' + 1 + 1 : ℕ) : ℤ))]
      have hcancel :
          ∑ j : Fin (p'' + 3),
            ((((p'' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) * ((j.val : ℤ).negOnePow : ℤ)) •
              ((K.d (m - ((p'' + 1 + 1 : ℕ) : ℤ)) (l - ((p'' + 1 + 1 : ℕ) : ℤ))).app σ.last).hom
                (((K.X (m - ((p'' + 1 + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
                  (transport K (by omega : n - ((p'' + 1 : ℕ) : ℤ) = m - ((p'' + 1 + 1 : ℕ) : ℤ))
                    (σ.face j).last (x ⟨p'' + 1, σ.face j⟩))) +
          ∑ j : Fin (p'' + 3),
            (((j.val : ℤ).negOnePow : ℤ) * (((p'' + 1 : ℕ) : ℤ).negOnePow : ℤ)) •
              ((K.X (l - ((p'' + 1 + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
                (transport K (by omega : m - ((p'' + 1 : ℕ) : ℤ) = l - ((p'' + 1 + 1 : ℕ) : ℤ))
                  (σ.face j).last
                  (((K.d (n - ((p'' + 1 : ℕ) : ℤ)) (m - ((p'' + 1 : ℕ) : ℤ))).app
                    (σ.face j).last).hom (x ⟨p'' + 1, σ.face j⟩))) = 0 := by
        simp_rw [hcross, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← add_smul]
        have hs : ((((p'' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) * ((j.val : ℤ).negOnePow : ℤ)) +
            (((j.val : ℤ).negOnePow : ℤ) * (((p'' + 1 : ℕ) : ℤ).negOnePow : ℤ)) = 0 := by
          have : (((p'' + 1 + 1 : ℕ) : ℤ).negOnePow : ℤ) =
              -(((p'' + 1 : ℕ) : ℤ).negOnePow : ℤ) := by
            rw [show ((p'' + 1 + 1 : ℕ) : ℤ) = ((p'' + 1 : ℕ) : ℤ) + 1 by omega, Int.negOnePow_succ]
            simp
          rw [this]
          ring
        rw [hs, zero_smul]
      rw [← add_assoc, hcancel, zero_add]
      let term : Fin (p'' + 3) → Fin (p'' + 2) → (K.X (l - ((p'' + 1 + 1 : ℕ) : ℤ))).obj σ.last :=
        fun j i =>
          ((K.X (l - ((p'' + 1 + 1 : ℕ) : ℤ))).map
            ((σ.face j).faceLastHom i ≫ σ.faceLastHom j)).hom
            (transport K (by omega : n - (p'' : ℤ) = l - ((p'' + 1 + 1 : ℕ) : ℤ))
              ((σ.face j).face i).last (x ⟨p'', (σ.face j).face i⟩))
      have hterm : ∀ j i,
          ((K.X (l - ((p'' + 1 + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
            (transport K (by omega : m - ((p'' + 1 : ℕ) : ℤ) = l - ((p'' + 1 + 1 : ℕ) : ℤ))
              (σ.face j).last
              (((K.X (m - ((p'' + 1 : ℕ) : ℤ))).map ((σ.face j).faceLastHom i)).hom
                (transport K (by omega : n - (p'' : ℤ) = m - ((p'' + 1 : ℕ) : ℤ))
                  ((σ.face j).face i).last (x ⟨p'', (σ.face j).face i⟩)))) = term j i := by
        intro j i
        rw [← transport_map K (by omega : m - ((p'' + 1 : ℕ) : ℤ) = l - ((p'' + 1 + 1 : ℕ) : ℤ))
          ((σ.face j).faceLastHom i), transport_trans]
        have hc := congrArg (fun f => f.hom
          (transport K (by omega : n - (p'' : ℤ) = l - ((p'' + 1 + 1 : ℕ) : ℤ))
            ((σ.face j).face i).last (x ⟨p'', (σ.face j).face i⟩)))
          ((K.X (l - ((p'' + 1 + 1 : ℕ) : ℤ))).map_comp
            ((σ.face j).faceLastHom i) (σ.faceLastHom j))
        exact hc.symm
      simp_rw [hterm]
      have hsym : ∀ (i j : Fin (p'' + 2)), i ≤ j → term j.succ i = term i.castSucc j :=
        fun i j hij => map_transport_congr K _ (σ.face_face i j hij) _ _ x
      have hds := alt_double_sum_zero term hsym
      simpa only [Units.val_mul] using hds

variable (I)

/-- The finite-width normalized Roos total complex functor on cochain complexes of diagrams. -/
@[expose] def roosNormTotal :
    CochainComplex (I ⥤ ModuleCat.{v} A) ℤ ⥤ CochainComplex (ModuleCat.{v} A) ℤ where
  obj K :=
    { X n := ModuleCat.of A (RoosNormCarr I K n)
      d n m := roosNormD K n m
      shape n m h := by
        have h' : ¬ n + 1 = m := h
        simp [roosNormD, h']
      d_comp_d' n m l hnm hml := roosNormD_comp_d K hnm hml }
  map {K L} φ :=
    { f n := ModuleCat.ofHom (LinearMap.pi fun c =>
        ((φ.f (n - c.1)).app c.2.last).hom.comp (LinearMap.proj c))
      comm' n m hnm := by
        have hnm' : n + 1 = m := hnm
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosNormCarr I K n) => funext fun c => ?_)
        rcases c with ⟨p, σ⟩
        cases p with
        | zero =>
          change ((roosNormD L n m).hom
              (fun c => ((φ.f (n - c.1)).app c.2.last).hom (x c))) ⟨0, σ⟩ =
            ((φ.f (m - (0 : ℕ))).app σ.last).hom (((roosNormD K n m).hom x) ⟨0, σ⟩)
          rw [roosNormD_apply_zero K hnm', roosNormD_apply_zero L hnm']
          exact congrArg (fun f => (f.app σ.last).hom (x ⟨0, σ⟩)) (φ.comm (n - (0 : ℕ)) (m - (0 : ℕ)))
        | succ p' =>
          change ((roosNormD L n m).hom
              (fun c => ((φ.f (n - c.1)).app c.2.last).hom (x c))) ⟨p' + 1, σ⟩ =
            ((φ.f (m - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom
              (((roosNormD K n m).hom x) ⟨p' + 1, σ⟩)
          rw [roosNormD_apply_succ K hnm', roosNormD_apply_succ L hnm']
          simp only [map_add, map_zsmul, map_sum]
          congr 1
          · congr 1
            exact congrArg (fun f => (f.app σ.last).hom (x ⟨p' + 1, σ⟩))
              (φ.comm (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ)))
          · refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            have hnat := congrArg (fun f => f.hom
              (transport K (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
                (σ.face j).last (x ⟨p', σ.face j⟩)))
              ((φ.f (m - ((p' + 1 : ℕ) : ℤ))).naturality (σ.faceLastHom j))
            dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
            rw [← transport_f φ, ← hnat] }
  map_id K := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)
  map_comp f g := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)

@[simp] theorem roosNormTotal_obj_X (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) :
    ((roosNormTotal (A := A) I).obj K).X n = ModuleCat.of A (RoosNormCarr I K n) := rfl

@[simp] theorem roosNormTotal_map_f_apply {K L : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ}
    (φ : K ⟶ L) (n : ℤ) (x : RoosNormCarr I K n) (c : Chain I) :
    (((roosNormTotal (A := A) I).map φ).f n).hom x c =
      ((φ.f (n - (c.1 : ℤ))).app c.2.last).hom (x c) := rfl

/-- Degree-`n` component of the augmentation from ordinary limits into the normalized Roos total
complex: puts the limit projection on length-`0` chains and `0` on positive lengths. -/
@[expose] def roosNormAugF (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) :
    (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj K).X n ⟶
      ModuleCat.of A (RoosNormCarr I K n) :=
  ModuleCat.ofHom (LinearMap.pi fun c =>
    match c with
    | ⟨0, σ⟩ => (transport K (by omega : n = n - (0 : ℕ)) σ.last).comp
        (limit.π (K.X n) σ.last).hom
    | ⟨_ + 1, _⟩ => 0)

/-- Natural augmentation `lim(K) ⟶ roosNormTotal I K`. -/
def roosNormAug :
    (lim : (I ⥤ ModuleCat.{v} A) ⥤ ModuleCat.{v} A).mapHomologicalComplex (.up ℤ) ⟶
      roosNormTotal (A := A) I where
  app K :=
    { f n := roosNormAugF I K n
      comm' n m hnm := by
        have hnm' : n + 1 = m := hnm
        refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun c => ?_)
        rcases c with ⟨p, σ⟩
        cases p with
        | zero =>
          change ((roosNormD K n m).hom ((roosNormAugF I K n).hom a)) ⟨0, σ⟩ =
            transport K (by omega : m = m - (0 : ℕ)) σ.last
              ((limit.π (K.X m) σ.last).hom ((limMap (K.d n m)).hom a))
          rw [roosNormD_apply_zero K hnm']
          have hπ : (limit.π (K.X m) σ.last).hom ((limMap (K.d n m)).hom a) =
              ((K.d n m).app σ.last).hom ((limit.π (K.X n) σ.last).hom a) :=
            congrArg (fun f => f.hom a) (limMap_π (K.d n m) σ.last)
          rw [hπ]
          exact transport_d K (by omega : n = n - (0 : ℕ)) (by omega : m = m - (0 : ℕ)) σ.last _
        | succ p' =>
          cases p' with
          | zero =>
            change ((roosNormD K n m).hom ((roosNormAugF I K n).hom a)) ⟨1, σ⟩ = 0
            rw [roosNormD_apply_succ K hnm']
            have h0 : ((roosNormAugF I K n).hom a) ⟨1, σ⟩ = 0 := rfl
            rw [h0, map_zero, smul_zero, zero_add, Fin.sum_univ_two]
            simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
              Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg, one_smul]
            change ((K.X (m - ((0 + 1 : ℕ) : ℤ))).map (σ.faceLastHom 0)).hom
                (transport K (by omega : n - (0 : ℕ) = m - ((0 + 1 : ℕ) : ℤ)) (σ.face 0).last
                  (transport K (by omega : n = n - (0 : ℕ)) (σ.face 0).last
                    ((limit.π (K.X n) (σ.face 0).last).hom a))) +
              (-1 : ℤ) • ((K.X (m - ((0 + 1 : ℕ) : ℤ))).map (σ.faceLastHom 1)).hom
                (transport K (by omega : n - (0 : ℕ) = m - ((0 + 1 : ℕ) : ℤ)) (σ.face 1).last
                  (transport K (by omega : n = n - (0 : ℕ)) (σ.face 1).last
                    ((limit.π (K.X n) (σ.face 1).last).hom a))) = 0
            rw [transport_trans, transport_trans, transport_map, transport_map]
            have hw0 := congrArg (fun f => f.hom a) (limit.w (K.X n) (σ.faceLastHom 0))
            have hw1 := congrArg (fun f => f.hom a) (limit.w (K.X n) (σ.faceLastHom 1))
            dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw0 hw1
            rw [hw0, hw1, neg_one_smul, add_neg_cancel]
          | succ p'' =>
            change ((roosNormD K n m).hom ((roosNormAugF I K n).hom a)) ⟨p'' + 2, σ⟩ = 0
            rw [roosNormD_apply_succ K hnm']
            have h0 : ((roosNormAugF I K n).hom a) ⟨p'' + 2, σ⟩ = 0 := rfl
            have h1 : ∀ j, ((roosNormAugF I K n).hom a) ⟨p'' + 1, σ.face j⟩ = 0 := fun _ => rfl
            simp [h0, h1] }
  naturality K L φ := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun c => ?_)
    rcases c with ⟨p, σ⟩
    cases p with
    | zero =>
      change transport L (by omega : n = n - (0 : ℕ)) σ.last
          ((limit.π (L.X n) σ.last).hom ((limMap (φ.f n)).hom a)) =
        ((φ.f (n - (0 : ℕ))).app σ.last).hom
          (transport K (by omega : n = n - (0 : ℕ)) σ.last ((limit.π (K.X n) σ.last).hom a))
      have hπ := congrArg (fun f => f.hom a) (limMap_π (φ.f n) σ.last)
      dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
      rw [hπ, transport_f φ]
    | succ p' =>
      change (0 : (L.X (n - ((p' + 1 : ℕ) : ℤ))).obj σ.last) =
        ((φ.f (n - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom 0
      rw [map_zero]

@[simp] theorem roosNormAug_app_f (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) :
    ((roosNormAug (A := A) I).app K).f n = roosNormAugF I K n := by rfl

@[simp] theorem roosNormAugF_apply_zero (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ)
    (a : (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj K).X n)
    (σ : StrictChain I 0) :
    ((roosNormAugF I K n).hom a) ⟨0, σ⟩ =
      transport K (by omega : n = n - (0 : ℕ)) σ.last ((limit.π (K.X n) σ.last).hom a) := rfl

@[simp] theorem roosNormAugF_apply_succ (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ)
    (a : (((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj K).X n)
    (p' : ℕ) (σ : StrictChain I (p' + 1)) :
    ((roosNormAugF I K n).hom a) ⟨p' + 1, σ⟩ = 0 := rfl

/-- Projection from the normalized Roos total complex to the value at a vertex `i : I`. -/
def roosNormProj (i : I) :
    roosNormTotal (A := A) I ⟶
      ((evaluation I (ModuleCat.{v} A)).obj i).mapHomologicalComplex (.up ℤ) where
  app K :=
    { f n := ModuleCat.ofHom ((transport K (by omega : n - (0 : ℕ) = n) i).comp
        (LinearMap.proj (⟨0, StrictChain.singleton i⟩ : Chain I)))
      comm' n m hnm := by
        have hnm' : n + 1 = m := hnm
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosNormCarr I K n) => ?_)
        change ((K.d n m).app i).hom (transport K (by omega : n - (0 : ℕ) = n) i
            (x ⟨0, StrictChain.singleton i⟩)) =
          transport K (by omega : m - (0 : ℕ) = m) i
            (((roosNormD K n m).hom x) ⟨0, StrictChain.singleton i⟩)
        rw [roosNormD_apply_zero K hnm']
        exact transport_d K (by omega : n - (0 : ℕ) = n) (by omega : m - (0 : ℕ) = m) i _ }
  naturality K L φ := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change transport L (by omega : n - (0 : ℕ) = n) i
        (((φ.f (n - (0 : ℕ))).app i).hom (x ⟨0, StrictChain.singleton i⟩)) =
      ((φ.f n).app i).hom (transport K (by omega : n - (0 : ℕ) = n) i
        (x ⟨0, StrictChain.singleton i⟩))
    exact (transport_f φ (by omega) i _).symm

@[simp] theorem roosNormProj_app_f_apply (i : I)
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) (x : RoosNormCarr I K n) :
    (((roosNormProj (A := A) I i).app K).f n).hom x =
      transport K (by omega : n - (0 : ℕ) = n) i (x ⟨0, StrictChain.singleton i⟩) := by rfl

/-- The limit projection to vertex `i`, as a morphism of cochain complexes. -/
@[expose] def limProjComplex (i : I) (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj K ⟶
      (((evaluation I (ModuleCat.{v} A)).obj i).mapHomologicalComplex (.up ℤ)).obj K where
  f n := limit.π (K.X n) i
  comm' n m _ := (limMap_π (K.d n m) i).symm

/-- The augmentation followed by the projection at `i` is the limit projection at `i`. -/
theorem roosNormAug_comp_proj (i : I) (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosNormAug (A := A) I).app K ≫ (roosNormProj (A := A) I i).app K =
      limProjComplex (A := A) I i K := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  change transport K (by omega : n - (0 : ℕ) = n) i
      (transport K (by omega : n = n - (0 : ℕ)) i ((limit.π (K.X n) i).hom a)) =
    (limit.π (K.X n) i).hom a
  rw [transport_trans, transport_rfl]

/-- On a singleton poset (`Unique I`), the projection `roosNormProj` is an isomorphism. -/
def roosNormTotalSingletonIso [Unique I] :
    roosNormTotal (A := A) I ≅
      ((evaluation I (ModuleCat.{v} A)).obj default).mapHomologicalComplex (.up ℤ) := by
  have : ∀ (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ),
      IsIso ((roosNormProj (A := A) I default).app K) := by
    intro K
    have : ∀ n : ℤ, IsIso (((roosNormProj (A := A) I default).app K).f n) := by
      intro n
      let invF : (K.X n).obj default ⟶ ((roosNormTotal (A := A) I).obj K).X n :=
        ModuleCat.ofHom (LinearMap.pi fun c =>
          match c with
          | ⟨0, σ⟩ =>
            have hσ : default = σ.last := Subsingleton.elim _ _
            ((eqToHom (congrArg (K.X (n - (0 : ℕ))).obj hσ) :
              (K.X (n - (0 : ℕ))).obj default ⟶ (K.X (n - (0 : ℕ))).obj σ.last).hom).comp
              (transport K (by omega : n = n - (0 : ℕ)) default)
          | ⟨p' + 1, σ⟩ =>
            False.elim (not_lt_of_ge (le_of_eq (Subsingleton.elim (σ.toFun 1) (σ.toFun 0)))
              (σ.strictMono (by change (0 : ℕ) < 1; omega))))
      refine ⟨invF, ?_, ?_⟩
      · refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosNormCarr I K n) => funext fun c => ?_)
        rcases c with ⟨p, σ⟩
        cases p with
        | zero =>
          have hσ : σ = StrictChain.singleton default := by
            ext i; exact Subsingleton.elim _ _
          subst hσ
          change (eqToHom rfl : (K.X (n - (0 : ℕ))).obj default ⟶ _).hom
              (transport K (by omega : n = n - (0 : ℕ)) default
                (transport K (by omega : n - (0 : ℕ) = n) default
                  (x ⟨0, StrictChain.singleton default⟩))) =
            x ⟨0, StrictChain.singleton default⟩
          rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
          exact (transport_trans K (by omega : n - (0 : ℕ) = n) (by omega : n = n - (0 : ℕ))
            default _).trans (transport_rfl K _ default _)
        | succ p' =>
          exact False.elim (not_lt_of_ge (le_of_eq (Subsingleton.elim (σ.toFun 1) (σ.toFun 0)))
            (σ.strictMono (by change (0 : ℕ) < 1; omega)))
      · refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
        change transport K (by omega : n - (0 : ℕ) = n) default
            ((eqToHom rfl : (K.X (n - (0 : ℕ))).obj default ⟶ _).hom
              (transport K (by omega : n = n - (0 : ℕ)) default a)) = a
        rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, transport_trans, transport_rfl]
    exact HomologicalComplex.Hom.isIso_of_components _
  exact @asIso _ _ _ _ (roosNormProj (A := A) I default) (NatIso.isIso_of_isIso_app _)

@[simp] theorem roosNormTotalSingletonIso_hom [Unique I] :
    (roosNormTotalSingletonIso (A := A) I).hom = roosNormProj (A := A) I default := by rfl

end RoosNormTotal

section Reindex

open scoped Classical

universe v

variable {A : Type} [CommRing A] {I J : Type} [PartialOrder I] [PartialOrder J]

/-- Pull back a normalized Roos cochain along any monotone functor `u : J ⥤ I`: evaluates at
`u ∘ τ` when strict, and returns `0` when `u ∘ τ` collapses an adjacent pair. -/
@[expose] def roosNormPullF (u : J ⥤ I) (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) :
    ModuleCat.of A (RoosNormCarr I K n) ⟶
      ModuleCat.of A (RoosNormCarr J
        ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex (.up ℤ)).obj
          K) n) :=
  ModuleCat.ofHom (LinearMap.pi fun ⟨p, τ⟩ =>
    if h : StrictMono (fun m => u.obj (τ.toFun m)) then
      LinearMap.proj (⟨p, ⟨fun m => u.obj (τ.toFun m), h⟩⟩ : Chain I)
    else 0)

theorem roosNormPullF_apply (u : J ⥤ I) (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ)
    (x : RoosNormCarr I K n) (p : ℕ) (τ : StrictChain J p) :
    ((roosNormPullF u K n).hom x) ⟨p, τ⟩ =
      if h : StrictMono (fun m => u.obj (τ.toFun m)) then
        x ⟨p, ⟨fun m => u.obj (τ.toFun m), h⟩⟩
      else 0 := by
  by_cases h : StrictMono (fun m => u.obj (τ.toFun m))
  · simp only [roosNormPullF, ModuleCat.hom_ofHom, LinearMap.pi_apply, h, ↓reduceDIte]
    rfl
  · simp only [roosNormPullF, ModuleCat.hom_ofHom, LinearMap.pi_apply, h, ↓reduceDIte]
    rfl

/-- If a monotone sequence `f : Fin (p + 2) → I` is not strictly monotone, there is an adjacent
equality `f k.castSucc = f k.succ`. -/
private theorem exists_adj_eq_of_not_strictMono {p : ℕ} {f : Fin (p + 2) → I}
    (hmono : Monotone f) (hnot : ¬ StrictMono f) :
    ∃ k : Fin (p + 1), f k.castSucc = f k.succ := by
  by_contra hall
  push Not at hall
  apply hnot
  intro a b hab
  have hle : f a ≤ f b := hmono (le_of_lt hab)
  refine lt_of_le_of_ne hle fun heq => ?_
  let k : Fin (p + 1) := ⟨a.val, by omega⟩
  have h1 : f a ≤ f k.succ := hmono (show a ≤ k.succ by change a.val ≤ a.val + 1; omega)
  have h2 : f k.succ ≤ f b := hmono (show k.succ ≤ b by change a.val + 1 ≤ b.val; omega)
  have h3 : f k.castSucc = f k.succ := le_antisymm h1 (heq ▸ h2)
  exact hall k h3

/-- Pullback of normalized Roos total complexes along any poset functor `u : J ⥤ I`. -/
def roosNormPull (u : J ⥤ I) :
    roosNormTotal (A := A) I ⟶
      ((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex (.up ℤ) ⋙
        roosNormTotal (A := A) J where
  app K :=
    let K' := (((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex
      (.up ℤ)).obj K
    { f n := roosNormPullF u K n
      comm' n m hnm := by
        have hnm' : n + 1 = m := hnm
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosNormCarr I K n) => funext fun c => ?_)
        rcases c with ⟨p, τ⟩
        cases p with
        | zero =>
          have hstrict : StrictMono (fun a : Fin 1 => u.obj (τ.toFun a)) :=
            fun a b h => absurd h (by omega)
          change ((roosNormD K' n m).hom ((roosNormPullF u K n).hom x)) ⟨0, τ⟩ =
            ((roosNormPullF u K m).hom ((roosNormD K n m).hom x)) ⟨0, τ⟩
          rw [roosNormD_apply_zero K' hnm', roosNormPullF_apply, roosNormPullF_apply]
          simp only [hstrict, ↓reduceDIte]
          rw [roosNormD_apply_zero K hnm']
          rfl
        | succ p' =>
          change ((roosNormD K' n m).hom ((roosNormPullF u K n).hom x)) ⟨p' + 1, τ⟩ =
            ((roosNormPullF u K m).hom ((roosNormD K n m).hom x)) ⟨p' + 1, τ⟩
          rw [roosNormPullF_apply, roosNormD_apply_succ K' hnm', roosNormPullF_apply]
          by_cases hstrict : StrictMono (fun a => u.obj (τ.toFun a))
          · simp only [hstrict, ↓reduceDIte]
            rw [roosNormD_apply_succ K hnm']
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : StrictMono (fun a => u.obj ((τ.face j).toFun a)) :=
              hstrict.comp (Fin.strictMono_succAbove j)
            rw [roosNormPullF_apply]
            simp only [hj, ↓reduceDIte]
            congr 1
            have hhom : u.map (τ.faceLastHom j) =
                (⟨fun a => u.obj (τ.toFun a), hstrict⟩ : StrictChain I (p' + 1)).faceLastHom j :=
              Subsingleton.elim _ _
            change ((K.X (m - ((p' + 1 : ℕ) : ℤ))).map (u.map (τ.faceLastHom j))).hom
                (transport K' (by omega) (τ.face j).last _) =
              ((K.X (m - ((p' + 1 : ℕ) : ℤ))).map
                ((⟨fun a => u.obj (τ.toFun a), hstrict⟩ : StrictChain I (p' + 1)).faceLastHom j)).hom
                (transport K (by omega) (u.obj (τ.face j).last) _)
            rw [hhom]
            erw [transport_whiskerLeft]
            rfl
          · simp only [hstrict, ↓reduceDIte, map_zero, smul_zero, zero_add]
            have hmono : Monotone (fun a => u.obj (τ.toFun a)) :=
              fun a b hab => leOfHom (u.map (homOfLE (τ.strictMono.monotone hab)))
            obtain ⟨k, hk⟩ := exists_adj_eq_of_not_strictMono hmono hstrict
            have hrest : ∀ j : Fin (p' + 2), j ≠ k.castSucc → j ≠ k.succ →
                ¬ StrictMono (fun a => u.obj ((τ.face j).toFun a)) := by
              intro j h1 h2 hjs
              have hjlt : j.val < k.val ∨ k.val + 1 < j.val := by
                have hne1 : j.val ≠ k.val := fun h => h1 (Fin.ext h)
                have hne2 : j.val ≠ k.val + 1 := fun h => h2 (Fin.ext h)
                omega
              rcases hjlt with hlt | hgt
              · let a : Fin (p' + 1) := ⟨k.val - 1, by omega⟩
                let b : Fin (p' + 1) := ⟨k.val, by omega⟩
                have hab : a < b := by change k.val - 1 < k.val; omega
                have hsa : j.succAbove a = k.castSucc := by
                  ext
                  rw [Fin.succAbove_of_le_castSucc _ _ (show j ≤ a.castSucc by
                    change j.val ≤ k.val - 1; omega)]
                  change k.val - 1 + 1 = k.val; omega
                have hsb : j.succAbove b = k.succ := by
                  ext
                  rw [Fin.succAbove_of_le_castSucc _ _ (show j ≤ b.castSucc by
                    change j.val ≤ k.val; omega)]
                have := hjs hab
                change u.obj (τ.toFun (j.succAbove a)) < u.obj (τ.toFun (j.succAbove b)) at this
                rw [hsa, hsb, hk] at this
                exact lt_irrefl _ this
              · let a : Fin (p' + 1) := ⟨k.val, by omega⟩
                let b : Fin (p' + 1) := ⟨k.val + 1, by omega⟩
                have hab : a < b := by change k.val < k.val + 1; omega
                have hsa : j.succAbove a = k.castSucc := by
                  ext
                  rw [Fin.succAbove_of_castSucc_lt _ _ (show a.castSucc < j by
                    change k.val < j.val; omega)]
                have hsb : j.succAbove b = k.succ := by
                  ext
                  rw [Fin.succAbove_of_castSucc_lt _ _ (show b.castSucc < j by
                    change k.val + 1 < j.val; omega)]
                  rfl
                have := hjs hab
                change u.obj (τ.toFun (j.succAbove a)) < u.obj (τ.toFun (j.succAbove b)) at this
                rw [hsa, hsb, hk] at this
                exact lt_irrefl _ this
            have hsum : ∀ j : Fin (p' + 2), j ≠ k.castSucc → j ≠ k.succ →
                ((j.val : ℤ).negOnePow : ℤ) •
                  ((K'.X (m - ((p' + 1 : ℕ) : ℤ))).map (τ.faceLastHom j)).hom
                    (transport K' (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
                      (τ.face j).last (((roosNormPullF u K n).hom x) ⟨p', τ.face j⟩)) = 0 := by
              intro j h1 h2
              rw [roosNormPullF_apply]
              simp only [hrest j h1 h2, ↓reduceDIte, map_zero, smul_zero]
            have hpair :
                ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                  ((K'.X (m - ((p' + 1 : ℕ) : ℤ))).map (τ.faceLastHom j)).hom
                    (transport K' (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
                      (τ.face j).last (((roosNormPullF u K n).hom x) ⟨p', τ.face j⟩)) =
                ((k.castSucc.val : ℤ).negOnePow : ℤ) •
                  ((K'.X (m - ((p' + 1 : ℕ) : ℤ))).map (τ.faceLastHom k.castSucc)).hom
                    (transport K' (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
                      (τ.face k.castSucc).last
                      (((roosNormPullF u K n).hom x) ⟨p', τ.face k.castSucc⟩)) +
                ((k.succ.val : ℤ).negOnePow : ℤ) •
                  ((K'.X (m - ((p' + 1 : ℕ) : ℤ))).map (τ.faceLastHom k.succ)).hom
                    (transport K' (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
                      (τ.face k.succ).last
                      (((roosNormPullF u K n).hom x) ⟨p', τ.face k.succ⟩)) := by
              rw [← Finset.sum_subset (s₁ := {k.castSucc, k.succ}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair (by intro h; exact absurd (congrArg Fin.val h) (by simp))]
              · intro j _ hj
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                exact hsum j hj.1 hj.2
            rw [hpair]
            have hfeq : (fun a => u.obj ((τ.face k.castSucc).toFun a)) =
                (fun a => u.obj ((τ.face k.succ).toFun a)) := by
              funext a
              change u.obj (τ.toFun (k.castSucc.succAbove a)) =
                u.obj (τ.toFun (k.succ.succAbove a))
              by_cases ha : a.val < k.val
              · rw [Fin.succAbove_of_castSucc_lt _ _ (show a.castSucc < k.castSucc by
                    change a.val < k.val; exact ha),
                  Fin.succAbove_of_castSucc_lt _ _ (show a.castSucc < k.succ by
                    change a.val < k.val + 1; omega)]
              · by_cases ha' : a.val = k.val
                · have hca : a.castSucc = k.castSucc := Fin.ext ha'
                  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_eq hca.symm),
                    Fin.succAbove_of_castSucc_lt _ _ (show a.castSucc < k.succ by
                      change a.val < k.val + 1; omega)]
                  have ha1 : a.succ = k.succ := Fin.ext (by simp [ha'])
                  rw [ha1, hca, hk]
                · rw [Fin.succAbove_of_le_castSucc _ _ (show k.castSucc ≤ a.castSucc by
                      change k.val ≤ a.val; omega),
                    Fin.succAbove_of_le_castSucc _ _ (show k.succ ≤ a.castSucc by
                      change k.val + 1 ≤ a.val; omega)]
            by_cases hks : StrictMono (fun a => u.obj ((τ.face k.castSucc).toFun a))
            · have hks' : StrictMono (fun a => u.obj ((τ.face k.succ).toFun a)) := hfeq ▸ hks
              rw [roosNormPullF_apply, roosNormPullF_apply]
              simp only [hks, hks', ↓reduceDIte]
              have hval :
                  ((K'.X (m - ((p' + 1 : ℕ) : ℤ))).map (τ.faceLastHom k.castSucc)).hom
                    (transport K' (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
                      (τ.face k.castSucc).last
                      (x ⟨p', ⟨fun a => u.obj ((τ.face k.castSucc).toFun a), hks⟩⟩)) =
                  ((K'.X (m - ((p' + 1 : ℕ) : ℤ))).map (τ.faceLastHom k.succ)).hom
                    (transport K' (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))
                      (τ.face k.succ).last
                      (x ⟨p', ⟨fun a => u.obj ((τ.face k.succ).toFun a), hks'⟩⟩)) := by
                let σ₁ : StrictChain I p' := ⟨fun a => u.obj ((τ.face k.castSucc).toFun a), hks⟩
                let σ₂ : StrictChain I p' := ⟨fun a => u.obj ((τ.face k.succ).toFun a), hks'⟩
                have hσ : σ₁ = σ₂ := StrictChain.ext hfeq
                have heqdeg : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ) := by omega
                erw [transport_whiskerLeft, transport_whiskerLeft]
                exact map_transport_congr K heqdeg hσ
                  (u.map (τ.faceLastHom k.castSucc)) (u.map (τ.faceLastHom k.succ)) x
              rw [hval, ← add_smul]
              have hsign : ((k.castSucc.val : ℤ).negOnePow : ℤ) +
                  ((k.succ.val : ℤ).negOnePow : ℤ) = 0 := by
                change ((k.val : ℤ).negOnePow : ℤ) + (((k.val + 1 : ℕ) : ℤ).negOnePow : ℤ) = 0
                rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ]
                simp
              rw [hsign, zero_smul]
            · have hks' : ¬ StrictMono (fun a => u.obj ((τ.face k.succ).toFun a)) := hfeq ▸ hks
              rw [roosNormPullF_apply, roosNormPullF_apply]
              simp only [hks, hks', ↓reduceDIte, map_zero, smul_zero, add_zero] }
  naturality K L φ := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosNormCarr I K n) => funext fun c => ?_)
    rcases c with ⟨p, τ⟩
    change ((roosNormPullF u L n).hom (fun c => ((φ.f (n - c.1)).app c.2.last).hom (x c))) ⟨p, τ⟩ =
      ((φ.f (n - p)).app (u.obj τ.last)).hom (((roosNormPullF u K n).hom x) ⟨p, τ⟩)
    rw [roosNormPullF_apply, roosNormPullF_apply]
    by_cases h : StrictMono (fun m => u.obj (τ.toFun m))
    · simp only [h, ↓reduceDIte]
      rfl
    · simp only [h, ↓reduceDIte, map_zero]

@[simp] theorem roosNormPull_app_f (u : J ⥤ I)
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) (n : ℤ) :
    ((roosNormPull (A := A) u).app K).f n = roosNormPullF u K n := by rfl

/-- Reindexing on ordinary degreewise limits of cochain complexes. -/
@[expose] def limPreComplex (u : J ⥤ I) (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    ((lim : (I ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj K ⟶
      ((lim : (J ⥤ ModuleCat.{v} A) ⥤ _).mapHomologicalComplex (.up ℤ)).obj
        ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex (.up ℤ)).obj
          K) where
  f n := limit.pre (K.X n) u
  comm' n m _ := by
    refine limit.hom_ext fun j => ?_
    change limit.pre (K.X n) u ≫
        (limMap (Functor.whiskerLeft u (K.d n m)) ≫ limit.π (u ⋙ K.X m) j) =
      limMap (K.d n m) ≫ (limit.pre (K.X m) u ≫ limit.π (u ⋙ K.X m) j)
    rw [limMap_π, limit.pre_π_assoc, limit.pre_π, limMap_π]
    rfl

/-- Reindexing commutes with the augmentation from limits on the nose. -/
theorem roosNormAug_comp_pull (u : J ⥤ I) (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosNormAug (A := A) I).app K ≫ (roosNormPull (A := A) u).app K =
      limPreComplex (A := A) u K ≫
        (roosNormAug (A := A) J).app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex (.up ℤ)).obj
            K) := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun c => ?_)
  rcases c with ⟨p, τ⟩
  cases p with
  | zero =>
    have hstrict : StrictMono (fun a : Fin 1 => u.obj (τ.toFun a)) :=
      fun a b h => absurd h (by omega)
    change ((roosNormPullF u K n).hom ((roosNormAugF I K n).hom a)) ⟨0, τ⟩ =
      transport _ (by omega : n = n - (0 : ℕ)) τ.last
        ((limit.π (u ⋙ K.X n) τ.last).hom ((limit.pre (K.X n) u).hom a))
    rw [roosNormPullF_apply]
    simp only [hstrict, ↓reduceDIte]
    have hπ := congrArg (fun f => f.hom a) (limit.pre_π (K.X n) u τ.last)
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
    rw [hπ, transport_whiskerLeft]
    rfl
  | succ p' =>
    change ((roosNormPullF u K n).hom ((roosNormAugF I K n).hom a)) ⟨p' + 1, τ⟩ = 0
    rw [roosNormPullF_apply]
    by_cases h : StrictMono (fun a => u.obj (τ.toFun a))
    · simp only [h, ↓reduceDIte]
      rfl
    · simp only [h, ↓reduceDIte]

/-- Reindexing followed by projection at `j` is projection at `u.obj j`. -/
theorem roosNormPull_comp_proj (u : J ⥤ I) (j : J)
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosNormPull (A := A) u).app K ≫
        (roosNormProj (A := A) J j).app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex (.up ℤ)).obj
            K) =
      (roosNormProj (A := A) I (u.obj j)).app K := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosNormCarr I K n) => ?_)
  have hstrict : StrictMono (fun a : Fin 1 => u.obj ((StrictChain.singleton j).toFun a)) :=
    fun a b h => absurd h (by omega)
  change transport _ (by omega : n - (0 : ℕ) = n) j
      (((roosNormPullF u K n).hom x) ⟨0, StrictChain.singleton j⟩) =
    transport K (by omega : n - (0 : ℕ) = n) (u.obj j)
      (x ⟨0, StrictChain.singleton (u.obj j)⟩)
  rw [roosNormPullF_apply]
  simp only [hstrict, ↓reduceDIte]
  erw [transport_whiskerLeft]
  rfl

/-- Pullback along the identity functor is the identity. -/
theorem roosNormPull_id (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosNormPull (A := A) (𝟭 I)).app K = 𝟙 _ := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosNormCarr I K n) => funext fun c => ?_)
  rcases c with ⟨p, τ⟩
  change ((roosNormPullF (𝟭 I) K n).hom x) ⟨p, τ⟩ = x ⟨p, τ⟩
  rw [roosNormPullF_apply]
  have hstrict : StrictMono (fun m => (𝟭 I).obj (τ.toFun m)) := τ.strictMono
  simp only [hstrict, ↓reduceDIte]
  rfl

/-- Pullback is strictly contravariantly functorial in poset functors. -/
theorem roosNormPull_comp {L : Type} [PartialOrder L] (v : L ⥤ J) (u : J ⥤ I)
    (K : CochainComplex (I ⥤ ModuleCat.{v} A) ℤ) :
    (roosNormPull (A := A) (v ⋙ u)).app K =
      (roosNormPull (A := A) u).app K ≫
        (roosNormPull (A := A) v).app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v} A)).obj u).mapHomologicalComplex (.up ℤ)).obj
            K) := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : RoosNormCarr I K n) => funext fun c => ?_)
  rcases c with ⟨p, τ⟩
  change ((roosNormPullF (v ⋙ u) K n).hom x) ⟨p, τ⟩ =
    ((roosNormPullF v _ n).hom ((roosNormPullF u K n).hom x)) ⟨p, τ⟩
  rw [roosNormPullF_apply, roosNormPullF_apply]
  by_cases hv : StrictMono (fun a => v.obj (τ.toFun a))
  · simp only [hv, ↓reduceDIte]
    rw [roosNormPullF_apply]
    by_cases huv : StrictMono (fun a => (v ⋙ u).obj (τ.toFun a))
    · have huv' : StrictMono (fun a => u.obj (v.obj (τ.toFun a))) := huv
      simp only [huv, huv', ↓reduceDIte]
      rfl
    · have huv' : ¬ StrictMono (fun a => u.obj (v.obj (τ.toFun a))) := huv
      simp only [huv, huv', ↓reduceDIte]
      rfl
  · have huv : ¬ StrictMono (fun a => (v ⋙ u).obj (τ.toFun a)) := by
      intro h
      apply hv
      intro a b hab
      have hle : v.obj (τ.toFun a) ≤ v.obj (τ.toFun b) :=
        leOfHom (v.map (homOfLE (τ.strictMono.monotone (le_of_lt hab))))
      refine lt_of_le_of_ne hle fun heq => ?_
      dsimp only at heq
      have hlt : u.obj (v.obj (τ.toFun a)) < u.obj (v.obj (τ.toFun b)) := h hab
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    simp only [hv, huv, ↓reduceDIte]

end Reindex

section AdditiveCommutation

universe v₁ v₂

variable {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂]
  (G : ModuleCat.{v₁} A₁ ⥤ ModuleCat.{v₂} A₂) [G.Additive]

/-- An additive functor preserves finite dependent products of modules strictly on projections. -/
@[expose] def additivePiIso {T : Type} [Finite T] (M : T → ModuleCat.{v₁} A₁) :
    G.obj (ModuleCat.of A₁ (∀ t, M t)) ≅ ModuleCat.of A₂ (∀ t, G.obj (M t)) := by
  letI := Fintype.ofFinite T
  classical
  let π : ∀ t, ModuleCat.of A₁ (∀ t, M t) ⟶ M t := fun t =>
    ModuleCat.ofHom (LinearMap.proj t)
  let ι : ∀ t, M t ⟶ ModuleCat.of A₁ (∀ t, M t) := fun t =>
    ModuleCat.ofHom (LinearMap.single A₁ (fun s => (M s : Type v₁)) t)
  have hsum : ∑ t : T, π t ≫ ι t = 𝟙 (ModuleCat.of A₁ (∀ t, M t)) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
    have h1 : ((∑ t : T, π t ≫ ι t).hom x) s = ∑ t : T, ((π t ≫ ι t).hom x) s := by
      rw [ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_apply]
    rw [h1]
    change ∑ t : T, Pi.single t (x t) s = x s
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [Pi.single_eq_of_ne (Ne.symm hts)]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hcomp : ∀ t s, ι t ≫ π s =
      if h : t = s then eqToHom (by subst h; rfl) else 0 := by
    intro t s
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    by_cases h : t = s
    · subst h; simp [ι, π]
    · simp [ι, π, h]
  refine
    { hom := ModuleCat.ofHom (LinearMap.pi fun t => (G.map (π t)).hom)
      inv := ∑ t : T, ModuleCat.ofHom (LinearMap.proj t) ≫ G.map (ι t)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [Preadditive.comp_sum]
    have hterm : ∀ t : T,
        ModuleCat.ofHom (LinearMap.pi fun s => (G.map (π s)).hom) ≫
          ModuleCat.ofHom (LinearMap.proj t) ≫ G.map (ι t) =
        G.map (π t ≫ ι t) := by
      intro t
      rw [G.map_comp, ← Category.assoc]
      congr 1
    simp_rw [hterm, ← G.map_sum, hsum, G.map_id]
  · refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun s => ?_)
    change (G.map (π s)).hom
        ((∑ t : T, ModuleCat.ofHom (LinearMap.proj t) ≫ G.map (ι t)).hom y) = y s
    rw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
    have hterm : ∀ t : T,
        (G.map (π s)).hom ((ModuleCat.ofHom (LinearMap.proj t) ≫ G.map (ι t)).hom y) =
        if h : t = s then (eqToHom (by subst h; rfl) : G.obj (M t) ⟶ G.obj (M s)).hom (y t)
        else 0 := by
      intro t
      have hc : (G.map (π s)).hom ((ModuleCat.ofHom (LinearMap.proj t) ≫ G.map (ι t)).hom y) =
          (G.map (ι t ≫ π s)).hom (y t) := by
        rw [G.map_comp]; rfl
      rw [hc, hcomp t s]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp only [hts, ↓reduceDIte]
    · intro hs; exact absurd (Finset.mem_univ s) hs

@[simp] theorem additivePiIso_hom_apply {T : Type} [Finite T] (M : T → ModuleCat.{v₁} A₁)
    (x : G.obj (ModuleCat.of A₁ (∀ t, M t))) (t : T) :
    ((additivePiIso G M).hom.hom x) t = (G.map (ModuleCat.ofHom (LinearMap.proj t))).hom x := rfl

variable (I : Type) [PartialOrder I] [Finite I]

/-- Every additive functor `G` commutes strictly with `roosNormTotal I` on cochain complexes. -/
def roosNormTotalCommAdditive :
    roosNormTotal (A := A₁) I ⋙ G.mapHomologicalComplex (.up ℤ) ≅
      ((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ) ⋙
        roosNormTotal (A := A₂) I :=
  NatIso.ofComponents (fun K =>
    HomologicalComplex.Hom.isoOfComponents
      (fun n => additivePiIso G (fun c : Chain I => (K.X (n - (c.1 : ℤ))).obj c.2.last))
      (fun n m hnm => by
        have hnm' : n + 1 = m := hnm
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : G.obj (ModuleCat.of A₁ (RoosNormCarr I K n))) =>
          funext fun c => ?_)
        rcases c with ⟨p, σ⟩
        change ((roosNormD
            ((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K)
            n m).hom ((additivePiIso G _).hom.hom x)) ⟨p, σ⟩ =
          (G.map (ModuleCat.ofHom (LinearMap.proj ⟨p, σ⟩))).hom
            ((G.map (roosNormD K n m)).hom x)
        have hR : (G.map (ModuleCat.ofHom (LinearMap.proj (⟨p, σ⟩ : Chain I)))).hom
            ((G.map (roosNormD K n m)).hom x) =
          (G.map (roosNormD K n m ≫ ModuleCat.ofHom (LinearMap.proj (⟨p, σ⟩ : Chain I)))).hom x := by
          rw [G.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
        rw [hR]
        cases p with
        | zero =>
          rw [roosNormD_apply_zero _ hnm']
          have hproj : roosNormD K n m ≫ ModuleCat.ofHom (LinearMap.proj (⟨0, σ⟩ : Chain I)) =
              ModuleCat.ofHom (LinearMap.proj (⟨0, σ⟩ : Chain I)) ≫
                (K.d (n - (0 : ℕ)) (m - (0 : ℕ))).app σ.last := by
            refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
            exact roosNormD_apply_zero K hnm' y σ
          rw [hproj, G.map_comp]
          rfl
        | succ p' =>
          rw [roosNormD_apply_succ _ hnm']
          have hproj : roosNormD K n m ≫
                ModuleCat.ofHom (LinearMap.proj (⟨p' + 1, σ⟩ : Chain I)) =
              (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                (ModuleCat.ofHom (LinearMap.proj (⟨p' + 1, σ⟩ : Chain I)) ≫
                  (K.d (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ))).app σ.last) +
              ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                (ModuleCat.ofHom (LinearMap.proj (⟨p', σ.face j⟩ : Chain I)) ≫
                  ((K.XIsoOfEq (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))).hom.app
                    (σ.face j).last) ≫
                  (K.X (m - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)) := by
            refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
            change ((roosNormD K n m).hom y) ⟨p' + 1, σ⟩ = _
            rw [roosNormD_apply_succ K hnm']
            simp [ModuleCat.hom_sum, LinearMap.sum_apply, transport]
          rw [hproj, G.map_add, G.map_zsmul, G.map_sum]
          simp only [G.map_zsmul, G.map_comp, ModuleCat.hom_add, ModuleCat.hom_zsmul,
            ModuleCat.hom_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have htr : ∀ (a b : ℤ) (heq : a = b),
              G.map ((K.XIsoOfEq heq).hom.app (σ.face j).last) =
              (((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj
                K).XIsoOfEq heq).hom.app (σ.face j).last := by
            intro a b heq
            subst heq
            simp
          change _ = (G.map ((K.X (m - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j))).hom
              ((G.map ((K.XIsoOfEq (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ))).hom.app
                (σ.face j).last)).hom
                ((G.map (ModuleCat.ofHom (LinearMap.proj (⟨p', σ.face j⟩ : Chain I)))).hom x))
          rw [htr]
          rfl))
    (fun {K L} φ => by
      ext n : 1
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : G.obj (ModuleCat.of A₁ (RoosNormCarr I K n))) =>
        funext fun c => ?_)
      change (G.map (ModuleCat.ofHom (LinearMap.proj c))).hom
          ((G.map (ModuleCat.ofHom (LinearMap.pi fun d : Chain I =>
            ((φ.f (n - (d.1 : ℤ))).app d.2.last).hom.comp (LinearMap.proj d)))).hom x) =
        (G.map ((φ.f (n - (c.1 : ℤ))).app c.2.last)).hom
          ((G.map (ModuleCat.ofHom (LinearMap.proj c))).hom x)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
        ← G.map_comp, ← G.map_comp]
      rfl)

/-- `roosNormTotalCommAdditive` commutes with reindexing `roosNormPull u` on the nose. -/
theorem roosNormTotalCommAdditive_pull {J : Type} [PartialOrder J] [Finite J] (u : J ⥤ I)
    (K : CochainComplex (I ⥤ ModuleCat.{v₁} A₁) ℤ) :
    (G.mapHomologicalComplex (.up ℤ)).map ((roosNormPull (A := A₁) u).app K) ≫
        (roosNormTotalCommAdditive G J).hom.app
          ((((Functor.whiskeringLeft J I (ModuleCat.{v₁} A₁)).obj u).mapHomologicalComplex (.up ℤ)).obj
            K) =
      (roosNormTotalCommAdditive G I).hom.app K ≫
        (roosNormPull (A := A₂) u).app
          ((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K) := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : G.obj (ModuleCat.of A₁ (RoosNormCarr I K n))) =>
    funext fun ⟨p, τ⟩ => ?_)
  change (G.map (ModuleCat.ofHom (LinearMap.proj (⟨p, τ⟩ : Chain J)))).hom
      ((G.map (roosNormPullF u K n)).hom x) =
    ((roosNormPullF u
      ((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K) n).hom
      ((additivePiIso G _).hom.hom x)) ⟨p, τ⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← G.map_comp, roosNormPullF_apply]
  by_cases h : StrictMono (fun a => u.obj (τ.toFun a))
  · simp only [h, ↓reduceDIte]
    have hcomp : roosNormPullF u K n ≫ ModuleCat.ofHom (LinearMap.proj (⟨p, τ⟩ : Chain J)) =
        ModuleCat.ofHom (LinearMap.proj (⟨p, ⟨fun a => u.obj (τ.toFun a), h⟩⟩ : Chain I)) := by
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      change ((roosNormPullF u K n).hom y) ⟨p, τ⟩ = _
      rw [roosNormPullF_apply]
      simp only [h, ↓reduceDIte]
      rfl
    rw [hcomp]
    rfl
  · simp only [h, ↓reduceDIte]
    have hcomp : roosNormPullF u K n ≫ ModuleCat.ofHom (LinearMap.proj (⟨p, τ⟩ : Chain J)) = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      change ((roosNormPullF u K n).hom y) ⟨p, τ⟩ = 0
      rw [roosNormPullF_apply]
      simp only [h, ↓reduceDIte]
    rw [hcomp, G.map_zero]
    rfl

/-- `roosNormTotalCommAdditive` commutes with vertex projection `roosNormProj i` on the nose. -/
theorem roosNormTotalCommAdditive_proj (i : I)
    (K : CochainComplex (I ⥤ ModuleCat.{v₁} A₁) ℤ) :
    (roosNormTotalCommAdditive G I).hom.app K ≫
        (roosNormProj (A := A₂) I i).app
          ((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K) =
      (G.mapHomologicalComplex (.up ℤ)).map ((roosNormProj (A := A₁) I i).app K) := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : G.obj (ModuleCat.of A₁ (RoosNormCarr I K n))) => ?_)
  have htr : ∀ (a b : ℤ) (heq : a = b),
      G.map ((K.XIsoOfEq heq).hom.app i) =
      (((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K).XIsoOfEq
        heq).hom.app i := by
    intro a b heq
    subst heq
    simp
  change ((((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K).XIsoOfEq
      (by omega : n - (0 : ℕ) = n)).hom.app i).hom
      ((G.map (ModuleCat.ofHom (LinearMap.proj (⟨0, StrictChain.singleton i⟩ : Chain I)))).hom x) =
    (G.map (ModuleCat.ofHom (LinearMap.proj (⟨0, StrictChain.singleton i⟩ : Chain I)) ≫
      (K.XIsoOfEq (by omega : n - (0 : ℕ) = n)).hom.app i)).hom x
  rw [G.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, htr]

end AdditiveCommutation

end Masullo.Foundations.PrismaticSite.RoosLimit
