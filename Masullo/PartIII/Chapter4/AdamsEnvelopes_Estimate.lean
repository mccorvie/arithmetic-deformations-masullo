module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Nat.Prime.Defs
import Masullo.PartIII.Chapter4.AdamsEnvelopes_Monomials
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination

/-! # Denominators in a truncated Adams envelope

Complete III.4.2.1.2, pp. 311–312. Invert the prime generator temporarily,
adjoin the division towers of the equations and of h^(Q-1)/π, then clear
the normalized division factors by their unit reductions modulo h.
-/

public section
noncomputable section
namespace Masullo.ADIII.AdamsEstimate

variable {P T R : Type} [CommRing P] [CommRing T] [Algebra P T] [CommRing R]
local notation "i" => algebraMap P T

section
variable (K : Ideal P) (π : P) (W : ℕ → ℕ)

-- Record ordinary order and a bound on the power of π in the denominator.
-- A term of order d has denominator exponent at most W (2d). Only d < r
-- can contribute to evaluation modulo K^r.
private def terms : Set T :=
  {x | ∃ d m : ℕ, m ≤ W (2 * d) ∧ ∃ f ∈ K ^ d, i π ^ m * x = i f}

private theorem mul_terms (hW : ∀ a b, W a + W b ≤ W (a + b)) {x y : T}
    (hx : x ∈ terms K π W) (hy : y ∈ terms K π W) : x * y ∈ terms K π W := by
  obtain ⟨d, m, hm, f, hf, hx⟩ := hx
  obtain ⟨e, n, hn, g, hg, hy⟩ := hy
  refine ⟨d + e, m + n, ?_, f * g, ?_, ?_⟩
  · rw [Nat.mul_add]
    exact (Nat.add_le_add hm hn).trans (hW _ _)
  · rw [pow_add]
    exact Ideal.mul_mem_mul hf hg
  · rw [pow_add, mul_mul_mul_comm, hx, hy, map_mul]

private theorem adjoin_terms (hW : ∀ a b, W a + W b ≤ W (a + b)) (s : Set T)
    (hs : s ⊆ terms K π W) {x : T} (hx : x ∈ Algebra.adjoin P s) :
    x ∈ AddSubmonoid.closure (terms K π W) := by
  let U : AddSubmonoid T := AddSubmonoid.closure (terms K π W)
  have hm (x y : T) (hx : x ∈ U) (hy : y ∈ U) : x * y ∈ U := by
    induction hx using AddSubmonoid.closure_induction with
    | zero => rw [zero_mul]; exact U.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact U.add_mem ha hb
    | mem z hz =>
      induction hy using AddSubmonoid.closure_induction with
      | zero => rw [mul_zero]; exact U.zero_mem
      | add a b _ _ ha hb => rw [mul_add]; exact U.add_mem ha hb
      | mem w hw => exact AddSubmonoid.subset_closure (mul_terms K π W hW hz hw)
  induction hx using Algebra.adjoin_induction with
  | mem _ h => exact AddSubmonoid.subset_closure (hs h)
  | algebraMap x =>
    exact AddSubmonoid.subset_closure
      ⟨0, 0, Nat.zero_le _, x, by rw [pow_zero, Ideal.one_eq_top]; trivial, by rw [pow_zero, one_mul]⟩
  | add _ _ _ _ ha hb => exact U.add_mem ha hb
  | mul _ _ _ _ ha hb => exact hm _ _ ha hb

private theorem clear_terms (hW : Monotone W) (g : T →+* R) (r : ℕ)
    (hg : ∀ x ∈ K ^ r, g (i x) = 0) (hπ : IsUnit (i π))
    (x : T) (hx : x ∈ AddSubmonoid.closure (terms K π W)) :
    ∃ f, g (i π) ^ W (2 * r - 2) * g x = g (i f) := by
  induction hx using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, by rw [map_zero, mul_zero, map_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, mul_add, hx, hy, map_add, map_add]⟩
  | mem x hx =>
    obtain ⟨d, m, hm, f, hf, he⟩ := hx
    by_cases hd : d < r
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (hm.trans (hW (show 2 * d ≤ 2 * r - 2 by omega)))
      refine ⟨π ^ t * f, ?_⟩
      rw [ht, add_comm m, pow_add, mul_assoc, ← map_pow g _ m, ← map_mul, he,
        map_mul (algebraMap P T), map_pow, map_mul, map_pow]
    · have h := congrArg g he
      rw [map_mul, map_pow, hg f (Ideal.pow_le_pow_right (by omega : r ≤ d) hf)] at h
      exact ⟨0, by rw [((hπ.map g).pow m).mul_right_eq_zero.mp h, mul_zero, map_zero, map_zero]⟩

end

section
variable (Q : ℕ) (π : P) (t : T)

private def tower (y : T) : ℕ → T
  | 0 => y
  | n + 1 => t * tower y n ^ Q

private def generators (K : Ideal P) (h : P) : Set T :=
  {x | ∃ y, ((∃ f ∈ K, y = i f) ∨ y = t * i h ^ (Q - 1)) ∧ ∃ n, x = tower Q t y n}

private theorem generators_terms (ht : i π * t = 1) (K : Ideal P) (h : P) (hh : h ∈ K)
    (hQ : 1 < Q) (W : ℕ → ℕ) (hw : 1 ≤ W (2 * (Q - 1)))
    (hstep : ∀ n, 0 < n → W n * Q + 1 ≤ W (n * Q)) :
    generators Q t K h ⊆ terms K π W := by
  rintro _ ⟨y, hy, n, rfl⟩
  suffices ∃ d m : ℕ, 0 < d ∧ m ≤ W (2 * d) ∧ ∃ f ∈ K ^ d, i π ^ m * tower Q t y n = i f by
    obtain ⟨d, m, _, h⟩ := this
    exact ⟨d, m, h⟩
  induction n with
  | zero =>
    rcases hy with ⟨f, hf, rfl⟩ | rfl
    · exact ⟨1, 0, one_pos, Nat.zero_le _, f, by rw [pow_one]; exact hf, by rw [pow_zero, one_mul]; rfl⟩
    · exact ⟨Q - 1, 1, by omega, hw, h ^ (Q - 1), Ideal.pow_mem_pow hh _,
        by rw [tower, pow_one, ← mul_assoc, ht, one_mul, map_pow]⟩
  | succ n ih =>
    obtain ⟨d, m, hd, hm, f, hf, he⟩ := ih
    refine ⟨d * Q, m * Q + 1, Nat.mul_pos hd (by omega), ?_, f ^ Q, ?_, ?_⟩
    · rw [← Nat.mul_assoc]
      exact (Nat.add_le_add (Nat.mul_le_mul_right Q hm) le_rfl).trans (hstep (2 * d) (by omega))
    · rw [pow_mul]
      exact Ideal.pow_mem_pow hf _
    · rw [tower, pow_succ, mul_assoc, ← mul_assoc (i π) t, ht, one_mul, pow_mul,
        ← mul_pow, he, map_pow]
end

section

variable {Q : ℕ} {π : P} {t : T} {φ : T →+* T} {δ : T → T}

private theorem next_aux (hQ : 1 < Q) (ht : i π * t = 1) (x : T) :
    t * t * x ^ Q = (i π) ^ (Q - 2) * (t * x) ^ Q := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ Q from hQ)
  rw [hm, Nat.add_sub_cancel_left, mul_pow, pow_add t, ← mul_assoc, mul_left_comm _ (t ^ 2),
    ← mul_pow, ht, one_pow, mul_one, pow_two]

-- The towers attached to K and the extra element z generate a stable algebra.
private theorem stable (hQ : 1 < Q) (ht : i π * t = 1)
    (hδ : ∀ x, i π * δ x = φ x - x ^ Q)
    (hbase : ∀ x, δ (i x) ∈ (i).range)
    {p e : ℕ} (hp : p.Prime) (hq : Q = p ^ e) (hk : π ∣ (p : P))
    (K : Ideal P) (h d : P) (hd : π ∣ d - h ^ (Q - 1))
    (hφh : φ (i h) = i h * i d) (u : P) (hφt : φ t = t * i u) :
    let A := Algebra.adjoin P (generators Q t K h)
    t * i d ∈ A ∧ (∀ f ∈ K, t * φ (i f) ∈ A) ∧ ∀ z ∈ A, δ z ∈ A := by
  intro A
  let z := t * i h ^ (Q - 1)
  have hz : z ∈ A := Algebra.subset_adjoin ⟨z, Or.inr rfl, 0, rfl⟩
  have hdA : t * i d ∈ A := by
    obtain ⟨r, hr⟩ := hd
    have hh : t * i d = i r + z := by
      rw [sub_eq_iff_eq_add.mp hr, map_add, map_mul, map_pow, mul_add, ← mul_assoc,
        mul_comm t, ht, one_mul]
    exact hh.symm ▸ A.add_mem (A.algebraMap_mem r) hz
  have hx (x : T) : t * φ x = δ x + t * x ^ Q := by
    rw [← sub_add_cancel (φ x) (x ^ Q), ← hδ, mul_add, ← mul_assoc, mul_comm t, ht, one_mul]
  have hf (f : P) (hf : f ∈ K) : t * φ (i f) ∈ A := by
    obtain ⟨r, hr⟩ := hbase f
    rw [hx, ← hr]
    exact A.add_mem (A.algebraMap_mem _) (Algebra.subset_adjoin ⟨i f, Or.inl ⟨f, hf, rfl⟩, 1, rfl⟩)
  have hz' : t * φ z ∈ A := by
    have he : t * φ z = i u * (z * (i π ^ (Q - 2) * (t * i d) ^ (Q - 1))) := by
      dsimp only [z]
      rw [map_mul, map_pow, hφt, hφh, mul_pow]
      have haux : t * i d ^ (Q - 1) = i π ^ (Q - 2) * (t * i d) ^ (Q - 1) := by
        rw [mul_pow, show t ^ (Q - 1) = t ^ (Q - 2) * t by rw [← pow_succ, show Q - 2 + 1 = Q - 1 by omega],
          ← mul_assoc, ← mul_assoc, ← mul_pow, ht, one_pow, one_mul]
      rw [← haux]
      ring
    rw [he]
    exact A.mul_mem (A.algebraMap_mem _) (A.mul_mem hz
      (A.mul_mem (A.pow_mem (A.algebraMap_mem _) _) (A.pow_mem hdA _)))
  refine ⟨hdA, hf, AdamsFibre.stable_adjoin (isUnit_of_dvd_one ⟨t, ht.symm⟩).isRegular
    hδ hp hq hk hbase _ ?_⟩
  rintro _ ⟨y, hy, n, rfl⟩
  have hh : t * φ (tower Q t y n) ∈ A := by
    induction n with
    | zero =>
      rcases hy with ⟨f, hf', rfl⟩ | rfl
      · exact hf f hf'
      · exact hz'
    | succ n ih =>
      rw [tower, map_mul, map_pow, hφt, ← mul_assoc, ← mul_assoc, mul_right_comm,
        next_aux hQ ht]
      exact A.mul_mem (A.mul_mem (A.pow_mem (A.algebraMap_mem _) _) (A.pow_mem ih _))
        (A.algebraMap_mem _)
  have hh' : t * tower Q t y n ^ Q ∈ A := Algebra.subset_adjoin ⟨y, hy, n + 1, rfl⟩
  exact (add_sub_cancel_right _ _ : δ (tower Q t y n) + t * tower Q t y n ^ Q -
    t * tower Q t y n ^ Q = _) ▸ A.sub_mem ((hx _) ▸ hh) hh'

end

section
variable (A : Subalgebra P T)

/-- Elements of the tower algebra reducing modulo h to a unit from the base. -/
private def denoms (h : P) : Submonoid T where
  carrier := {s | s ∈ A ∧ ∃ u : Pˣ, i h ∣ s - i u.val}
  one_mem' := ⟨A.one_mem, 1, by rw [Units.val_one, map_one, sub_self]; exact dvd_zero _⟩
  mul_mem' := by
    rintro s t ⟨hs, u, hu⟩ ⟨ht, v, hv⟩
    refine ⟨A.mul_mem hs ht, u * v, ?_⟩
    rw [Units.val_mul, map_mul, show s * t - i u.val * i v.val =
      (s - i u.val) * t + i u.val * (t - i v.val) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right hv _)

private def clear (h : P) : Subalgebra P T where
  carrier := {x | ∃ s ∈ denoms A h, s * x ∈ A}
  algebraMap_mem' x := ⟨1, one_mem _, A.mul_mem A.one_mem (A.algebraMap_mem _)⟩
  one_mem' := ⟨1, one_mem _, A.mul_mem A.one_mem A.one_mem⟩
  zero_mem' := ⟨1, one_mem _, A.mul_mem A.one_mem A.zero_mem⟩
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, mul_mem hs ht, ?_⟩
    rw [mul_add, mul_assoc, mul_left_comm, mul_assoc]
    exact A.add_mem (A.mul_mem ht.1 hx) (A.mul_mem hs.1 hy)
  mul_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    exact ⟨s * t, mul_mem hs ht, by rw [mul_mul_mul_comm]; exact A.mul_mem hx hy⟩

private theorem clear_stable (h : P) {Q : ℕ} {π : P} {φ : T →+* T} {δ : T → T}
    (hπ : IsUnit (i π)) (hδ : ∀ x, i π * δ x = φ x - x ^ Q)
    (hA : ∀ x ∈ A, δ x ∈ A) (ψ : P →+* P) (hψ : ∀ x, φ (i x) = i (ψ x))
    (hh : i h ∣ φ (i h)) : ∀ x ∈ clear A h, δ x ∈ clear A h := by
  rintro x ⟨s, hs, hx⟩
  have hφs : φ s ∈ denoms A h := by
    obtain ⟨u, hu⟩ := hs.2
    refine ⟨?_, Units.map ψ.toMonoidHom u, ?_⟩
    · rw [← sub_add_cancel (φ s) (s ^ Q), ← hδ]
      exact A.add_mem (A.mul_mem (A.algebraMap_mem _) (hA _ hs.1)) (A.pow_mem hs.1 _)
    · have hd := hh.trans (map_dvd φ hu)
      rw [map_sub, hψ] at hd
      exact hd
  refine ⟨s ^ Q * φ s, mul_mem (pow_mem hs _) hφs, ?_⟩
  have he : s ^ Q * φ s * δ x = s ^ Q * δ (s * x) - (s * x) ^ Q * δ s := by
    apply hπ.mul_left_cancel
    rw [mul_sub, mul_left_comm (i π), mul_left_comm (i π), mul_left_comm (i π),
      hδ, hδ, hδ, mul_pow, map_mul]
    ring
  rw [he]
  exact A.sub_mem (A.mul_mem (A.pow_mem hs.1 _) (hA _ hx))
    (A.mul_mem (A.pow_mem hx _) (hA _ hs.1))

private theorem clear_eval (h : P) (g : T →+* R) (hn : IsNilpotent (g (i h))) (x : T)
    (hx : x ∈ clear A h) : ∃ y ∈ A, g y = g x := by
  obtain ⟨s, ⟨hs, u, hu⟩, hx⟩ := hx
  let B := A.toSubring.map g
  let f := g.comp (algebraMap P T)
  let a := f.codRestrict B (fun x ↦ ⟨i x, A.algebraMap_mem _, rfl⟩)
  let b : B := ⟨g s, s, hs, rfl⟩
  have hn' : IsNilpotent (b - a u.val) := by
    apply (IsNilpotent.map_iff B.subtype_injective).mp
    rw [map_sub]
    change IsNilpotent (g s - g (i u.val))
    rw [← map_sub]
    obtain ⟨t, ht⟩ := hu
    rw [ht, map_mul]
    obtain ⟨n, hn⟩ := hn
    exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩
  have hb : IsUnit b := by
    simpa only [sub_add_cancel] using
      hn'.isUnit_add_right_of_commute (u.isUnit.map a) (Commute.all _ _)
  obtain ⟨d, hd⟩ := hb.exists_right_inv
  have he : g s * d.val = 1 := congrArg Subtype.val hd
  have hm := B.mul_mem d.property (show g (s * x) ∈ B from ⟨_, hx, rfl⟩)
  rw [map_mul, ← mul_assoc, mul_comm _ (g s), he, one_mul] at hm
  exact hm
end

section
variable {L : Type} [CommRing L] [Algebra P L]

private theorem eval_after_inverting {Q p e : ℕ} (hp : p.Prime) (hq : Q = p ^ e)
    (hQ : 1 < Q) (K : Ideal P) (h d π : P) (hh : h ∈ K) (hk : π ∣ (p : P))
    (hd : π ∣ d - h ^ (Q - 1)) (hd' : h ∣ d - π)
    (u : Pˣ) (ψ : P →+* P) (hψ : ψ h = h * d)
    (φ : T →+* T) (hφ : ∀ x, φ (i x) = i (ψ x)) (t : T) (ht : i π * t = 1)
    (hφt : φ t = t * i (↑u⁻¹)) (δ : T → T) (hδ : ∀ x, i π * δ x = φ x - x ^ Q)
    (hbase : ∀ x, δ (i x) ∈ (i).range)
    (j : L →+* T) (hj : ∀ x, j (algebraMap P L x) = i x)
    (δ₀ : L → L) (hd₀ : ∀ x, j (δ₀ x) = δ (j x))
    (b : P → L) (hb : ∀ x, φ (i x) = i d * j (b x))
    (A : Subalgebra P L) (hA : A = sInf {E | (∀ x ∈ K, b x ∈ E) ∧ ∀ z ∈ E, δ₀ z ∈ E})
    (W : ℕ → ℕ) (hm : Monotone W) (ha : ∀ a b, W a + W b ≤ W (a + b))
    (hw : 1 ≤ W (2 * (Q - 1))) (hstep : ∀ n, 0 < n → W n * Q + 1 ≤ W (n * Q))
    (g : T →+* R) (r : ℕ) (hg : ∀ x ∈ K ^ r, g (i x) = 0)
    (x : L) (hx : x ∈ A) : ∃ f, g (i π) ^ W (2 * r - 2) * g (j x) = g (i f) := by
  let V := Algebra.adjoin P (generators Q t K h)
  have hπ : IsUnit (i π) := isUnit_of_dvd_one ⟨t, ht.symm⟩
  have hφh : φ (i h) = i h * i d := by rw [hφ, hψ, map_mul]
  obtain ⟨hu, hf, hV⟩ := stable hQ ht hδ hbase hp hq hk K h d hd hφh _ hφt
  let l : L →ₐ[P] T := { toRingHom := j, commutes' := hj }
  have hle : A ≤ (clear V h).comap l := by
    apply hA.le.trans
    apply sInf_le
    constructor
    · intro y hy
      refine ⟨t * i d, ⟨hu, 1, ?_⟩, ?_⟩
      · rw [Units.val_one, map_one, ← ht, mul_comm (i π), ← mul_sub, ← map_sub]
        exact dvd_mul_of_dvd_right (map_dvd (algebraMap P T) hd') _
      · change t * i d * j (b y) ∈ V
        rw [mul_assoc, ← hb]
        exact hf y hy
    · intro z hz
      change j (δ₀ z) ∈ clear V h
      rw [hd₀]
      exact clear_stable V h hπ hδ hV ψ hφ ⟨_, hφh⟩ _ hz
  have hn : IsNilpotent (g (i h)) :=
    ⟨r, by rw [← map_pow, ← map_pow]; exact hg _ (Ideal.pow_mem_pow hh _)⟩
  obtain ⟨y, hy, he⟩ := clear_eval V h g hn (j x) (hle hx)
  rw [← he]
  exact clear_terms K π W hm g r hg hπ y
    (adjoin_terms K π W ha _ (generators_terms Q π t ht K h hh hQ W hw hstep) hy)

/-- Paper: Complete III.4.2.1.2, pp. 311–312. For a one-place algebra of fractions,
a scalar with exponent W(2r-2) clears the image modulo the rth power of K. -/
theorem bound {Q p e : ℕ} (hp : p.Prime) (hq : Q = p ^ e)
    (hQ : 1 < Q) (K : Ideal P) (h d π : P) (hh : h ∈ K) (hk : π ∣ (p : P))
    (hd : π ∣ d - h ^ (Q - 1)) (hd' : h ∣ d - π)
    (u : Pˣ) (ψ : P →+* P) (hψ : ψ h = h * d) (hu : ψ π = π * u)
    (φ₀ : L →+* L) (hφ : ∀ x, φ₀ (algebraMap P L x) = algebraMap P L (ψ x))
    (δ₀ : L → L) (hδ₀ : ∀ x, algebraMap P L π * δ₀ x = φ₀ x - x ^ Q)
    (hbase : ∀ x, δ₀ (algebraMap P L x) ∈ (algebraMap P L).range)
    (b : P → L) (hb : ∀ x, φ₀ (algebraMap P L x) = algebraMap P L d * b x)
    (A : Subalgebra P L) (hA : A = sInf {E | (∀ x ∈ K, b x ∈ E) ∧ ∀ z ∈ E, δ₀ z ∈ E})
    (W : ℕ → ℕ) (hm : Monotone W) (ha : ∀ a b, W a + W b ≤ W (a + b))
    (hw : 1 ≤ W (2 * (Q - 1))) (hstep : ∀ n, 0 < n → W n * Q + 1 ≤ W (n * Q))
    (f : L →+* R) (r : ℕ) (hf : ∀ x ∈ K ^ r, f (algebraMap P L x) = 0)
    (hfπ : IsUnit (f (algebraMap P L π))) (x : L) (hx : x ∈ A) :
    ∃ y, f (algebraMap P L π) ^ W (2 * r - 2) * f x = f (algebraMap P L y) := by
  let a := algebraMap P L
  let D := Localization.Away (a π)
  let j := algebraMap L D
  let l := algebraMap P D
  have hj (x : P) : j (a x) = l x := (IsScalarTower.algebraMap_apply P L D _).symm
  have hπ : IsUnit (l π) := (hj π) ▸ IsLocalization.Away.algebraMap_isUnit (S := D) (a π)
  obtain ⟨t, ht⟩ := hπ.exists_right_inv
  have htu : IsUnit ((j.comp φ₀) (a π)) := by
    rw [RingHom.comp_apply, hφ, hu, map_mul, map_mul, hj]
    exact hπ.mul ((u.isUnit.map a).map j)
  let φ : D →+* D := IsLocalization.Away.lift (a π) htu
  have hφj (y : L) : φ (j y) = j (φ₀ y) := IsLocalization.Away.lift_eq (a π) htu _
  have hφl (y : P) : φ (l y) = l (ψ y) := by rw [← hj, hφj, hφ, hj]
  have hφt : φ t = t * l ↑u⁻¹ := by
    have he := congrArg φ ht
    rw [map_mul, hφl, hu, map_mul, map_one] at he
    apply (hπ.mul (u.isUnit.map l)).mul_left_cancel
    rw [he, mul_mul_mul_comm, ht, ← map_mul, Units.mul_inv, map_one, one_mul]
  let δ (y : D) := t * (φ y - y ^ Q)
  have hδ (y : D) : l π * δ y = φ y - y ^ Q := by
    dsimp only [δ]
    rw [← mul_assoc, ht, one_mul]
  have hd₀ (y : L) : j (δ₀ y) = δ (j y) := by
    apply hπ.mul_left_cancel
    rw [hδ, ← hj, ← map_mul, hδ₀, map_sub, map_pow, hφj]
  have hbase' (y : P) : δ (l y) ∈ l.range := by
    obtain ⟨z, hz⟩ := hbase y
    exact ⟨z, by rw [← hj, hz, hd₀, hj]⟩
  let g : D →+* R := IsLocalization.Away.lift (a π) hfπ
  have hg (y : L) : g (j y) = f y := IsLocalization.Away.lift_eq (a π) hfπ _
  obtain ⟨y, hy⟩ := eval_after_inverting hp hq hQ K h d π hh hk hd hd' u ψ hψ φ hφl t ht
    hφt δ hδ hbase' j hj δ₀ hd₀ b (fun y ↦ by rw [← hj, hφj, hb, map_mul, hj]) A hA
    W hm ha hw hstep g r (fun y hy ↦ by rw [← hj, hg]; exact hf y hy) x hx
  refine ⟨y, ?_⟩
  rw [← hj, ← hj, hg, hg, hg] at hy
  exact hy

end
end Masullo.ADIII.AdamsEstimate
