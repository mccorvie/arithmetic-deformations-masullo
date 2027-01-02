module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.RingTheory.AdjoinRoot

/-!
# Lifting an approximate power basis

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `A → B` be rings complete for
`d ∈ A`, and let `Z ∈ B`. Suppose that modulo `d ^ (2 p)` the element `Z` solves
`Z ^ p - d ^ (p - 1) Z = β`, that the powers `1, …, Z ^ (p - 1)` span `d ^ p B`, and that they are
independent with bounded denominators. If `d ^ p` divides `p`, then after inverting `d` the powers
of `Z` are a basis and the extension is étale.

This is the only place where the untilted algebra is shown to be finite étale. The errors are
bounded by a fixed power of `d`, so no almost mathematics is used.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open Polynomial Ideal
open scoped nonZeroDivisors

section Adic

variable {A : Type*} [CommRing A] {d : A}

private theorem smodEq_iff (k : ℕ) (x y : A) :
    x ≡ y [SMOD (span {d} ^ k • ⊤ : Submodule A A)] ↔ d ^ k ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]

private theorem eq_zero_of_dvd [IsHausdorff (span {d}) A] {x : A} (h : ∀ k : ℕ, d ^ k ∣ x) :
    x = 0 :=
  IsHausdorff.haus (I := span {d}) ‹_› x fun k => (smodEq_iff k x 0).mpr (by rw [sub_zero]; exact h k)

private theorem exists_limit [IsPrecomplete (span {d}) A] (f : ℕ → A)
    (h : ∀ k, d ^ k ∣ f (k + 1) - f k) : ∃ L, ∀ k, d ^ k ∣ L - f k := by
  have hf : ∀ {m n : ℕ}, m ≤ n → d ^ m ∣ f n - f m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ n hmn ih =>
      rw [← sub_add_sub_cancel]
      exact dvd_add ((pow_dvd_pow d hmn).trans (h n)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := span {d}) ‹_› (f := f)
    fun {m n} hmn => (smodEq_iff m _ _).mpr ((dvd_sub_comm).mp (hf hmn))
  exact ⟨L, fun k => dvd_sub_comm.mp ((smodEq_iff k _ _).mp (hL k))⟩

end Adic

section Combination

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

/-- The combination of the first `n` powers of `Z` with given coefficients. -/
@[expose] def combination (Z : B) (m : Fin n → A) : B := ∑ i, algebraMap A B (m i) * Z ^ (i : ℕ)

theorem combination_add (Z : B) (m m' : Fin n → A) :
    combination Z (m + m') = combination Z m + combination Z m' := by
  simp only [combination, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem combination_smul (Z : B) (a : A) (m : Fin n → A) :
    combination Z (a • m) = algebraMap A B a * combination Z m := by
  simp only [combination, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

theorem combination_zero (Z : B) : combination Z (0 : Fin n → A) = 0 := by
  simp only [combination, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

private theorem combination_dvd (Z : B) {a : A} {m m' : Fin n → A} (h : ∀ i, a ∣ m i - m' i) :
    algebraMap A B a ∣ combination Z m - combination Z m' := by
  rw [combination, combination, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← sub_mul, ← map_sub]
  exact (_root_.map_dvd _ (h i)).mul_right _

variable {d c : A} {Z : B}

/-- Successive approximation: if the powers of `Z` span `c B` modulo `d c B`, they span it. -/
theorem exists_combination [IsPrecomplete (span {d}) A]
    [IsHausdorff (span {algebraMap A B d}) B]
    (h : ∀ b : B, ∃ (m : Fin n → A) (b' : B), algebraMap A B c * b =
      combination Z m + algebraMap A B d * (algebraMap A B c * b')) (b : B) :
    ∃ m : Fin n → A, algebraMap A B c * b = combination Z m := by
  choose μ β hβ using h
  let r (k : ℕ) : B := β^[k] b
  let M (k : ℕ) : Fin n → A := ∑ j ∈ Finset.range k, d ^ j • μ (r j)
  have hM (k : ℕ) : algebraMap A B c * b =
      combination Z (M k) + algebraMap A B d ^ k * (algebraMap A B c * r k) := by
    induction k with
    | zero => simp only [M, Finset.sum_range_zero, combination_zero, pow_zero, one_mul, zero_add,
        r, Function.iterate_zero, id_eq]
    | succ k ih =>
      have hr : r (k + 1) = β (r k) := Function.iterate_succ_apply' β k b
      rw [show M (k + 1) = M k + d ^ k • μ (r k) from Finset.sum_range_succ _ _, combination_add,
        combination_smul, hr, ih, hβ (r k), map_pow]
      ring
  have hlim (i : Fin n) : ∃ L, ∀ k, d ^ k ∣ L - M k i := by
    refine exists_limit (fun k => M k i) fun k => ?_
    have : M (k + 1) i - M k i = d ^ k * μ (r k) i := by
      rw [show M (k + 1) = M k + d ^ k • μ (r k) from Finset.sum_range_succ _ _, Pi.add_apply,
        add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
    exact ⟨_, this⟩
  choose L hL using hlim
  refine ⟨L, sub_eq_zero.mp (eq_zero_of_dvd (d := algebraMap A B d) fun k => ?_)⟩
  have h1 := combination_dvd Z (fun i => hL i k)
  rw [map_pow] at h1
  rw [hM k, add_sub_right_comm]
  exact dvd_add (dvd_sub_comm.mp h1) (dvd_mul_right _ _)

/-- Independence modulo `d` with denominators bounded by `c` gives independence. -/
theorem combination_eq_zero [IsHausdorff (span {d}) A] (hd : algebraMap A B d ∈ B⁰)
    (h : ∀ m : Fin n → A, algebraMap A B (c * d) ∣ combination Z m → ∀ i, d ∣ m i)
    {m : Fin n → A} (hm : combination Z m = 0) : m = 0 := by
  have key (k : ℕ) : ∀ m : Fin n → A, combination Z m = 0 → ∀ i, d ^ k ∣ m i := by
    induction k with
    | zero => exact fun _ _ _ => by rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      intro m hm i
      choose m' hm' using h m (by rw [hm]; exact dvd_zero _)
      have e : m = d • m' := funext hm'
      rw [e, combination_smul] at hm
      have := ih m' ((mem_nonZeroDivisors_iff_left.mp hd) _ hm) i
      rw [hm' i, pow_succ']
      exact mul_dvd_mul_left d this
  exact funext fun i => eq_zero_of_dvd (d := d) fun k => key k m hm i

end Combination

section Generic

variable {A B S T : Type*} [CommRing A] [CommRing B] [CommRing S] [CommRing T] [Algebra A B]
  [Algebra A S] [Algebra B T] [Algebra S T] [Algebra A T] [IsScalarTower A B T]
  [IsScalarTower A S T] {d : A} {Z : B} {n : ℕ}

/-- After inverting `d` the powers of `Z` become a basis. -/
theorem exists_basis_away [IsLocalization.Away d S] [IsLocalization.Away (algebraMap A B d) T]
    (hd : algebraMap A B d ∈ B⁰) (N : ℕ)
    (hs : ∀ b : B, ∃ m : Fin n → A, algebraMap A B (d ^ N) * b = combination Z m)
    (hi : ∀ m : Fin n → A, combination Z m = 0 → m = 0) :
    ∃ e : Module.Basis (Fin n) S T, ∀ i, e i = algebraMap B T Z ^ (i : ℕ) := by
  have hinj : Function.Injective (algebraMap B T) :=
    IsLocalization.injective (M := Submonoid.powers (algebraMap A B d)) T
      (Submonoid.powers_le.mpr hd)
  have hunit : IsUnit (algebraMap A S d) := IsLocalization.Away.algebraMap_isUnit d
  have hdT : algebraMap S T (algebraMap A S d) = algebraMap B T (algebraMap A B d) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hcomb (m : Fin n → A) : ∑ i, algebraMap A S (m i) • algebraMap B T Z ^ (i : ℕ) =
      algebraMap B T (combination Z m) := by
    rw [combination, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hli : LinearIndependent S fun i : Fin n => algebraMap B T Z ^ (i : ℕ) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exist_integer_multiples_of_finite
      (Submonoid.powers d) g
    choose m hm using hk
    have h0 : combination Z m = 0 := by
      apply hinj
      rw [← hcomb, map_zero]
      simp only [hm, Algebra.smul_def]
      simp only [map_mul, mul_assoc, ← Finset.mul_sum, ← Algebra.smul_def (g _), hg, mul_zero]
    intro i
    have h1 := hm i
    rw [hi m h0, Pi.zero_apply, map_zero] at h1
    have h2 : algebraMap A S d ^ k * g i = 0 := by
      rw [← map_pow, ← Algebra.smul_def]
      exact h1.symm
    exact ((hunit.pow k).mul_right_eq_zero).mp h2
  have hsp : ⊤ ≤ Submodule.span S (Set.range fun i : Fin n => algebraMap B T Z ^ (i : ℕ)) := by
    intro t _
    obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (algebraMap A B d) t
    obtain ⟨m, hm⟩ := hs b
    have hmem : algebraMap A S d ^ (N + k) • t ∈
        Submodule.span S (Set.range fun i : Fin n => algebraMap B T Z ^ (i : ℕ)) := by
      have e : algebraMap A S d ^ (N + k) • t =
          ∑ i, algebraMap A S (m i) • algebraMap B T Z ^ (i : ℕ) := by
        rw [hcomb, ← hm, map_mul, ← hb, Algebra.smul_def, map_pow, hdT, map_pow, map_pow]
        ring
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact (Submodule.smul_mem_iff_of_isUnit _ (hunit.pow _)).mp hmem
  exact ⟨.mk hli hsp, fun i => Module.Basis.mk_apply ..⟩

/-- An algebra with a power basis whose generator is a simple root of a monic polynomial of the
right degree is étale. -/
theorem etale_of_basis [Nontrivial S] {z : T} (e : Module.Basis (Fin n) S T)
    (he : ∀ i, e i = z ^ (i : ℕ)) (P : S[X]) (hP : P.Monic) (hdeg : P.natDegree = n)
    (hz : aeval z P = 0) (hu : IsUnit (aeval z (derivative P))) : Algebra.Etale S T := by
  let φ : AdjoinRoot P →ₐ[S] T := AdjoinRoot.liftAlgHom P (Algebra.ofId S T) z hz
  have hφ (q : S[X]) : φ (AdjoinRoot.mk P q) = aeval z q := AdjoinRoot.liftAlgHom_mk ..
  let e' : Module.Basis (Fin n) S (AdjoinRoot P) := (AdjoinRoot.powerBasis' hP).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim hP).trans hdeg))
  have hφe : φ.toLinearMap = (e'.equiv e (Equiv.refl _)).toLinearMap := by
    refine e'.ext fun i => ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply, he,
      Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
      AlgHom.toLinearMap_apply, map_pow]
    congr 1
    exact AdjoinRoot.liftAlgHom_root ..
  have hbij : Function.Bijective φ := by
    have h := (e'.equiv e (Equiv.refl _)).bijective
    have h' : (φ : AdjoinRoot P → T) = e'.equiv e (Equiv.refl _) :=
      funext fun x => LinearMap.congr_fun hφe x
    rwa [h']
  let E : AdjoinRoot P ≃ₐ[S] T := .ofBijective φ hbij
  have hsep : P.Separable := by
    refine separable_iff_isUnit_mk_derivative.mpr ?_
    rw [← hφ] at hu
    exact (isUnit_map_iff E _).mp hu
  have := hP.etale_adjoinRoot_iff.mpr hsep
  exact Algebra.Etale.of_equiv E

/-- Paper: Sch1 Theorem 9.3. An approximate solution of the scaled Artin–Schreier equation
`Z ^ p - d ^ (p - 1) Z = β`, with powers spanning up to `d ^ p`, generates a finite étale algebra
after inverting `d`. -/
theorem exists_basis_etale {p : ℕ} [hp : Fact p.Prime] [Nontrivial S]
    [IsLocalization.Away d S] [IsLocalization.Away (algebraMap A B d) T]
    [IsAdicComplete (span {d}) A] [IsAdicComplete (span {algebraMap A B d}) B]
    (hd : algebraMap A B d ∈ B⁰) (hdp : d ^ p ∣ (p : A))
    (hs : ∀ b : B, ∃ (m : Fin p → A) (b' : B), algebraMap A B (d ^ p) * b =
      combination Z m + algebraMap A B d * (algebraMap A B (d ^ p) * b'))
    (hi : ∀ m : Fin p → A, algebraMap A B (d ^ p * d) ∣ combination Z m → ∀ i, d ∣ m i)
    (β : A) (hZ : algebraMap A B (d ^ p * d ^ p) ∣
      Z ^ p - algebraMap A B (d ^ (p - 1)) * Z - algebraMap A B β) :
    (∃ e : Module.Basis (Fin p) S T, ∀ i, e i = algebraMap B T Z ^ (i : ℕ)) ∧
      Algebra.Etale S T := by
  have hs' := exists_combination hs
  obtain ⟨e, he⟩ := exists_basis_away (S := S) (T := T) hd p hs'
    fun m hm => combination_eq_zero hd hi hm
  refine ⟨⟨e, he⟩, ?_⟩
  obtain ⟨w, hw⟩ := hZ
  obtain ⟨m, hm⟩ := hs' w
  obtain ⟨v, hv⟩ := hdp
  let Q : A[X] := ∑ i : Fin p, C (m i) * X ^ (i : ℕ)
  let R : A[X] := C (d ^ (p - 1)) * X + C β + C (d ^ p) * Q
  let P : A[X] := X ^ p - R
  have hQd : Q.degree < p := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr
      fun i _ => (degree_C_mul_X_pow_le _ _).trans_lt ?_)
    exact Nat.cast_lt.mpr i.isLt
  have hRd : R.degree < p := by
    refine (degree_add_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · exact (degree_C_mul_X_le _).trans_lt (by exact_mod_cast hp.out.one_lt)
    · exact degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
    · exact (degree_mul_le _ _).trans_lt (by
        refine (add_le_add_left degree_C_le _).trans_lt ?_
        rwa [zero_add])
  have hQZ : aeval Z Q = combination Z m := by
    simp only [Q, map_sum, map_mul, aeval_C, map_pow, aeval_X, combination]
  have hPZ : aeval Z P = 0 := by
    simp only [P, R, map_sub, map_add, map_mul, aeval_C, aeval_X, hQZ, ← hm, aeval_X_pow]
    rw [map_mul] at hw
    linear_combination hw
  let P' := P.map (algebraMap A S)
  have hmonic : P'.Monic := (monic_X_pow_sub hRd).map _
  have hdeg : P'.natDegree = p := by
    have h1 : P'.degree = p := by
      rw [show P' = X ^ p - R.map (algebraMap A S) from
        (Polynomial.map_sub _).trans (by rw [Polynomial.map_pow, map_X]),
        degree_sub_eq_left_of_degree_lt, degree_X_pow]
      rw [degree_X_pow]
      exact degree_map_le.trans_lt hRd
    exact natDegree_eq_of_degree_eq_some h1
  have hae (F : A[X]) : aeval (algebraMap B T Z) (F.map (algebraMap A S)) =
      algebraMap B T (aeval Z F) := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply]
  refine etale_of_basis e he P' hmonic hdeg (by rw [hae, hPZ, map_zero]) ?_
  rw [derivative_map, hae]
  let u : B := algebraMap A B v * Z ^ (p - 1) - aeval Z (derivative Q)
  have hdP : derivative P =
      C (p : A) * X ^ (p - 1) - (C (d ^ (p - 1)) + C (d ^ p) * derivative Q) := by
    change derivative (X ^ p - (C (d ^ (p - 1)) * X + C β + C (d ^ p) * Q)) = _
    rw [derivative_sub, derivative_add, derivative_add, derivative_X_pow, derivative_C_mul,
      derivative_C_mul, derivative_X, derivative_C, add_zero, mul_one]
  have hder : aeval Z (derivative P) =
      -(algebraMap A B d ^ (p - 1) * (algebraMap A B d * (-u) + 1)) := by
    have h1 : algebraMap A B d ^ p = algebraMap A B d ^ (p - 1) * algebraMap A B d := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [hdP, map_sub, map_add, map_mul, map_mul, aeval_X_pow, aeval_C, aeval_C, aeval_C, hv,
      map_mul, map_pow, map_pow, h1]
    ring
  rw [hder, map_neg, map_mul, map_pow]
  refine (((IsLocalization.Away.algebraMap_isUnit (algebraMap A B d)).pow _).mul
    (IsUnit.map _ ?_)).neg
  exact Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson (span {algebraMap A B d})
    (mem_span_singleton_self _)) (-u)

end Generic

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
