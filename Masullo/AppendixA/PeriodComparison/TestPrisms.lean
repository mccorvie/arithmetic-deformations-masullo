module

public import Masullo.AppendixA.PeriodComparison.GraphComparison
public import TauCeti.RingTheory.Prismatic.Prism
public import TauCeti.RingTheory.Prismatic.Orientation
import Masullo.AppendixA.PeriodComparison.TestPrisms_Imports

/-! Complete, Appendix A.

ADI v1, §7.6.2 "The geometric base change in this case" (first part), pp. 101–102 (TeX lines
7621–7665): the base prisms `(D_p, (d))`, `(A, (ξ))`, `(A, (ξ̃))`, Definition 7.6.4
(`def:i7-prism-chart`, displays (7.6.8)–(7.6.9)), the identification of `R(A/ξ)` and `R(A/ξ̃)` with
`periodFormalRing`, and Lemma 7.6.5 (`lem:i7-bounded-prism`, display (7.6.10)) separated into an
arbitrary-oriented-prism helper and its two Definition 7.6.4 specializations. Lemma 7.6.6 is in
`Sec7h2b`; Lemma 7.6.7 and the Part 1 witness are in `Sec7h3`; the capstone is in `Sec7`.

Displays: (7.6.8) `eq:i7-prism-chart`, (7.6.9) `eq:i7-prism-nerve`, (7.6.10)
`eq:i7-test-prism-limit`.

Conventions (whole file).
* Objects of the relative prismatic site `(R(B/t) / (B, (t)))_Δ` are represented by
  `Masullo.ADIV.PrimeComparison.RelativeMark` (already used in `DeltaSite` of `Sec6b`).
* The rings `E_B^n` of (7.6.8)–(7.6.9) are unified by the index type
  `PrismNerveVar r n = (Fin r × ℕ+) ⊕ (Fin r × Fin n × ℕ)` (for `n = 0`, `Fin 0` is empty so
  `E_B^0` has only the variables `x_{i,k}`, `k ≥ 1`). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise Masullo.ADI.Globalization
  Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame valuationRing IsRootSystem mu xi)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "φinf(" p "," C ")" => WittVector.frobeniusEquiv p (PreTilt (valuationRing C) p)

/-! ### The base prisms `(D_p, (d_p))`, `(A, (ξ))` and `(A, (ξ̃))` -/

section BasePrisms

/-- Paper: Complete Definition A.7.6.1 and Definition A.7.6.5, pp. 591, 592. The prism generator
`d = [p]_q = (qᵖ − 1)/(q − 1)` in `D_p = ℤ_p⟦h⟧`. -/
@[expose] def qDeRhamGen (p : Nat.Primes) : Dp[p] :=
  algebraMap S Dp[p] (qInt p.val)

section Sec7h2BasePrismHelpers

private theorem sec7h2_isRegular_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (h : IsRegular (e a)) : IsRegular a := by
  refine ⟨fun x y hxy ↦ e.injective (h.left ?_), fun x y hxy ↦ e.injective (h.right ?_)⟩
  · dsimp only at hxy ⊢
    rw [← map_mul, ← map_mul, hxy]
  · dsimp only at hxy ⊢
    rw [← map_mul, ← map_mul, hxy]

private theorem sec7h2_isDerivedComplete_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {I : Ideal A}
    (hB : TauCeti.IsDerivedComplete (I.map e.toRingHom) B) :
    TauCeti.IsDerivedComplete I A := by
  rw [TauCeti.isDerivedComplete_iff]
  intro f hf
  have hBf : Function.Bijective (TauCeti.telescope B (e f)) :=
    hB.bijective (Ideal.mem_map_of_mem e.toRingHom hf)
  let eqPi : (ℕ → A) ≃ (ℕ → B) := Equiv.piCongrRight fun _ ↦ e.toEquiv
  have hcomm : TauCeti.telescope B (e f) ∘ eqPi = eqPi ∘ TauCeti.telescope A f := by
    funext u n
    simp only [Function.comp_apply, TauCeti.telescope_apply, eqPi, Equiv.piCongrRight_apply,
      Pi.map_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, smul_eq_mul,
      map_sub, map_mul]
  have hcomp : Function.Bijective (eqPi ∘ TauCeti.telescope A f) := by
    rw [← hcomm]
    exact hBf.comp eqPi.bijective
  exact (Function.Bijective.of_comp_iff' eqPi.bijective _).mp hcomp

private theorem sec7h2_isLeftRegular_quotient_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (n : ℕ) {a : A}
    (h : IsLeftRegular ((n : ℕ) : B ⧸ Ideal.span {e a})) :
    IsLeftRegular ((n : ℕ) : A ⧸ Ideal.span {a}) := by
  have hmap : (Ideal.span {a}).map e.toRingHom = Ideal.span {e a} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let eQ : A ⧸ Ideal.span {a} ≃+* B ⧸ Ideal.span {e a} :=
    Ideal.quotientEquiv (Ideal.span {a}) (Ideal.span {e a}) e hmap.symm
  intro x y hxy
  apply eQ.injective
  apply h
  dsimp only at hxy ⊢
  have := congrArg eQ hxy
  simpa only [map_mul, map_natCast] using this

end Sec7h2BasePrismHelpers

/-- Paper: Complete Definition A.7.6.5, p. 592. The element `d = [p]_q` of `D_p` is a distinguished
nonzerodivisor, `D_p` is derived `(p, d)`-complete, and `D_p/(d)` is `p`-torsion-free. -/
theorem qDeRhamPrism_spec (p : Nat.Primes) [Fact p.val.Prime] :
    letI := deltaRingDp p
    IsRegular (qDeRhamGen p) ∧
    TauCeti.DeltaRing.IsDistinguished p.val (qDeRhamGen p) ∧
    TauCeti.IsDerivedComplete
      (Ideal.span {((p.val : ℕ) : Dp[p])} ⊔ Ideal.span {qDeRhamGen p}) Dp[p] ∧
    IsLeftRegular ((p.val : ℕ) : Dp[p] ⧸ Ideal.span {qDeRhamGen p}) := by
  let _ : TauCeti.DeltaRing p.val Dp[p] := deltaRingDp p
  let _ : TauCeti.DeltaRing p.val (PowerSeries (PadicInt p.val)) :=
    TauCeti.DeltaRing.qDeRham p.val
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  have he_qInt : e (qDeRhamGen p) =
      TauCeti.QCrys.qInteger (1 + PowerSeries.X : PowerSeries (PadicInt p.val)) p.val := by
    rw [qDeRhamGen, he (qInt p.val), Masullo.ADII.qInt_eq_sum, TauCeti.QCrys.qInteger_eq_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, toAp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hfrob_dp : TauCeti.DeltaRing.frobenius p.val Dp[p] = frobDp p := by
    apply RingHom.ext
    intro x
    rw [TauCeti.DeltaRing.frobenius_apply, ← deltaRingDp_spec p x]
  have hfrob_comm : e.toRingHom.comp (frobDp p) =
      (TauCeti.DeltaRing.frobenius p.val (PowerSeries (PadicInt p.val))).comp e.toRingHom := by
    let ψ : Dp[p] →+* Dp[p] :=
      e.symm.toRingHom.comp
        ((TauCeti.DeltaRing.frobenius p.val (PowerSeries (PadicInt p.val))).comp e.toRingHom)
    have hψ : ∀ s : S, ψ (algebraMap S Dp[p] s) =
        algebraMap S Dp[p] (Polynomial.expand ℤ p.val s) := by
      intro s
      apply e.injective
      simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]
      rw [he s, he (Polynomial.expand ℤ p.val s)]
      have hpoly :
          (TauCeti.DeltaRing.frobenius p.val (PowerSeries (PadicInt p.val))).comp (toAp p) =
          (toAp p).comp (Polynomial.expand ℤ p.val).toRingHom := by
        apply Polynomial.ringHom_ext'
        · exact RingHom.ext_int _ _
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.expand_X, map_pow]
          have hX : toAp p Polynomial.X = (1 + PowerSeries.X : PowerSeries (PadicInt p.val)) := by
            simp only [toAp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          rw [hX]
          exact TauCeti.DeltaRing.frobenius_one_add_X_qDeRham
      exact RingHom.congr_fun hpoly s
    have hψ_eq : ψ = frobDp p := (exists_frobDp p).unique hψ (frobDp_algebraMap p)
    apply RingHom.ext
    intro x
    have hx := RingHom.congr_fun hψ_eq x
    simpa only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply] using (congrArg e hx).symm
  have hreg_p : IsRegular ((p.val : ℕ) : PowerSeries (PadicInt p.val)) := by
    have hp0 : ((p.val : ℕ) : PowerSeries (PadicInt p.val)) ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.constantCoeff (R := PadicInt p.val)) h0
      simp only [map_natCast, map_zero] at hc
      exact (Nat.cast_ne_zero.mpr (Fact.out : p.val.Prime).ne_zero) hc
    exact ⟨mul_right_injective₀ hp0, mul_left_injective₀ hp0⟩
  have he_delta : TauCeti.DeltaRing.IsDeltaMap p.val e.toRingHom :=
    (TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius hreg_p e.toRingHom).mpr
      (by rw [hfrob_dp]; exact hfrob_comm)
  have hreg : IsRegular (qDeRhamGen p) :=
    sec7h2_isRegular_of_ringEquiv e (by
      rw [he_qInt]
      exact TauCeti.isRegular_qInteger_one_add_X
        (Nat.cast_ne_zero.mpr (Fact.out : p.val.Prime).ne_zero))
  have hdist : TauCeti.DeltaRing.IsDistinguished p.val (qDeRhamGen p) := by
    rw [TauCeti.DeltaRing.isDistinguished_iff]
    have hunit : IsUnit (e (TauCeti.DeltaRing.delta p.val (qDeRhamGen p))) := by
      have hde := he_delta.map_delta (qDeRhamGen p)
      change e (TauCeti.DeltaRing.delta p.val (qDeRhamGen p)) =
        TauCeti.DeltaRing.delta p.val (e (qDeRhamGen p)) at hde
      rw [hde, he_qInt]
      exact TauCeti.DeltaRing.isDistinguished_iff.mp
        TauCeti.DeltaRing.isDistinguished_qInteger_qDeRham
    exact (MulEquiv.isUnit_map e.toMulEquiv).mp hunit
  have hdc : TauCeti.IsDerivedComplete
      (Ideal.span {((p.val : ℕ) : Dp[p])} ⊔ Ideal.span {qDeRhamGen p}) Dp[p] := by
    apply sec7h2_isDerivedComplete_of_ringEquiv e
    have hmap :
        (Ideal.span {((p.val : ℕ) : Dp[p])} ⊔ Ideal.span {qDeRhamGen p}).map e.toRingHom =
          Ideal.span {((p.val : ℕ) : PowerSeries (PadicInt p.val))} ⊔
            (TauCeti.Prism.qDeRham p.val).ideal := by
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
        Set.image_singleton, map_natCast, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        he_qInt, TauCeti.Prism.qDeRham_ideal]
    rw [hmap]
    exact (TauCeti.Prism.qDeRham p.val).isDerivedComplete
  have htrans : IsLeftRegular ((p.val : ℕ) : Dp[p] ⧸ Ideal.span {qDeRhamGen p}) := by
    apply sec7h2_isLeftRegular_quotient_of_ringEquiv e p.val
    rw [he_qInt, ← TauCeti.Prism.qDeRham_ideal]
    exact (TauCeti.Prism.isTransversal_iff _).mp TauCeti.Prism.isTransversal_qDeRham
  exact ⟨hreg, hdist, hdc, htrans⟩

/-- Paper: Complete Definition A.7.6.5, p. 592. The base `q`-de Rham prism `(D_p, (d))`. -/
@[expose] def qDeRhamPrism (p : Nat.Primes) [Fact p.val.Prime] :
    @TauCeti.Prism p.val _ Dp[p] _ (deltaRingDp p) :=
  letI := deltaRingDp p
  TauCeti.Prism.ofIsDistinguished
    (qDeRhamPrism_spec p).1 (qDeRhamPrism_spec p).2.1 (qDeRhamPrism_spec p).2.2.1

section Sec7h2PeriodPrismHelpers

private theorem sec7h2_isRegular_natCast_wittVector (p : ℕ) [Fact p.Prime] (k : Type*)
    [CommRing k] [CharP k p] [PerfectRing k p] :
    IsRegular ((p : ℕ) : WittVector p k) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · dsimp only at hxy
    have hsub : (x - y) * (p : WittVector p k) = 0 := by
      rw [sub_mul, mul_comm x, mul_comm y, hxy, sub_self]
    exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero (x - y) hsub)
  · dsimp only at hxy
    have hsub : (x - y) * (p : WittVector p k) = 0 := by
      rw [sub_mul, hxy, sub_self]
    exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero (x - y) hsub)

private theorem sec7h2_frobenius_deltaRingAinf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    let _ := deltaRingAinf p C
    TauCeti.DeltaRing.frobenius p.val (Ainf(p.val, C)) = (φinf(p.val, C)).toRingHom := by
  let _ := deltaRingAinf p C
  apply RingHom.ext
  intro x
  rw [TauCeti.DeltaRing.frobenius_apply, ← deltaRingAinf_spec p C x]
  rfl

private theorem sec7h2_isDeltaMap_frobeniusEquiv_ainf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    let _ := deltaRingAinf p C
    TauCeti.DeltaRing.IsDeltaMap p.val (φinf(p.val, C)).toRingHom := by
  let _ := deltaRingAinf p C
  rw [TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius
    (sec7h2_isRegular_natCast_wittVector p.val (tilt(p.val, C)))]
  rw [sec7h2_frobenius_deltaRingAinf p C]

private theorem sec7h2_isDeltaMap_frobeniusEquiv_symm_ainf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    let _ := deltaRingAinf p C
    TauCeti.DeltaRing.IsDeltaMap p.val (φinf(p.val, C)).symm.toRingHom := by
  let _ := deltaRingAinf p C
  rw [TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius
    (sec7h2_isRegular_natCast_wittVector p.val (tilt(p.val, C)))]
  rw [sec7h2_frobenius_deltaRingAinf p C]
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]

private theorem sec7h2_perfection_coeff_pow_prime_pow {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] [CharP A p] :
    ∀ (k : ℕ) (z : Perfection A p),
      Perfection.coeff A p k (z ^ (p ^ k)) = Perfection.coeff A p 0 z := by
  intro k
  induction k with
  | zero =>
    intro z
    simp only [pow_zero, pow_one]
  | succ k ih =>
    intro z
    rw [pow_succ, pow_mul, map_pow, Perfection.coeff_pow_p', ih z]

private theorem sec7h2_bijective_telescope_perfection {p : ℕ} [hp : Fact p.Prime] {A : Type*}
    [CommRing A] [CharP A p] {y : Perfection A p}
    (hy0 : Perfection.coeff A p 0 (y ^ p) = 0) :
    Function.Bijective (TauCeti.telescope (Perfection A p) y) := by
  have hy_pow : ∀ k m : ℕ, p ^ (k + 1) ≤ m → Perfection.coeff A p k (y ^ m) = 0 := by
    intro k m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_succ', pow_mul, map_mul, sec7h2_perfection_coeff_pow_prime_pow k (y ^ p),
      hy0, zero_mul]
  refine ⟨?_, ?_⟩
  · intro u v huv
    let w : ℕ → Perfection A p := fun n ↦ u n - v n
    have hw : ∀ n, w n = y * w (n + 1) := by
      intro n
      have h1 := congrFun huv n
      simp only [TauCeti.telescope_apply, smul_eq_mul] at h1
      have h2 : (u n - v n) - y * (u (n + 1) - v (n + 1)) = 0 := by
        calc
          (u n - v n) - y * (u (n + 1) - v (n + 1)) =
              (u n - y * u (n + 1)) - (v n - y * v (n + 1)) := by ring
          _ = 0 := by rw [h1, sub_self]
      exact sub_eq_zero.mp h2
    have hpow : ∀ m n, w n = y ^ m * w (n + m) := by
      intro m
      induction m with
      | zero => intro n; simp only [pow_zero, one_mul, add_zero]
      | succ m ih =>
        intro n
        rw [ih n, hw (n + m), ← mul_assoc, ← pow_succ, add_assoc]
    funext n
    have hw0 : w n = 0 := by
      apply Perfection.ext
      intro k
      rw [hpow (p ^ (k + 1)) n, map_mul, hy_pow k (p ^ (k + 1)) le_rfl, zero_mul, map_zero]
    exact sub_eq_zero.mp hw0
  · intro c
    let u : ℕ → Perfection A p := fun n ↦
      ⟨fun k ↦ ∑ m ∈ Finset.range (p ^ (k + 1)), Perfection.coeff A p k (y ^ m * c (n + m)), by
        intro k
        have hsum_pow :
            (∑ m ∈ Finset.range (p ^ (k + 2)),
              Perfection.coeff A p (k + 1) (y ^ m * c (n + m))) ^ p =
            ∑ m ∈ Finset.range (p ^ (k + 2)),
              (Perfection.coeff A p (k + 1) (y ^ m * c (n + m))) ^ p := by
          rw [← frobenius_def, map_sum]
          rfl
        rw [hsum_pow]
        have hstep :
            ∑ m ∈ Finset.range (p ^ (k + 2)),
              (Perfection.coeff A p (k + 1) (y ^ m * c (n + m))) ^ p =
            ∑ m ∈ Finset.range (p ^ (k + 2)),
              Perfection.coeff A p k (y ^ m * c (n + m)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          exact Perfection.coeff_pow_p' _ k
        rw [hstep]
        symm
        refine Finset.sum_subset
          (Finset.range_mono (Nat.pow_le_pow_right hp.out.pos (by omega))) ?_
        intro m _ hm
        rw [Finset.mem_range, not_lt] at hm
        rw [map_mul, hy_pow k m hm, zero_mul]⟩
    refine ⟨u, ?_⟩
    funext n
    simp only [TauCeti.telescope_apply, smul_eq_mul]
    apply Perfection.ext
    intro k
    rw [map_sub, map_mul]
    change (∑ m ∈ Finset.range (p ^ (k + 1)), Perfection.coeff A p k (y ^ m * c (n + m))) -
        Perfection.coeff A p k y *
          (∑ m ∈ Finset.range (p ^ (k + 1)), Perfection.coeff A p k (y ^ m * c (n + 1 + m))) =
      Perfection.coeff A p k (c n)
    have hmul_sum :
        Perfection.coeff A p k y *
          (∑ m ∈ Finset.range (p ^ (k + 1)), Perfection.coeff A p k (y ^ m * c (n + 1 + m))) =
        ∑ m ∈ Finset.range (p ^ (k + 1)), Perfection.coeff A p k (y ^ (m + 1) * c (n + (m + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← map_mul, ← mul_assoc, ← pow_succ', show n + 1 + m = n + (m + 1) by omega]
    rw [hmul_sum]
    have hpos : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hN, Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, one_mul, add_zero]
    have hlast : Perfection.coeff A p k (y ^ (N + 1) * c (n + (N + 1))) = 0 := by
      rw [show N + 1 = p ^ (k + 1) from hN.symm, map_mul, hy_pow k (p ^ (k + 1)) le_rfl, zero_mul]
    rw [hlast, add_zero]
    ring

private theorem sec7h2_bijective_telescope_wittVector {p : ℕ} [hp : Fact p.Prime] {k : Type*}
    [CommRing k] [CharP k p] [PerfectRing k p] {d : WittVector p k}
    (hd : Function.Bijective (TauCeti.telescope k (d.coeff 0))) :
    Function.Bijective (TauCeti.telescope (WittVector p k) d) := by
  let W := WittVector p k
  have hregP : IsRegular ((p : ℕ) : W) := sec7h2_isRegular_natCast_wittVector p k
  refine ⟨?_, ?_⟩
  · intro u v huv
    let w : ℕ → W := fun n ↦ u n - v n
    have hw : ∀ n, w n - d * w (n + 1) = 0 := by
      intro n
      have h1 := congrFun huv n
      simp only [TauCeti.telescope_apply, smul_eq_mul] at h1
      calc
        w n - d * w (n + 1) = (u n - d * u (n + 1)) - (v n - d * v (n + 1)) := by ring
        _ = 0 := by rw [h1, sub_self]
    have hdiv : ∀ m : ℕ, ∃ z : ℕ → W, ∀ n, w n = ((p : ℕ) : W) ^ m * z n := by
      intro m
      induction m with
      | zero => exact ⟨w, fun n ↦ by simp only [pow_zero, one_mul]⟩
      | succ m ih =>
        obtain ⟨z, hz⟩ := ih
        have htel : ∀ n, z n - d * z (n + 1) = 0 := by
          intro n
          apply (hregP.pow m).left
          dsimp only
          rw [mul_zero, mul_sub, ← hz n, ← mul_assoc, mul_comm (((p : ℕ) : W) ^ m) d,
            mul_assoc, ← hz (n + 1), hw n]
        have htel0 : TauCeti.telescope k (d.coeff 0) (fun n ↦ (z n).coeff 0) =
            TauCeti.telescope k (d.coeff 0) 0 := by
          funext n
          simp only [TauCeti.telescope_apply, smul_eq_mul, Pi.zero_apply, mul_zero, sub_zero]
          have hc := congrArg (WittVector.constantCoeff (p := p) (R := k)) (htel n)
          simpa only [map_sub, map_mul, map_zero, WittVector.constantCoeff_apply] using hc
        have hz0 : ∀ n, (z n).coeff 0 = 0 := fun n ↦ congrFun (hd.injective htel0) n
        have hmem : ∀ n, ∃ q : W, z n = ((p : ℕ) : W) * q := fun n ↦ by
          have hm : z n ∈ Ideal.span {((p : ℕ) : W)} :=
            (WittVector.mem_span_p_iff_coeff_zero_eq_zero (z n)).mpr (hz0 n)
          exact Ideal.mem_span_singleton.mp hm
        choose q hq using hmem
        refine ⟨q, fun n ↦ ?_⟩
        rw [hz n, hq n, ← mul_assoc, ← pow_succ]
    funext n
    have hw0 : w n = 0 := by
      ext i
      obtain ⟨z, hz⟩ := hdiv (i + 1)
      have hmem : w n ∈ Ideal.span {(((p : ℕ) : W) ^ (i + 1))} :=
        Ideal.mem_span_singleton.mpr ⟨z n, hz n⟩
      rw [(WittVector.mem_span_p_pow_iff_le_coeff_eq_zero (w n) (i + 1)).mp hmem i
        (Nat.lt_succ_self i), WittVector.zero_coeff]
    exact sub_eq_zero.mp hw0
  · intro c
    let e0 : (ℕ → k) ≃ (ℕ → k) := Equiv.ofBijective _ hd
    have hstep : ∀ r : ℕ → W, ∃ xr : (ℕ → W) × (ℕ → W),
        ∀ n, r n - (xr.1 n - d * xr.1 (n + 1)) = ((p : ℕ) : W) * xr.2 n := by
      intro r
      let a : ℕ → k := e0.symm (fun n ↦ (r n).coeff 0)
      let x : ℕ → W := fun n ↦ WittVector.teichmuller p (a n)
      have ha : ∀ n, a n - d.coeff 0 * a (n + 1) = (r n).coeff 0 := fun n ↦ by
        have h1 := congrFun (e0.apply_symm_apply (fun m ↦ (r m).coeff 0)) n
        simpa only [e0, Equiv.ofBijective_apply, TauCeti.telescope_apply, smul_eq_mul] using h1
      have hdiv : ∀ n, ∃ r' : W, r n - (x n - d * x (n + 1)) = ((p : ℕ) : W) * r' := by
        intro n
        have hm : r n - (x n - d * x (n + 1)) ∈ Ideal.span {((p : ℕ) : W)} := by
          rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, ← WittVector.constantCoeff_apply]
          simp only [map_sub, map_mul, WittVector.constantCoeff_apply, x,
            WittVector.teichmuller_coeff_zero, ha n, sub_self]
        exact Ideal.mem_span_singleton.mp hm
      choose r' hr' using hdiv
      exact ⟨(x, r'), hr'⟩
    choose stepFun hstepFun using hstep
    let rem : ℕ → (ℕ → W) := Nat.rec c (fun _ r ↦ (stepFun r).2)
    let term : ℕ → (ℕ → W) := fun m ↦ (stepFun (rem m)).1
    have hrem : ∀ m n, rem m n - (term m n - d * term m (n + 1)) =
        ((p : ℕ) : W) * rem (m + 1) n := fun m n ↦ hstepFun (rem m) n
    let partSum : ℕ → ℕ → W := fun m n ↦ ∑ j ∈ Finset.range m, ((p : ℕ) : W) ^ j * term j n
    have hS_tel : ∀ m n, c n - (partSum m n - d * partSum m (n + 1)) =
        ((p : ℕ) : W) ^ m * rem m n := by
      intro m
      induction m with
      | zero =>
        intro n
        simp only [partSum, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, pow_zero,
          one_mul]
        rfl
      | succ m ih =>
        intro n
        have hSn : partSum (m + 1) n = partSum m n + ((p : ℕ) : W) ^ m * term m n :=
          Finset.sum_range_succ _ m
        have hSn1 : partSum (m + 1) (n + 1) =
            partSum m (n + 1) + ((p : ℕ) : W) ^ m * term m (n + 1) :=
          Finset.sum_range_succ _ m
        rw [hSn, hSn1]
        calc
          c n - (partSum m n + ((p : ℕ) : W) ^ m * term m n -
              d * (partSum m (n + 1) + ((p : ℕ) : W) ^ m * term m (n + 1))) =
              (c n - (partSum m n - d * partSum m (n + 1))) -
                ((p : ℕ) : W) ^ m * (term m n - d * term m (n + 1)) := by ring
          _ = ((p : ℕ) : W) ^ m * (rem m n - (term m n - d * term m (n + 1))) := by
              rw [ih n]; ring
          _ = ((p : ℕ) : W) ^ m * (((p : ℕ) : W) * rem (m + 1) n) := by rw [hrem m n]
          _ = ((p : ℕ) : W) ^ (m + 1) * rem (m + 1) n := by rw [pow_succ, mul_assoc]
    have hS_stable : ∀ {m l : ℕ}, m ≤ l → ∀ n, ∀ i < m,
        (partSum l n).coeff i = (partSum m n).coeff i := by
      intro m l hml n
      rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero,
        ← WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hml
      have hdiff : partSum (m + t) n - partSum m n =
          ∑ j ∈ Finset.range t, ((p : ℕ) : W) ^ (m + j) * term (m + j) n := by
        simp only [partSum, Finset.sum_range_add, add_sub_cancel_left]
      rw [hdiff]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      rw [pow_add, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    let u : ℕ → W := fun n ↦ WittVector.mk p (fun i ↦ (partSum (i + 1) n).coeff i)
    have hu_approx : ∀ m n, u n - partSum m n ∈ Ideal.span {(((p : ℕ) : W) ^ m)} := by
      intro m n
      rw [WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
        ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
      intro i hi
      exact (hS_stable (Nat.succ_le_of_lt hi) n i (Nat.lt_succ_self i)).symm
    refine ⟨u, ?_⟩
    funext n
    simp only [TauCeti.telescope_apply, smul_eq_mul]
    apply sub_eq_zero.mp
    ext i
    have hmem : (u n - d * u (n + 1)) - c n ∈ Ideal.span {(((p : ℕ) : W) ^ (i + 1))} := by
      have h1 : c n - (partSum (i + 1) n - d * partSum (i + 1) (n + 1)) ∈
          Ideal.span {(((p : ℕ) : W) ^ (i + 1))} := by
        rw [hS_tel (i + 1) n]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      have h2 := hu_approx (i + 1) n
      have h3 := Ideal.mul_mem_left _ d (hu_approx (i + 1) (n + 1))
      have heq : (u n - d * u (n + 1)) - c n =
          (u n - partSum (i + 1) n) - d * (u (n + 1) - partSum (i + 1) (n + 1)) -
            (c n - (partSum (i + 1) n - d * partSum (i + 1) (n + 1))) := by ring
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ h2 h3) h1
    rw [(WittVector.mem_span_p_pow_iff_le_coeff_eq_zero _ (i + 1)).mp hmem i (Nat.lt_succ_self i),
      WittVector.zero_coeff]

private theorem sec7h2_xi_eq_sum (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    xi p.val C ε hε =
      ∑ i ∈ Finset.range p.val, ((φinf(p.val, C)).symm (WittVector.teichmuller p.val ε)) ^ i := by
  have hsymm_teich : (φinf(p.val, C)).symm (WittVector.teichmuller p.val ε) =
      WittVector.teichmuller p.val ((frobeniusEquiv tilt(p.val, C) p.val).symm ε) := by
    rw [RingEquiv.symm_apply_eq, WittVector.frobeniusEquiv_apply,
      WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
    simp only [frobenius_apply_frobeniusEquiv_symm]
  have hpow : (φinf(p.val, C)).symm (WittVector.teichmuller p.val ε) ^ p.val =
      WittVector.teichmuller p.val ε := by
    rw [hsymm_teich, ← map_pow, frobeniusEquiv_symm_pow_p]
  have hgeom : (∑ i ∈ Finset.range p.val,
      ((φinf(p.val, C)).symm (WittVector.teichmuller p.val ε)) ^ i) *
      (φinf(p.val, C)).symm (mu p.val C ε) = mu p.val C ε := by
    rw [mu, map_sub, map_one, geom_sum_mul, hpow]
  exact (Masullo.ADII.Scholze.exists_xi p.val C ε hε).unique
    (Masullo.ADII.Scholze.xi_spec p.val C ε hε) hgeom

end Sec7h2PeriodPrismHelpers

/-- Paper: Complete Definition A.7.6.1 and Definition A.7.6.5, pp. 591, 592. Both `ξ` and `ξ̃ = φ(ξ)` are
distinguished nonzerodivisors in `A_inf`, which is derived `(p, ξ)`- and `(p, ξ̃)`-complete with
`p`-torsion-free quotients. -/
theorem periodPrisms_spec (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    letI := deltaRingAinf p C
    (IsRegular (xi p.val C ε hε) ∧
     TauCeti.DeltaRing.IsDistinguished p.val (xi p.val C ε hε) ∧
     TauCeti.IsDerivedComplete
       (Ideal.span {((p.val : ℕ) : Ainf(p.val, C))} ⊔ Ideal.span {xi p.val C ε hε})
       (Ainf(p.val, C)) ∧
     IsLeftRegular ((p.val : ℕ) : Ainf(p.val, C) ⧸ Ideal.span {xi p.val C ε hε})) ∧
    (IsRegular (periodXiTilde p C ε hε) ∧
     TauCeti.DeltaRing.IsDistinguished p.val (periodXiTilde p C ε hε) ∧
     TauCeti.IsDerivedComplete
       (Ideal.span {((p.val : ℕ) : Ainf(p.val, C))} ⊔ Ideal.span {periodXiTilde p C ε hε})
       (Ainf(p.val, C)) ∧
     IsLeftRegular ((p.val : ℕ) : Ainf(p.val, C) ⧸ Ideal.span {periodXiTilde p C ε hε})) := by
  let _ : TauCeti.DeltaRing p.val (Ainf(p.val, C)) := deltaRingAinf p C
  have hdom_tilt : IsDomain (tilt(p.val, C)) := by
    let _ : Algebra (valuationRing C) C :=
      (NormedField.valuation (K := C)).instAlgebraSubtypeMemSubringInteger
    have hv : (NormedField.valuation (K := C)).Integers (valuationRing C) :=
      Valuation.integer.integers (NormedField.valuation (K := C))
    exact PreTilt.isDomain C _ _ hv p.val
  have hxi_ne : xi p.val C ε hε ≠ 0 := by
    intro h0
    have hmu0 : mu p.val C ε = 0 := by
      have hspec := Masullo.ADII.Scholze.xi_spec p.val C ε hε
      rw [h0, zero_mul] at hspec
      exact hspec.symm
    have he1 : ε = 1 := by
      have hc := congrArg (WittVector.constantCoeff (p := p.val) (R := tilt(p.val, C))) hmu0
      simp only [mu, map_sub, map_one, map_zero, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero] at hc
      exact sub_eq_zero.mp hc
    exact hε.2 (by rw [he1, map_one, map_one])
  have hreg_xi : IsRegular (xi p.val C ε hε) :=
    ⟨mul_right_injective₀ hxi_ne, mul_left_injective₀ hxi_ne⟩
  have hdist_xi : TauCeti.DeltaRing.IsDistinguished p.val (xi p.val C ε hε) := by
    let _ : TauCeti.DeltaRing p.val Dp[p] := deltaRingDp p
    have hdp_dist : TauCeti.DeltaRing.IsDistinguished p.val (qDeRhamGen p) :=
      (qDeRhamPrism_spec p).2.1
    have hmap_dp : TauCeti.DeltaRing.IsDeltaMap p.val (periodMapDp p C ε hε) :=
      (period_graphs_eq p C ε hε).1
    have hmap_symm : TauCeti.DeltaRing.IsDeltaMap p.val (φinf(p.val, C)).symm.toRingHom :=
      sec7h2_isDeltaMap_frobeniusEquiv_symm_ainf p C
    have hmap_minus : TauCeti.DeltaRing.IsDeltaMap p.val (periodMapDpMinus p C ε hε) :=
      hmap_symm.comp hmap_dp
    have heq : periodMapDpMinus p C ε hε (qDeRhamGen p) = xi p.val C ε hε :=
      (period_scalars p C ε hε).2.1
    rw [← heq]
    exact hdp_dist.map hmap_minus
  have hdc_xi : TauCeti.IsDerivedComplete
      (Ideal.span {((p.val : ℕ) : Ainf(p.val, C))} ⊔ Ideal.span {xi p.val C ε hε})
      (Ainf(p.val, C)) := by
    rw [← Ideal.span_union, Set.singleton_union, TauCeti.isDerivedComplete_span_iff]
    rintro f (rfl | rfl)
    · exact (TauCeti.IsDerivedComplete.of_isAdicComplete
        (I := Ideal.span {((p.val : ℕ) : Ainf(p.val, C))}) (M := Ainf(p.val, C))).bijective
        (Ideal.mem_span_singleton_self _)
    · apply sec7h2_bijective_telescope_wittVector
      apply sec7h2_bijective_telescope_perfection (A := ModP (valuationRing C) p.val)
      have hcoeff0 : ((xi p.val C ε hε).coeff 0) ^ p.val =
          ∑ i ∈ Finset.range p.val, ε ^ i := by
        have hsum := congrArg (WittVector.constantCoeff (p := p.val) (R := tilt(p.val, C)))
          (sec7h2_xi_eq_sum p C ε hε)
        have h1 : (xi p.val C ε hε).coeff 0 =
            ∑ i ∈ Finset.range p.val,
              ((frobeniusEquiv (tilt(p.val, C)) p.val).symm ε) ^ i := by
          rw [← WittVector.constantCoeff_apply, hsum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_pow, WittVector.constantCoeff_apply]
          have hsymm : (φinf(p.val, C)).symm (WittVector.teichmuller p.val ε) =
              WittVector.teichmuller p.val ((frobeniusEquiv (tilt(p.val, C)) p.val).symm ε) := by
            rw [RingEquiv.symm_apply_eq, WittVector.frobeniusEquiv_apply,
              WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
            simp only [frobenius_apply_frobeniusEquiv_symm]
          rw [hsymm, WittVector.teichmuller_coeff_zero]
        rw [h1, ← frobenius_def, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_pow, frobenius_apply_frobeniusEquiv_symm]
      change PreTilt.coeff 0 (((xi p.val C ε hε).coeff 0) ^ p.val) = 0
      rw [hcoeff0, map_sum]
      have hε0 : PreTilt.coeff 0 ε = 1 := by
        rw [← PreTilt.mk_untilt_eq_coeff_zero ε, hε.1, map_one]
      have hsum1 :
          (∑ i ∈ Finset.range p.val, PreTilt.coeff 0 (ε ^ i)) =
          ((p.val : ℕ) : ModP (valuationRing C) p.val) := by
        simp only [map_pow, hε0, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
      rw [hsum1, CharP.cast_eq_zero]
  have htrans_xi : IsLeftRegular ((p.val : ℕ) : Ainf(p.val, C) ⧸ Ideal.span {xi p.val C ε hε}) := by
    obtain ⟨hsurj, hker⟩ := Masullo.ADII.Scholze.fontaineTheta_ker p.val C ε hε
    let eθ : Ainf(p.val, C) ⧸ Ideal.span {xi p.val C ε hε} ≃+* valuationRing C :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hp0 : ((p.val : ℕ) : valuationRing C) ≠ 0 := by
      intro h0
      have hC : ((p.val : ℕ) : C) = 0 := by
        have := congrArg (valuationRing C).subtype h0
        simpa only [map_natCast, map_zero] using this
      have hQp : ((p.val : ℕ) : ℚ_[p.val]) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fact.out : p.val.Prime).ne_zero
      have hC' : algebraMap ℚ_[p.val] C ((p.val : ℕ) : ℚ_[p.val]) = 0 := by
        simpa only [map_natCast] using hC
      exact hQp ((algebraMap ℚ_[p.val] C).injective (hC'.trans (map_zero _).symm))
    intro x y hxy
    apply eθ.injective
    apply mul_right_injective₀ hp0
    dsimp only at hxy ⊢
    have := congrArg eθ hxy
    simpa only [map_mul, map_natCast] using this
  have hsymm_xiTilde : (φinf(p.val, C)).symm (periodXiTilde p C ε hε) = xi p.val C ε hε :=
    (φinf(p.val, C)).symm_apply_apply (xi p.val C ε hε)
  have hreg_xt : IsRegular (periodXiTilde p C ε hε) :=
    sec7h2_isRegular_of_ringEquiv (φinf(p.val, C)).symm (by rw [hsymm_xiTilde]; exact hreg_xi)
  have hdist_xt : TauCeti.DeltaRing.IsDistinguished p.val (periodXiTilde p C ε hε) :=
    hdist_xi.map (sec7h2_isDeltaMap_frobeniusEquiv_ainf p C)
  have hdc_xt : TauCeti.IsDerivedComplete
      (Ideal.span {((p.val : ℕ) : Ainf(p.val, C))} ⊔ Ideal.span {periodXiTilde p C ε hε})
      (Ainf(p.val, C)) := by
    apply sec7h2_isDerivedComplete_of_ringEquiv (φinf(p.val, C)).symm
    have hmap :
        (Ideal.span {((p.val : ℕ) : Ainf(p.val, C))} ⊔ Ideal.span {periodXiTilde p C ε hε}).map
          (φinf(p.val, C)).symm.toRingHom =
        Ideal.span {((p.val : ℕ) : Ainf(p.val, C))} ⊔ Ideal.span {xi p.val C ε hε} := by
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        map_natCast, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hsymm_xiTilde]
    rw [hmap]
    exact hdc_xi
  have htrans_xt :
      IsLeftRegular ((p.val : ℕ) : Ainf(p.val, C) ⧸ Ideal.span {periodXiTilde p C ε hε}) := by
    apply sec7h2_isLeftRegular_quotient_of_ringEquiv (φinf(p.val, C)).symm p.val
    rw [hsymm_xiTilde]
    exact htrans_xi
  exact ⟨⟨hreg_xi, hdist_xi, hdc_xi, htrans_xi⟩, ⟨hreg_xt, hdist_xt, hdc_xt, htrans_xt⟩⟩

/-- Paper: Complete Definition A.7.6.1, p. 591, display (ADI 7.6.3). The Fontaine period prism `(A_inf, (ξ))`. -/
@[expose] def periodPrismXi (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    @TauCeti.Prism p.val _ (Ainf(p.val, C)) _ (deltaRingAinf p C) :=
  letI := deltaRingAinf p C
  TauCeti.Prism.ofIsDistinguished
    (periodPrisms_spec p C ε hε).1.1
    (periodPrisms_spec p C ε hε).1.2.1
    (periodPrisms_spec p C ε hε).1.2.2.1

/-- Paper: Complete Definition A.7.6.1 and Definition A.7.6.5, pp. 591, 592. The Frobenius-shifted period prism
`(A_inf, (ξ̃))`. -/
@[expose] def periodPrismXiTilde (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    @TauCeti.Prism p.val _ (Ainf(p.val, C)) _ (deltaRingAinf p C) :=
  letI := deltaRingAinf p C
  TauCeti.Prism.ofIsDistinguished
    (periodPrisms_spec p C ε hε).2.1
    (periodPrisms_spec p C ε hε).2.2.1
    (periodPrisms_spec p C ε hε).2.2.2.1

/-- Paper: Complete Definition A.7.6.1, p. 591, display (ADI 7.6.3). The maps `f_- : (D_p, (d)) → (A_inf, (ξ))`,
`f : (D_p, (d)) → (A_inf, (ξ̃))` and `φ : (A_inf, (ξ)) → (A_inf, (ξ̃))` are maps of prisms. -/
theorem periodMaps_prism (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    letI := deltaRingDp p
    letI := deltaRingAinf p C
    (TauCeti.DeltaRing.IsDeltaMap p.val (periodMapDpMinus p C ε hε) ∧
     (qDeRhamPrism p).ideal.map (periodMapDpMinus p C ε hε) =
       (periodPrismXi p C ε hε).ideal) ∧
    (TauCeti.DeltaRing.IsDeltaMap p.val (periodMapDp p C ε hε) ∧
     (qDeRhamPrism p).ideal.map (periodMapDp p C ε hε) =
       (periodPrismXiTilde p C ε hε).ideal) ∧
    (TauCeti.DeltaRing.IsDeltaMap p.val (φinf(p.val, C)).toRingHom ∧
     (periodPrismXi p C ε hε).ideal.map (φinf(p.val, C)).toRingHom =
       (periodPrismXiTilde p C ε hε).ideal) := by
  let _ : TauCeti.DeltaRing p.val Dp[p] := deltaRingDp p
  let _ : TauCeti.DeltaRing p.val (Ainf(p.val, C)) := deltaRingAinf p C
  have hdp : TauCeti.DeltaRing.IsDeltaMap p.val (periodMapDp p C ε hε) :=
    (period_graphs_eq p C ε hε).1
  have hphi : TauCeti.DeltaRing.IsDeltaMap p.val (φinf(p.val, C)).toRingHom :=
    sec7h2_isDeltaMap_frobeniusEquiv_ainf p C
  have hsymm : TauCeti.DeltaRing.IsDeltaMap p.val (φinf(p.val, C)).symm.toRingHom :=
    sec7h2_isDeltaMap_frobeniusEquiv_symm_ainf p C
  have hminus : TauCeti.DeltaRing.IsDeltaMap p.val (periodMapDpMinus p C ε hε) :=
    hsymm.comp hdp
  have hq : (qDeRhamPrism p).ideal = Ideal.span {qDeRhamGen p} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have hxi : (periodPrismXi p C ε hε).ideal = Ideal.span {xi p.val C ε hε} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have hxt : (periodPrismXiTilde p C ε hε).ideal = Ideal.span {periodXiTilde p C ε hε} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  refine ⟨⟨hminus, ?_⟩, ⟨hdp, ?_⟩, ⟨hphi, ?_⟩⟩
  · rw [hq, hxi, Ideal.map_span, Set.image_singleton, qDeRhamGen, (period_scalars p C ε hε).2.1]
  · rw [hq, hxt, Ideal.map_span, Set.image_singleton, qDeRhamGen, (period_scalars p C ε hε).2.2.1]
  · rw [hxi, hxt, Ideal.map_span, Set.image_singleton]
    rfl

end BasePrisms

/-! ### Definition 7.6.4: the base-changed algebra `R(B/t)` and the prism nerve rings `E_B^n` -/

section PrismChart

variable (p : Nat.Primes) (B : Type) [CommRing B] (t : B) (R : Type) [CommRing R]

/-- Paper: Complete Definition A.7.6.5, p. 592, display (ADI 7.6.8). The `p`-adic completion ideal on
`R ⊗_ℤ (B/t)`. -/
@[expose] def baseModIdeal : Ideal (R ⊗[ℤ] (B ⧸ Ideal.span {t})) :=
  Ideal.span {((p.val : ℕ) : R ⊗[ℤ] (B ⧸ Ideal.span {t}))}

/-- Paper: Complete Definition A.7.6.5, p. 592, display (ADI 7.6.8). The `p`-adically completed base-changed
algebra `R(B/t) = (R ⊗_ℤ B/t)^∧_p`, independent of any choice of étale coordinates on `R`. -/
def baseModRing : Type :=
  AdicCompletion (baseModIdeal p B t R) (R ⊗[ℤ] (B ⧸ Ideal.span {t}))

/-- Commutative ring structure on `R(B/t)`. -/
instance instCommRingBaseModRingSec7h2 : CommRing (baseModRing p B t R) :=
  inferInstanceAs (CommRing (AdicCompletion (baseModIdeal p B t R) (R ⊗[ℤ] (B ⧸ Ideal.span {t}))))

/-- Paper: Complete Definition A.7.6.5, p. 592, display (ADI 7.6.8). The base map `B/t → R(B/t)`. -/
def baseModRingBaseMap : (B ⧸ Ideal.span {t}) →+* baseModRing p B t R :=
  (algebraMap (R ⊗[ℤ] (B ⧸ Ideal.span {t}))
      (AdicCompletion (baseModIdeal p B t R) (R ⊗[ℤ] (B ⧸ Ideal.span {t})))).comp
    Algebra.TensorProduct.includeRight.toRingHom

/-- `B/t`-algebra structure on `R(B/t)`. -/
instance instAlgebraBaseModRingSec7h2 : Algebra (B ⧸ Ideal.span {t}) (baseModRing p B t R) :=
  (baseModRingBaseMap p B t R).toAlgebra

/-- Paper: Complete Definition A.7.6.5, p. 592, display (ADI 7.6.8). The canonical map `R → R(B/t)`. -/
def baseModRingOfR : R →+* baseModRing p B t R :=
  (algebraMap (R ⊗[ℤ] (B ⧸ Ideal.span {t}))
      (AdicCompletion (baseModIdeal p B t R) (R ⊗[ℤ] (B ⧸ Ideal.span {t})))).comp
    Algebra.TensorProduct.includeLeftRingHom

/-- Paper: Complete Definition A.7.6.5, p. 592, display (ADI 7.6.8). `R(B/t)` as a commutative `B/t`-algebra. -/
@[expose] def baseModRingAlg : CommAlgCat.{0} (B ⧸ Ideal.span {t}) :=
  CommAlgCat.of (B ⧸ Ideal.span {t}) (baseModRing p B t R)

/-- Paper: Complete Definition A.7.6.5, p. 592, displays (ADI 7.6.8)–(A.7.6.9). The index set of variables
adjoined to `B ⊗_ℤ R` in `E_B^n`: `x_{i,k}` for `1 ≤ i ≤ r`, `k ≥ 1`, together with
`u_{i,j,l}` for `1 ≤ i ≤ r`, `1 ≤ j ≤ n`, `l ≥ 0` (empty when `n = 0`). -/
@[expose] def PrismNerveVar (r n : ℕ) : Type :=
  (Fin r × ℕ+) ⊕ (Fin r × Fin n × ℕ)

/-- Paper: Complete Definition A.7.6.5, p. 592, displays (ADI 7.6.8)–(A.7.6.9). The completion ideal `(p, t)`
on the polynomial ring `(B ⊗_ℤ R)[x_{i,k}, u_{i,j,l}]`. -/
@[expose] def prismNerveIdeal (r n : ℕ) :
    Ideal (MvPolynomial (PrismNerveVar r n) (B ⊗[ℤ] R)) :=
  Ideal.span {((p.val : ℕ) : MvPolynomial (PrismNerveVar r n) (B ⊗[ℤ] R)),
    MvPolynomial.C (t ⊗ₜ[ℤ] (1 : R))}

/-- Paper: Complete Definition A.7.6.5, p. 592, displays (ADI 7.6.8)–(A.7.6.9). The `(p, t)`-completed prism
nerve ring `E_B^n = ((B ⊗_ℤ R)[x_{i,k}, u_{i,j,l}])^∧_{(p, t)}` (for `n = 0`, `E_B^0`). -/
def prismNerveRing (r n : ℕ) : Type :=
  AdicCompletion (prismNerveIdeal p B t R r n) (MvPolynomial (PrismNerveVar r n) (B ⊗[ℤ] R))

/-- Commutative ring structure on `E_B^n`. -/
instance instCommRingPrismNerveRingSec7h2 (r n : ℕ) : CommRing (prismNerveRing p B t R r n) :=
  inferInstanceAs (CommRing
    (AdicCompletion (prismNerveIdeal p B t R r n) (MvPolynomial (PrismNerveVar r n) (B ⊗[ℤ] R))))

/-- Paper: Complete Definition A.7.6.5, p. 592. The completion map from the polynomial ring into
`E_B^n`. -/
def prismNerveOfPoly (r n : ℕ) :
    MvPolynomial (PrismNerveVar r n) (B ⊗[ℤ] R) →+* prismNerveRing p B t R r n :=
  algebraMap (MvPolynomial (PrismNerveVar r n) (B ⊗[ℤ] R))
    (AdicCompletion (prismNerveIdeal p B t R r n) (MvPolynomial (PrismNerveVar r n) (B ⊗[ℤ] R)))

/-- Paper: Complete Definition A.7.6.5, p. 592. The base map `B → E_B^n`. -/
def prismNerveBaseMap (r n : ℕ) : B →+* prismNerveRing p B t R r n :=
  (prismNerveOfPoly p B t R r n).comp (MvPolynomial.C.comp Algebra.TensorProduct.includeLeftRingHom)

/-- `B`-algebra structure on `E_B^n`. -/
instance instAlgebraPrismNerveRingSec7h2 (r n : ℕ) : Algebra B (prismNerveRing p B t R r n) :=
  (prismNerveBaseMap p B t R r n).toAlgebra

/-- Paper: Complete Definition A.7.6.5, p. 592. The canonical map `R → E_B^n`. -/
def prismNerveRingMap (r n : ℕ) : R →+* prismNerveRing p B t R r n :=
  (prismNerveOfPoly p B t R r n).comp
    (MvPolynomial.C.comp Algebra.TensorProduct.includeRight.toRingHom)

/-- Paper: Complete Definition A.7.6.5, p. 592. `E_B^n` as a commutative `B`-algebra. -/
@[expose] def prismNerveAlg (r n : ℕ) : CommAlgCat.{0} B :=
  CommAlgCat.of B (prismNerveRing p B t R r n)

/-- Paper: Complete Definition A.7.6.5, p. 592 ("We set `x_{i,0} = x_i` and `x_{i,k} = δ^k x_i`"). -/
@[expose] def prismVarX {r : ℕ} (n : ℕ) (F : ZFrame r R) (i : Fin r) (k : ℕ) :
    prismNerveRing p B t R r n :=
  match k with
  | 0 => prismNerveRingMap p B t R r n (F.x (MvPolynomial.X i))
  | m + 1 => prismNerveOfPoly p B t R r n (MvPolynomial.X (Sum.inl (i, ⟨m + 1, Nat.succ_pos m⟩)))

/-- Paper: Complete Definition A.7.6.5, p. 592 ("Here `u_{i,j,l} = δ^l u_{i,j,0}`"). -/
@[expose] def prismVarU {r : ℕ} (n : ℕ) (i : Fin r) (j : Fin n) (l : ℕ) :
    prismNerveRing p B t R r n :=
  prismNerveOfPoly p B t R r n (MvPolynomial.X (Sum.inr (i, j, l)))

/-- Paper: Complete Definition A.7.6.5, p. 592 ("On rings of regular functions the `j`th lift is
`x_i + t u_{i,j,0}`"). The `j`-th lift of `x_i` in `E_B^n` for `0 ≤ j ≤ n` (`j = 0` is `x_i`,
and `j = m + 1` is `x_i + t u_{i,m,0}`). -/
@[expose] def prismLift {r : ℕ} (n : ℕ) (F : ZFrame r R) (i : Fin r) (j : Fin (n + 1)) :
    prismNerveRing p B t R r n :=
  match j with
  | ⟨0, _⟩ => prismVarX p B t R n F i 0
  | ⟨m + 1, hm⟩ =>
    prismVarX p B t R n F i 0 +
      prismNerveBaseMap p B t R r n t * prismVarU p B t R n i ⟨m, Nat.lt_of_succ_lt_succ hm⟩ 0

/-- The prism nerve ring identified with the adic completion defining it. -/
def prismNerveCompletionEquiv (r n : ℕ) :
    prismNerveRing p B t R r n ≃+*
      AdicCompletion (prismNerveIdeal p B t R r n) (MvPolynomial (PrismNerveVar r n) (B ⊗[ℤ] R)) :=
  RingEquiv.refl _

/-- The identification sends the polynomial inclusion to the completion map. -/
theorem prismNerveCompletionEquiv_ofPoly (r n : ℕ) :
    (prismNerveCompletionEquiv p B t R r n).toRingHom.comp (prismNerveOfPoly p B t R r n) =
      algebraMap _ _ := by
  rfl

/-- The prism nerve base map is induced from the polynomial coefficient map. -/
theorem prismNerveBaseMap_def (r n : ℕ) :
    prismNerveBaseMap p B t R r n =
      (prismNerveOfPoly p B t R r n).comp
        (MvPolynomial.C.comp Algebra.TensorProduct.includeLeftRingHom) := by
  rfl

/-- The residue completion map preserves the two tensor factors. -/
theorem baseModRing_presentation :
    ∃ i : R ⊗[ℤ] (B ⧸ Ideal.span {t}) →+* baseModRing p B t R,
      (∃ e : baseModRing p B t R ≃+*
        AdicCompletion (baseModIdeal p B t R) (R ⊗[ℤ] (B ⧸ Ideal.span {t})),
        e.toRingHom.comp i = algebraMap _ _) ∧
      i.comp Algebra.TensorProduct.includeLeftRingHom = baseModRingOfR p B t R ∧
      i.comp Algebra.TensorProduct.includeRight.toRingHom = baseModRingBaseMap p B t R := by
  refine ⟨algebraMap _ (AdicCompletion (baseModIdeal p B t R) _), ⟨RingEquiv.refl _, ?_⟩, ?_, ?_⟩
  all_goals rfl

/-- The inclusion from R uses the right tensor factor of the polynomial coefficients. -/
theorem prismNerveRingMap_def (r n : ℕ) :
    prismNerveRingMap p B t R r n =
      (prismNerveOfPoly p B t R r n).comp
        (MvPolynomial.C.comp Algebra.TensorProduct.includeRight.toRingHom) := by
  rfl

end PrismChart

section PeriodBaseModLink

/-- Paper: Complete Lemma A.7.6.2 and Definition A.7.6.5, pp. 591, 592. Both residue base changes
`R(A_inf/ξ)` and `R(A_inf/ξ̃)` are canonically isomorphic as rings to the formal coordinate ring
`periodFormalRing p C R = (R ⊗_ℤ 𝒪)^∧_p`, compatibly with `R` and with `θ` / `θ̃`. -/
theorem period_baseModRing_equiv (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (R : Type) [CommRing R] :
    (∃ e₁ : baseModRing p (Ainf(p.val, C)) (xi p.val C ε hε) R ≃+* periodFormalRing p C R,
      (∀ r : R, e₁ (baseModRingOfR p (Ainf(p.val, C)) (xi p.val C ε hε) R r) =
        periodFormalRingOfR p C R r) ∧
      (∀ a : Ainf(p.val, C),
        e₁ (baseModRingBaseMap p (Ainf(p.val, C)) (xi p.val C ε hε) R (Ideal.Quotient.mk _ a)) =
          periodFormalRingBaseMap p C R (periodTheta p C a))) ∧
    (∃ e₂ : baseModRing p (Ainf(p.val, C)) (periodXiTilde p C ε hε) R ≃+* periodFormalRing p C R,
      (∀ r : R, e₂ (baseModRingOfR p (Ainf(p.val, C)) (periodXiTilde p C ε hε) R r) =
        periodFormalRingOfR p C R r) ∧
      (∀ a : Ainf(p.val, C),
        e₂ (baseModRingBaseMap p (Ainf(p.val, C)) (periodXiTilde p C ε hε) R
            (Ideal.Quotient.mk _ a)) =
          periodFormalRingBaseMap p C R (periodThetaTilde p C a))) := by
  sorry

end PeriodBaseModLink

/-! ### Lemma 7.6.5: the ideal and rectangular inverse limit of a bounded test prism -/

section BoundedPrism

/-- Paper: Complete Lemma A.7.6.6, p. 593, display (ADI 7.6.10). The ideal `(pᵃ, sᵏ)` of `T` at precision
`(a, k)`. -/
@[expose] def rectIdeal (p : Nat.Primes) (T : Type) [CommRing T] (s : T) (ak : ℕ × ℕ) : Ideal T :=
  Ideal.span {((p.val : ℕ) : T) ^ ak.1, s ^ ak.2}

/-- Monotonicity of the ideals `(pᵃ, sᵏ)` in `(a, k)`. -/
theorem rectIdeal_antitone (p : Nat.Primes) (T : Type) [CommRing T] (s : T)
    {ak₁ ak₂ : ℕ × ℕ} (h : ak₁ ≤ ak₂) :
    rectIdeal p T s ak₂ ≤ rectIdeal p T s ak₁ := by
  refine Ideal.span_le.mpr ?_
  rintro x (rfl | rfl)
  · obtain ⟨c, hc⟩ := pow_dvd_pow ((p.val : ℕ) : T) h.1
    rw [SetLike.mem_coe, hc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · obtain ⟨c, hc⟩ := pow_dvd_pow s h.2
    rw [SetLike.mem_coe, hc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- Paper: Complete Lemma A.7.6.6, p. 593, display (ADI 7.6.10). The rectangular inverse limit
`\varprojlim_{a,k} T/(pᵃ, sᵏ)` as the subring of compatible families in the product of quotients. -/
@[expose] def rectLimit (p : Nat.Primes) (T : Type) [CommRing T] (s : T) :
    Subring (∀ ak : ℕ × ℕ, T ⧸ rectIdeal p T s ak) where
  carrier := { f | ∀ (ak₁ ak₂ : ℕ × ℕ) (h : ak₁ ≤ ak₂),
    Ideal.Quotient.factor (rectIdeal_antitone p T s h) (f ak₂) = f ak₁ }
  mul_mem' hf hg _ _ h := by rw [Pi.mul_apply, map_mul, hf _ _ h, hg _ _ h]; rfl
  one_mem' _ _ _ := map_one _
  add_mem' hf hg _ _ h := by rw [Pi.add_apply, map_add, hf _ _ h, hg _ _ h]; rfl
  zero_mem' _ _ _ := map_zero _
  neg_mem' hf _ _ h := by rw [Pi.neg_apply, map_neg, hf _ _ h]; rfl

/-- Paper: Complete Lemma A.7.6.6, p. 593, display (ADI 7.6.10). The canonical ring map
`T → \varprojlim_{a,k} T/(pᵃ, sᵏ)`. -/
@[expose] def toRectLimit (p : Nat.Primes) (T : Type) [CommRing T] (s : T) :
    T →+* rectLimit p T s where
  toFun x := ⟨fun ak ↦ Ideal.Quotient.mk (rectIdeal p T s ak) x, fun _ _ _ ↦ rfl⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

section Sec7h2BoundedPrismHelpers

open scoped Pointwise

private theorem sec7h2_sup_pow_add_le {R : Type*} [CommRing R] (J₁ J₂ : Ideal R) :
    ∀ n m k : ℕ, m + k = n → (J₁ ⊔ J₂) ^ n ≤ J₁ ^ m ⊔ J₂ ^ k := by
  intro n
  induction n with
  | zero =>
    intro m k hmk
    have hm : m = 0 := by omega
    subst hm
    simp only [pow_zero, Ideal.one_eq_top, top_sup_eq, le_top]
  | succ n ih =>
    intro m k hmk
    cases m with
    | zero =>
      simp only [pow_zero, Ideal.one_eq_top, top_sup_eq, le_top]
    | succ m =>
      cases k with
      | zero =>
        simp only [pow_zero, Ideal.one_eq_top, sup_top_eq, le_top]
      | succ k =>
        rw [pow_succ', Ideal.sup_mul]
        refine sup_le ?_ ?_
        · calc
            J₁ * (J₁ ⊔ J₂) ^ n ≤ J₁ * (J₁ ^ m ⊔ J₂ ^ (k + 1)) :=
              Ideal.mul_mono_right (ih m (k + 1) (by omega))
            _ = J₁ * J₁ ^ m ⊔ J₁ * J₂ ^ (k + 1) := Ideal.mul_sup _ _ _
            _ ≤ J₁ ^ (m + 1) ⊔ J₂ ^ (k + 1) :=
              sup_le_sup (by rw [pow_succ']) Ideal.mul_le_right
        · calc
            J₂ * (J₁ ⊔ J₂) ^ n ≤ J₂ * (J₁ ^ (m + 1) ⊔ J₂ ^ k) :=
              Ideal.mul_mono_right (ih (m + 1) k (by omega))
            _ = J₂ * J₁ ^ (m + 1) ⊔ J₂ * J₂ ^ k := Ideal.mul_sup _ _ _
            _ ≤ J₁ ^ (m + 1) ⊔ J₂ ^ (k + 1) :=
              sup_le_sup Ideal.mul_le_right (by rw [pow_succ'])

private theorem sec7h2_mem_span_pow_smul_top_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : R) (n : ℕ) (x : M) :
    x ∈ (Ideal.span {f} ^ n • ⊤ : Submodule R M) ↔ ∃ a : M, f ^ n • a = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

private theorem sec7h2_isHausdorff_of_bounded_torsion {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {f : R} (hM : TauCeti.IsDerivedComplete (Ideal.span {f}) M)
    {c : ℕ} (htors : ∀ x : M, (∃ m : ℕ, f ^ m • x = 0) → f ^ c • x = 0) :
    IsHausdorff (Ideal.span {f}) M := by
  let K : Submodule R M := ⨅ n : ℕ, (Ideal.span {f} ^ n • ⊤ : Submodule R M)
  have hK : K ≤ f • K := by
    intro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists]
    have hx1 : x ∈ (Ideal.span {f} ^ (c + 1) • ⊤ : Submodule R M) :=
      (Submodule.mem_iInf _).mp hx (c + 1)
    obtain ⟨a, ha⟩ := (sec7h2_mem_span_pow_smul_top_iff f (c + 1) x).mp hx1
    refine ⟨f ^ c • a, ?_, ?_⟩
    · rw [Submodule.mem_iInf]
      intro m
      rw [sec7h2_mem_span_pow_smul_top_iff]
      have hxm : x ∈ (Ideal.span {f} ^ (m + c + 1) • ⊤ : Submodule R M) :=
        (Submodule.mem_iInf _).mp hx (m + c + 1)
      obtain ⟨b, hb⟩ := (sec7h2_mem_span_pow_smul_top_iff f (m + c + 1) x).mp hxm
      have hdiff : f ^ (c + 1) • (a - f ^ m • b) = 0 := by
        rw [smul_sub, ha, smul_smul, ← pow_add, show c + 1 + m = m + c + 1 by omega, hb, sub_self]
      have hkill : f ^ c • (a - f ^ m • b) = 0 := htors _ ⟨c + 1, hdiff⟩
      rw [smul_sub, sub_eq_zero] at hkill
      refine ⟨f ^ c • b, ?_⟩
      rw [hkill, smul_smul, smul_smul, mul_comm]
    · rw [smul_smul, ← pow_succ', ha]
  have hKbot : K = ⊥ :=
    hM.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self f) hK
  refine ⟨fun x hx ↦ ?_⟩
  have hxK : x ∈ K := by
    rw [Submodule.mem_iInf]
    intro n
    exact SModEq.zero.mp (hx n)
  rw [hKbot] at hxK
  exact (Submodule.mem_bot R).mp hxK

private theorem sec7h2_pow_torsion_bound_ideal {R : Type*} [CommRing R] {f s : R}
    (hs : IsRegular s) {c : ℕ}
    (hc : ∀ y : R, (∃ m : ℕ, f ^ m * y ∈ Ideal.span {s}) → f ^ c * y ∈ Ideal.span {s}) :
    ∀ k : ℕ, ∀ y : R, (∃ m : ℕ, f ^ m * y ∈ Ideal.span {s ^ k}) →
      f ^ (k * c) * y ∈ Ideal.span {s ^ k} := by
  intro k
  induction k with
  | zero =>
    intro y _
    simp only [pow_zero, Ideal.span_singleton_one, Submodule.mem_top]
  | succ k ih =>
    intro y ⟨m, hm⟩
    have hm' : f ^ m * y ∈ Ideal.span {s ^ k} := by
      have hd : Ideal.span {s ^ (k + 1)} ≤ Ideal.span {s ^ k} := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow s (Nat.le_succ k)
      exact hd hm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (ih y ⟨m, hm'⟩)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hm
    have hmul : s ^ k * (f ^ m * z) = s ^ k * (s * (f ^ (k * c) * w)) := by
      calc
        s ^ k * (f ^ m * z) = f ^ m * (s ^ k * z) := by ring
        _ = f ^ m * (f ^ (k * c) * y) := by rw [← hz]
        _ = f ^ (k * c) * (f ^ m * y) := by ring
        _ = f ^ (k * c) * (s ^ (k + 1) * w) := by rw [hw]
        _ = s ^ k * (s * (f ^ (k * c) * w)) := by rw [pow_succ]; ring
    have hfz : f ^ m * z ∈ Ideal.span {s} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨f ^ (k * c) * w, (hs.pow k).left hmul⟩
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hc z ⟨m, hfz⟩)
    rw [Ideal.mem_span_singleton]
    refine ⟨u, ?_⟩
    calc
      f ^ ((k + 1) * c) * y = f ^ c * (f ^ (k * c) * y) := by
        rw [Nat.add_mul, one_mul, pow_add, mul_assoc, mul_comm (f ^ (k * c))]
        ring
      _ = f ^ c * (s ^ k * z) := by rw [hz]
      _ = s ^ k * (f ^ c * z) := by ring
      _ = s ^ k * (s * u) := by rw [hu]
      _ = s ^ (k + 1) * u := by rw [pow_succ]; ring

private theorem sec7h2_isHausdorff_sup_of_bounded {T : Type*} [CommRing T] {f s : T}
    (hDC : TauCeti.IsDerivedComplete (Ideal.span {f} ⊔ Ideal.span {s}) T)
    (hs : IsRegular s) {c : ℕ}
    (hc : ∀ y : T, (∃ m : ℕ, f ^ m * y ∈ Ideal.span {s}) → f ^ c * y ∈ Ideal.span {s}) :
    IsHausdorff (Ideal.span {f} ⊔ Ideal.span {s}) T := by
  let I : Ideal T := Ideal.span {f} ⊔ Ideal.span {s}
  have hDC_f : TauCeti.IsDerivedComplete (Ideal.span {f}) T := hDC.of_le le_sup_left
  have hDC_s : TauCeti.IsDerivedComplete (Ideal.span {s}) T := hDC.of_le le_sup_right
  have hHs : IsHausdorff (Ideal.span {s}) T :=
    sec7h2_isHausdorff_of_bounded_torsion hDC_s (c := 0) fun x ⟨m, hm⟩ ↦ by
      rw [smul_eq_mul] at hm
      have hx0 : x = 0 := (hs.pow m).left (by dsimp only; rw [hm, mul_zero])
      rw [hx0, smul_zero]
  refine ⟨fun x hx ↦ ?_⟩
  have hx_mem : ∀ n : ℕ, x ∈ I ^ n := fun n ↦ by
    have h0 := SModEq.zero.mp (hx n)
    simpa only [smul_eq_mul, Ideal.mul_top] using h0
  have hx_s : ∀ k : ℕ, x ≡ 0 [SMOD (Ideal.span {s} ^ k • ⊤ : Submodule T T)] := by
    intro k
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    let g : T →ₗ[T] T := LinearMap.mulLeft T (s ^ k)
    have hrange : LinearMap.range g = Ideal.span {s ^ k} := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Ideal.mem_span_singleton, g]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
    have hDC_Q : TauCeti.IsDerivedComplete (Ideal.span {f}) (T ⧸ Ideal.span {s ^ k}) := by
      rw [← hrange]
      exact hDC_f.quotient_range hDC_f g
    have htors_Q : ∀ z : T ⧸ Ideal.span {s ^ k},
        (∃ m : ℕ, f ^ m • z = 0) → f ^ (k * c) • z = 0 := by
      intro z ⟨m, hm⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk (Ideal.span {s ^ k}) (f ^ m * y) = 0 at hm
      rw [Ideal.Quotient.eq_zero_iff_mem] at hm
      change Ideal.Quotient.mk (Ideal.span {s ^ k}) (f ^ (k * c) * y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact sec7h2_pow_torsion_bound_ideal hs hc k y ⟨m, hm⟩
    have hHQ : IsHausdorff (Ideal.span {f}) (T ⧸ Ideal.span {s ^ k}) :=
      sec7h2_isHausdorff_of_bounded_torsion hDC_Q htors_Q
    have hmk0 : Ideal.Quotient.mk (Ideal.span {s ^ k}) x = 0 := by
      refine hHQ.haus' _ fun m ↦ ?_
      rw [SModEq.zero, sec7h2_mem_span_pow_smul_top_iff]
      have hxmk : x ∈ Ideal.span {f} ^ m ⊔ Ideal.span {s} ^ k :=
        sec7h2_sup_pow_add_le (Ideal.span {f}) (Ideal.span {s}) (m + k) m k rfl (hx_mem (m + k))
      rw [Submodule.mem_sup] at hxmk
      obtain ⟨u, hu, v, hv, huv⟩ := hxmk
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
      rw [Ideal.span_singleton_pow] at hv
      obtain ⟨a, rfl⟩ := hu
      refine ⟨Ideal.Quotient.mk (Ideal.span {s ^ k}) a, ?_⟩
      change Ideal.Quotient.mk (Ideal.span {s ^ k}) (f ^ m * a) =
        Ideal.Quotient.mk (Ideal.span {s ^ k}) x
      rw [Ideal.Quotient.eq, ← huv]
      have : f ^ m * a - (f ^ m * a + v) = -v := by ring
      rw [this]
      exact neg_mem hv
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk0
  exact hHs.haus' x hx_s

private theorem sec7h2_rectIdeal_eq_sup (p : Nat.Primes) (T : Type) [CommRing T] (s : T)
    (a k : ℕ) :
    rectIdeal p T s (a, k) = Ideal.span {((p.val : ℕ) : T)} ^ a ⊔ Ideal.span {s} ^ k := by
  rw [rectIdeal, Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← Ideal.span_union,
    Set.singleton_union]

private theorem sec7h2_rectIdeal_diag_le_pow (p : Nat.Primes) (T : Type) [CommRing T] (s : T)
    (n : ℕ) :
    rectIdeal p T s (n, n) ≤ (Ideal.span {((p.val : ℕ) : T)} ⊔ Ideal.span {s}) ^ n := by
  rw [sec7h2_rectIdeal_eq_sup]
  exact sup_le (Ideal.pow_right_mono le_sup_left n) (Ideal.pow_right_mono le_sup_right n)

private theorem sec7h2_bijective_toRectLimit_of_isAdicComplete (p : Nat.Primes) (T : Type)
    [CommRing T] (s : T)
    [hC : IsAdicComplete (Ideal.span {((p.val : ℕ) : T)} ⊔ Ideal.span {s}) T] :
    Function.Bijective (toRectLimit p T s) := by
  let I : Ideal T := Ideal.span {((p.val : ℕ) : T)} ⊔ Ideal.span {s}
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hsub : x - y = 0 := by
      refine hC.toIsHausdorff.haus' (x - y) fun n ↦ ?_
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      have hn : Ideal.Quotient.mk (rectIdeal p T s (n, n)) x =
          Ideal.Quotient.mk (rectIdeal p T s (n, n)) y :=
        congrArg (fun f : rectLimit p T s ↦ f.val (n, n)) hxy
      exact sec7h2_rectIdeal_diag_le_pow p T s n (Ideal.Quotient.eq.mp hn)
    exact sub_eq_zero.mp hsub
  · intro u
    choose a ha using fun n : ℕ ↦ Ideal.Quotient.mk_surjective (u.val (n, n))
    have hcauchy : ∀ {m n : ℕ}, m ≤ n → a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule T T)] := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have hfac := u.property (m, m) (n, n) ⟨hmn, hmn⟩
      rw [← ha n, ← ha m, Ideal.Quotient.factor_mk] at hfac
      exact sec7h2_rectIdeal_diag_le_pow p T s m (Ideal.Quotient.eq.mp hfac.symm)
    obtain ⟨x, hx⟩ := hC.toIsPrecomplete.prec' a hcauchy
    refine ⟨x, Subtype.ext (funext fun ak ↦ ?_)⟩
    let n : ℕ := ak.1 + ak.2
    have hxn : a n - x ∈ I ^ n := by
      have h0 := (SModEq.sub_mem).mp (hx n)
      simpa only [smul_eq_mul, Ideal.mul_top] using h0
    have hmem : a n - x ∈ rectIdeal p T s ak := by
      rw [sec7h2_rectIdeal_eq_sup]
      exact sec7h2_sup_pow_add_le _ _ n ak.1 ak.2 rfl hxn
    have hmk_eq : Ideal.Quotient.mk (rectIdeal p T s ak) x =
        Ideal.Quotient.mk (rectIdeal p T s ak) (a n) :=
      (Ideal.Quotient.eq.mpr hmem).symm
    have hle : ak ≤ (n, n) := ⟨Nat.le_add_right ak.1 ak.2, Nat.le_add_left ak.2 ak.1⟩
    have hfac := u.property ak (n, n) hle
    rw [← ha n, Ideal.Quotient.factor_mk] at hfac
    exact hmk_eq.trans hfac

end Sec7h2BoundedPrismHelpers

/-- Auxiliary generalization of Lemma 7.6.5, p. 102, display (7.6.10), to an arbitrary oriented
base prism `(B, (t))`: for any bounded test prism `(T, J)` over `(B, (t))`, the image of `t`
generates `J` and is regular on `T`, and `T ≃ \varprojlim_{a,k} T/(pᵃ, tᵏ)`. -/
theorem bounded_prism_ideal_and_limit_aux (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B]
    (PB : TauCeti.Prism p.val B) (t : B) (_ht : PB.ideal = Ideal.span {t})
    {T : Type} [CommRing T] [TauCeti.DeltaRing p.val T]
    (PT : TauCeti.Prism p.val T) (_hPT : PT.IsBounded)
    (g : B →+* T) (_hgδ : TauCeti.DeltaRing.IsDeltaMap p.val g)
    (_hgI : PB.ideal.map g ≤ PT.ideal) :
    PT.ideal = Ideal.span {g t} ∧
    IsRegular (g t) ∧
    Function.Bijective (toRectLimit p T (g t)) := by
  have hideal : PT.ideal = Ideal.span {g t} := by
    rw [← TauCeti.Prism.map_ideal_eq PB PT _hgδ _hgI, _ht, Ideal.map_span, Set.image_singleton]
  let oT : TauCeti.Prism.Orientation PT := ⟨g t, hideal⟩
  have hreg : IsRegular (g t) := oT.isRegular
  refine ⟨hideal, hreg, ?_⟩
  have hDC : TauCeti.IsDerivedComplete
      (Ideal.span {((p.val : ℕ) : T)} ⊔ Ideal.span {g t}) T := by
    simpa only [hideal] using PT.isDerivedComplete
  obtain ⟨c, hc⟩ := (TauCeti.Prism.isBounded_iff PT).mp _hPT
  have hc' : ∀ y : T,
      (∃ m : ℕ, ((p.val : ℕ) : T) ^ m * y ∈ Ideal.span {g t}) →
      ((p.val : ℕ) : T) ^ c * y ∈ Ideal.span {g t} := by
    intro y ⟨m, hm⟩
    have h1 : (((p.val : ℕ) : T ⧸ PT.ideal) ^ m) * Ideal.Quotient.mk PT.ideal y = 0 := by
      change Ideal.Quotient.mk PT.ideal (((p.val : ℕ) : T) ^ m * y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hideal]
      exact hm
    have h2 := hc (Ideal.Quotient.mk PT.ideal y) ⟨m, h1⟩
    change Ideal.Quotient.mk PT.ideal (((p.val : ℕ) : T) ^ c * y) = 0 at h2
    rw [Ideal.Quotient.eq_zero_iff_mem, hideal] at h2
    exact h2
  have hH : IsHausdorff (Ideal.span {((p.val : ℕ) : T)} ⊔ Ideal.span {g t}) T :=
    sec7h2_isHausdorff_sup_of_bounded hDC hreg hc'
  have hFG : (Ideal.span {((p.val : ℕ) : T)} ⊔ Ideal.span {g t}).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have : IsAdicComplete (Ideal.span {((p.val : ℕ) : T)} ⊔ Ideal.span {g t}) T :=
    (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hFG).mpr ⟨hDC, hH⟩
  exact sec7h2_bijective_toRectLimit_of_isAdicComplete p T (g t)

/-- Paper: Complete Lemma A.7.6.6, p. 593, `lem:i7-bounded-prism`, display (ADI 7.6.10) (`eq:i7-test-prism-limit`),
first Definition 7.6.4 base `(D_p, (d))`. For any bounded test prism `(T, J)` over `(D_p, (d))`,
the image of `d` generates `J` and is regular on `T`, and `T ≃ \varprojlim_{a,k} T/(pᵃ, dᵏ)`. -/
theorem bounded_prism_ideal_and_limit_Dp (p : Nat.Primes) [Fact p.val.Prime]
    {T : Type} [CommRing T] [TauCeti.DeltaRing p.val T]
    (PT : TauCeti.Prism p.val T) (_hPT : PT.IsBounded)
    (g : Dp[p] →+* T)
    (_hgδ : letI := deltaRingDp p; TauCeti.DeltaRing.IsDeltaMap p.val g)
    (_hgI : letI := deltaRingDp p; (qDeRhamPrism p).ideal.map g ≤ PT.ideal) :
    PT.ideal = Ideal.span {g (qDeRhamGen p)} ∧
    IsRegular (g (qDeRhamGen p)) ∧
    Function.Bijective (toRectLimit p T (g (qDeRhamGen p))) := by
  let _ := deltaRingDp p
  exact bounded_prism_ideal_and_limit_aux p (qDeRhamPrism p) (qDeRhamGen p)
    (TauCeti.Prism.ofIsDistinguished_ideal _ _ _) PT _hPT g _hgδ _hgI

/-- Paper: Complete Lemma A.7.6.6, p. 593, `lem:i7-bounded-prism`, display (ADI 7.6.10) (`eq:i7-test-prism-limit`),
second Definition 7.6.4 base `(A_inf, (ξ̃))`. For any bounded test prism `(T, J)` over
`(A_inf, (ξ̃))`, the image of `ξ̃` generates `J` and is regular on `T`, and
`T ≃ \varprojlim_{a,k} T/(pᵃ, ξ̃ᵏ)`. -/
theorem bounded_prism_ideal_and_limit_Ainf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    {T : Type} [CommRing T] [TauCeti.DeltaRing p.val T]
    (PT : TauCeti.Prism p.val T) (_hPT : PT.IsBounded)
    (g : Ainf(p.val, C) →+* T)
    (_hgδ : letI := deltaRingAinf p C; TauCeti.DeltaRing.IsDeltaMap p.val g)
    (_hgI : letI := deltaRingAinf p C; (periodPrismXiTilde p C ε hε).ideal.map g ≤ PT.ideal) :
    PT.ideal = Ideal.span {g (periodXiTilde p C ε hε)} ∧
    IsRegular (g (periodXiTilde p C ε hε)) ∧
    Function.Bijective (toRectLimit p T (g (periodXiTilde p C ε hε))) := by
  let _ := deltaRingAinf p C
  exact bounded_prism_ideal_and_limit_aux p (periodPrismXiTilde p C ε hε)
    (periodXiTilde p C ε hε) (TauCeti.Prism.ofIsDistinguished_ideal _ _ _)
    PT _hPT g _hgδ _hgI

end BoundedPrism

end Masullo.ADI.Scholze
