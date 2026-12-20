module

public import Masullo.AppendixA.PeriodComparison.CoefficientMaps
public import TauCeti.RingTheory.DeltaRing.Basic
import Masullo.AppendixA.PeriodComparison.GraphComparison_Imports

/-! Complete, Appendix A.

ADI v1, §7.6.1 "Change of coefficients on the graph", p. 101 (TeX lines 7560–7620):
`δ`-ring structures on `D_p` and `A_inf`, Lemma 7.6.3 (`lem:i7-period-graphs`, displays
(7.6.6)–(7.6.7)) and Example 7.6.1 (polynomial chart over the period ring).

Displays: (7.6.6), (7.6.7).

Conventions are in the header of `Sec7h`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise Masullo.ADI.Globalization
  Masullo.ADI.Comparison
open Masullo.ADII.Scholze (valuationRing IsRootSystem mu xi)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "φinf(" p "," C ")" => WittVector.frobeniusEquiv p (PreTilt (valuationRing C) p)
local notation "𝒫" => ObjectProperty.FullSubcategory (C := ZPres) ZPres.Generated

/-! ### Lemma 7.6.3 and Example 7.6.1: change of coefficients on graphs and polynomial charts -/

section Sec7h1Delta

private theorem sec7h1_phIdeal_fg (p : Nat.Primes) : (phIdeal p S).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

private theorem sec7h1_isRegular_p_dp (p : Nat.Primes) : IsRegular (p.val : Dp[p]) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, _⟩ := exists_apEquiv_adic p
  have hp_ne : (p.val : PowerSeries ℤ_[p.val]) ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.constantCoeff (R := ℤ_[p.val])) h0
    rw [map_natCast, map_zero] at hc
    exact (Nat.cast_ne_zero.mpr p.property.ne_zero) hc
  refine ⟨fun a b hab ↦ e.injective (mul_left_cancel₀ hp_ne ?_),
    fun a b hab ↦ e.injective (mul_right_cancel₀ hp_ne ?_)⟩
  · have h1 := congrArg e hab
    simpa only [map_mul, map_natCast] using h1
  · have h1 := congrArg e hab
    simpa only [map_mul, map_natCast] using h1

private theorem sec7h1_dp_approx (p : Nat.Primes) (x : Dp[p]) (n : ℕ) :
    ∃ s : S, x - algebraMap S Dp[p] s ∈ Ideal.map (algebraMap S Dp[p]) (phIdeal p S) ^ n := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (phIdeal p S) n x)
  refine ⟨s, ?_⟩
  rw [← Ideal.map_pow, ← AdicCompletion.ker_evalₐ_eq_map_powTC (sec7h1_phIdeal_fg p) n,
    RingHom.mem_ker, map_sub, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hs, sub_self]

private theorem sec7h1_isFrobeniusLift_frobDp (p : Nat.Primes) :
    TauCeti.DeltaRing.IsFrobeniusLift p.val (frobDp p) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  let π : PowerSeries ℤ_[p.val] →+* PowerSeries (ZMod p.val) :=
    PowerSeries.map (PadicInt.toZMod (p := p.val))
  let q : Dp[p] →+* PowerSeries (ZMod p.val) := π.comp e.toRingHom
  have hker : ∀ z : Dp[p], q z = 0 → (p.val : Dp[p]) ∣ z := by
    intro z hz
    have hcoeff : ∀ n : ℕ, ∃ c : ℤ_[p.val], PowerSeries.coeff n (e z) = (p.val : ℤ_[p.val]) * c := by
      intro n
      have h0 : PadicInt.toZMod (PowerSeries.coeff n (e z)) = 0 := by
        have := congrArg (PowerSeries.coeff n) hz
        simpa only [q, π, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          PowerSeries.coeff_map, map_zero] using this
      have hmem : PowerSeries.coeff n (e z) ∈ Ideal.span {(p.val : ℤ_[p.val])} := by
        rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
        exact h0
      exact Ideal.mem_span_singleton.mp hmem
    let v : PowerSeries ℤ_[p.val] := PowerSeries.mk fun n ↦ (hcoeff n).choose
    refine ⟨e.symm v, e.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply]
    refine PowerSeries.ext fun n ↦ ?_
    rw [← nsmul_eq_mul, map_nsmul, PowerSeries.coeff_mk, nsmul_eq_mul]
    exact (hcoeff n).choose_spec
  let φ₁ : Dp[p] →+* PowerSeries (ZMod p.val) := q.comp (frobDp p)
  have : CharP (PowerSeries (ZMod p.val)) p.val :=
    charP_of_injective_ringHom PowerSeries.C_injective p.val
  let φ₂ : Dp[p] →+* PowerSeries (ZMod p.val) :=
    (frobenius (PowerSeries (ZMod p.val)) p.val).comp q
  have hagree : φ₁.comp (algebraMap S Dp[p]) = φ₂.comp (algebraMap S Dp[p]) := by
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    simp only [φ₁, φ₂, RingHom.comp_apply, frobDp_algebraMap, Polynomial.expand_X, map_pow]
    exact (frobenius_def (R := PowerSeries (ZMod p.val)) p.val
      (q (algebraMap S Dp[p] Polynomial.X))).symm
  have hq_h : q (algebraMap S Dp[p] h) = PowerSeries.X := by
    simp only [q, π, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he,
      toAp_h, PowerSeries.map_X]
  have hφ₁_le : Ideal.map φ₁ (Ideal.map (algebraMap S Dp[p]) (phIdeal p S)) ≤
      Ideal.span {(PowerSeries.X : PowerSeries (ZMod p.val))} := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    change Ideal.span {(p.val : S), algebraMap S S h} ≤ _
    rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, map_natCast, map_natCast]
      have : ((p.val : ℕ) : PowerSeries (ZMod p.val)) = 0 := CharP.cast_eq_zero _ p.val
      rw [this]
      exact Ideal.zero_mem _
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply]
      change q (frobDp p (algebraMap S Dp[p] h)) ∈ _
      rw [frobDp_h, map_mul, hq_h]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hφ₂_le : Ideal.map φ₂ (Ideal.map (algebraMap S Dp[p]) (phIdeal p S)) ≤
      Ideal.span {(PowerSeries.X : PowerSeries (ZMod p.val))} := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    change Ideal.span {(p.val : S), algebraMap S S h} ≤ _
    rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, map_natCast, map_natCast]
      have : ((p.val : ℕ) : PowerSeries (ZMod p.val)) = 0 := CharP.cast_eq_zero _ p.val
      rw [this]
      exact Ideal.zero_mem _
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply]
      change frobenius (PowerSeries (ZMod p.val)) p.val (q (algebraMap S Dp[p] h)) ∈ _
      rw [frobenius_def, hq_h]
      exact Ideal.mem_span_singleton.mpr (dvd_pow_self _ p.property.ne_zero)
  refine ⟨fun x ↦ hker (frobDp p x - x ^ p.val) ?_⟩
  rw [map_sub, map_pow,
    show q x ^ p.val = φ₂ x from (frobenius_def (R := PowerSeries (ZMod p.val)) p.val (q x)).symm]
  change φ₁ x - φ₂ x = 0
  ext k
  rw [map_zero]
  obtain ⟨s, hs⟩ := sec7h1_dp_approx p x (k + 1)
  have hsub : φ₁ x - φ₂ x = φ₁ (x - algebraMap S Dp[p] s) - φ₂ (x - algebraMap S Dp[p] s) := by
    have hEq := RingHom.congr_fun hagree s
    simp only [RingHom.comp_apply] at hEq
    rw [map_sub, map_sub, hEq]
    ring
  have hmem₁ : φ₁ (x - algebraMap S Dp[p] s) ∈
      Ideal.span {(PowerSeries.X : PowerSeries (ZMod p.val)) ^ (k + 1)} := by
    rw [← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono hφ₁_le (k + 1) (by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ₁ hs)
  have hmem₂ : φ₂ (x - algebraMap S Dp[p] s) ∈
      Ideal.span {(PowerSeries.X : PowerSeries (ZMod p.val)) ^ (k + 1)} := by
    rw [← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono hφ₂_le (k + 1) (by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ₂ hs)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.sub_mem _ hmem₁ hmem₂)
  rw [hsub, hw, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hlt : ab.1 < k + 1 := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    omega
  rw [PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hlt), zero_mul]

private theorem sec7h1_verschiebung_injective (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] :
    Function.Injective (WittVector.verschiebung (p := p) (R := R)) := by
  intro a b hab
  ext n
  have := congrArg (fun w : WittVector p R ↦ w.coeff (n + 1)) hab
  simpa only [WittVector.verschiebung_coeff_succ] using this

private theorem sec7h1_isRegular_p_witt (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] [PerfectRing R p] : IsRegular ((p : ℕ) : WittVector p R) := by
  have hinj : Function.Injective (fun x : WittVector p R ↦ x * (p : WittVector p R)) := by
    intro a b hab
    have hvf : WittVector.verschiebung (WittVector.frobenius a) =
        WittVector.verschiebung (WittVector.frobenius b) := by
      rw [WittVector.verschiebung_frobenius, WittVector.verschiebung_frobenius]
      exact hab
    have hf : (WittVector.frobeniusEquiv p R) a = (WittVector.frobeniusEquiv p R) b := by
      simpa only [WittVector.frobeniusEquiv_apply] using sec7h1_verschiebung_injective p hvf
    exact (WittVector.frobeniusEquiv p R).injective hf
  exact ⟨fun a b hab ↦ hinj (by dsimp only; rw [mul_comm a, mul_comm b]; exact hab), hinj⟩

private theorem sec7h1_dvd_p_of_coeff_zero (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] [PerfectRing R p] {y : WittVector p R} (hy : y.coeff 0 = 0) :
    ((p : ℕ) : WittVector p R) ∣ y := by
  let z : WittVector p R := WittVector.mk p fun n ↦ y.coeff (n + 1)
  have hVz : WittVector.verschiebung z = y := by
    ext n
    cases n with
    | zero => rw [WittVector.verschiebung_coeff_zero, hy]
    | succ n => rw [WittVector.verschiebung_coeff_succ]
  let w : WittVector p R := (WittVector.frobeniusEquiv p R).symm z
  refine ⟨w, ?_⟩
  rw [mul_comm, ← WittVector.verschiebung_frobenius]
  have hfw : WittVector.frobenius w = z := by
    rw [← WittVector.frobeniusEquiv_apply]
    exact (WittVector.frobeniusEquiv p R).apply_symm_apply z
  rw [hfw, hVz]

private theorem sec7h1_isFrobeniusLift_witt (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] [PerfectRing R p] :
    TauCeti.DeltaRing.IsFrobeniusLift p (WittVector.frobeniusEquiv p R).toRingHom := by
  refine ⟨fun x ↦ sec7h1_dvd_p_of_coeff_zero p ?_⟩
  have h0 : WittVector.constantCoeff ((WittVector.frobeniusEquiv p R) x - x ^ p) = 0 := by
    rw [map_sub, map_pow]
    change ((WittVector.frobeniusEquiv p R) x).coeff 0 - (x.coeff 0) ^ p = 0
    rw [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP, sub_self]
  exact h0

end Sec7h1Delta

section Sec7h1PeriodEq

open scoped NormedField

private theorem sec7h1_periodMapDp_qInt (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    periodMapDp p C ε hε (algebraMap S Dp[p] (qInt p.val)) = periodXiTilde p C ε hε :=
  (period_scalars p C ε hε).2.2.1

private theorem sec7h1_isDomain_tilt (p : ℕ) [Fact p.Prime] (C : Type)
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fact ¬IsUnit ((p : ℕ) : valuationRing C)] : IsDomain (tilt(p, C)) := by
  have hv : (NormedField.valuation (K := C)).Integers (valuationRing C) :=
    Valuation.integer.integers (NormedField.valuation (K := C))
  exact PreTilt.isDomain C _ _ hv p

private theorem sec7h1_coeff_p_pow_mul_zero (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] : ∀ (k : ℕ) (w : WittVector p R),
      (((p : ℕ) : WittVector p R) ^ (k + 1) * w).coeff k = 0 := by
  intro k
  induction k with
  | zero =>
    intro w
    rw [pow_one, mul_comm]
    exact WittVector.mul_charP_coeff_zero w
  | succ k ih =>
    intro w
    have hrew : ((p : ℕ) : WittVector p R) ^ (k + 1 + 1) * w =
        WittVector.verschiebung (WittVector.frobenius (((p : ℕ) : WittVector p R) ^ (k + 1) * w)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_right_comm]
    rw [hrew, WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih w,
      zero_pow (Fact.out : p.Prime).ne_zero]

private theorem sec7h1_witt_mul_eq_zero (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] [PerfectRing R p] [IsDomain R] {a b : WittVector p R} (hab : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_contra h
  push Not at h
  obtain ⟨ha, hb⟩ := h
  have hex : ∀ x : WittVector p R, x ≠ 0 →
      ∃ (k : ℕ) (x' : WittVector p R), x = ((p : ℕ) : WittVector p R) ^ k * x' ∧ x'.coeff 0 ≠ 0 := by
    intro x hx
    have hex0 : ∃ n : ℕ, x.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (WittVector.ext fun n ↦ by rw [hall n, WittVector.zero_coeff])
    classical
    let k := Nat.find hex0
    have hlt : ∀ m < k, x.coeff m = 0 := fun m hm ↦ by
      by_contra hne
      exact Nat.find_min hex0 hm hne
    have hfac : ∀ j ≤ k, ∃ y : WittVector p R,
        x = ((p : ℕ) : WittVector p R) ^ j * y ∧ ∀ m, j + m < k → y.coeff m = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨x, by rw [pow_zero, one_mul], fun m hm ↦ hlt m (by simpa only [zero_add] using hm)⟩
      | succ j ih =>
        intro hj
        obtain ⟨y, hy_eq, hy_zero⟩ := ih (Nat.le_of_succ_le hj)
        have hy0 : y.coeff 0 = 0 := hy_zero 0 (by omega)
        obtain ⟨y', rfl⟩ := sec7h1_dvd_p_of_coeff_zero p hy0
        refine ⟨y', by rw [hy_eq, pow_succ, mul_assoc], fun m hm ↦ ?_⟩
        have h1 : (((p : ℕ) : WittVector p R) * y').coeff (m + 1) = 0 := hy_zero (m + 1) (by omega)
        rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_succ,
          WittVector.coeff_frobenius_charP] at h1
        exact eq_zero_of_pow_eq_zero h1
    obtain ⟨x', hx'_eq, _⟩ := hfac k le_rfl
    refine ⟨k, x', hx'_eq, fun hx'0 ↦ ?_⟩
    obtain ⟨x'', rfl⟩ := sec7h1_dvd_p_of_coeff_zero p hx'0
    have hxk : x.coeff k = 0 := by
      rw [hx'_eq, ← mul_assoc, ← pow_succ]
      exact sec7h1_coeff_p_pow_mul_zero p k x''
    exact Nat.find_spec hex0 hxk
  obtain ⟨ka, a', rfl, ha'⟩ := hex a ha
  obtain ⟨kb, b', rfl, hb'⟩ := hex b hb
  have hmul : ((p : ℕ) : WittVector p R) ^ (ka + kb) * (a' * b') = 0 := by
    calc
      ((p : ℕ) : WittVector p R) ^ (ka + kb) * (a' * b')
          = (((p : ℕ) : WittVector p R) ^ ka * a') * (((p : ℕ) : WittVector p R) ^ kb * b') := by
            rw [pow_add]; ring
      _ = 0 := hab
  have hreg := (sec7h1_isRegular_p_witt p (R := R)).pow (ka + kb)
  have hab' : a' * b' = 0 := hreg.left (by dsimp only; rw [hmul, mul_zero])
  have hc0 : a'.coeff 0 * b'.coeff 0 = 0 := by
    have := congrArg (WittVector.constantCoeff (p := p) (R := R)) hab'
    rw [map_mul, map_zero] at this
    exact this
  exact (mul_eq_zero.mp hc0).elim ha' hb'

private theorem sec7h1_periodXiTilde_eq_sum (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    periodXiTilde p C ε hε = ∑ j ∈ Finset.range p.val, WittVector.teichmuller p.val ε ^ j := by
  have : IsDomain (tilt(p.val, C)) := sec7h1_isDomain_tilt p.val C
  have hfrob_teich : (φinf(p.val, C)).symm (WittVector.teichmuller p.val ε) ^ p.val =
      WittVector.teichmuller p.val ε := by
    have h1 : (φinf(p.val, C)).symm (WittVector.teichmuller p.val ε) =
        WittVector.teichmuller p.val ((frobeniusEquiv (tilt(p.val, C)) p.val).symm ε) := by
      rw [RingEquiv.symm_apply_eq, WittVector.frobeniusEquiv_apply,
        WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
      simp only [frobenius_def, frobeniusEquiv_symm_pow_p]
    rw [h1, ← map_pow, frobeniusEquiv_symm_pow_p]
  have hgeom : (∑ j ∈ Finset.range p.val, (φinf(p.val, C)).symm (WittVector.teichmuller p.val ε) ^ j) *
      (φinf(p.val, C)).symm (mu p.val C ε) = mu p.val C ε := by
    rw [mu, map_sub, map_one, geom_sum_mul, hfrob_teich]
  have hxi : xi p.val C ε hε =
      ∑ j ∈ Finset.range p.val, (φinf(p.val, C)).symm (WittVector.teichmuller p.val ε) ^ j :=
    (Masullo.ADII.Scholze.exists_xi p.val C ε hε).unique
      (Masullo.ADII.Scholze.xi_spec p.val C ε hε) hgeom
  rw [periodXiTilde, hxi, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, RingEquiv.apply_symm_apply]

private theorem sec7h1_periodMapDp_X (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    periodMapDp p C ε hε (algebraMap S Dp[p] Polynomial.X) = WittVector.teichmuller p.val ε := by
  have : IsDomain (tilt(p.val, C)) := sec7h1_isDomain_tilt p.val C
  set x : Ainf(p.val, C) := periodMapDp p C ε hε (algebraMap S Dp[p] Polynomial.X)
  set u : Ainf(p.val, C) := WittVector.teichmuller p.val ε
  have hsum : ∑ j ∈ Finset.range p.val, x ^ j = ∑ j ∈ Finset.range p.val, u ^ j := by
    have hq := sec7h1_periodMapDp_qInt p C ε hε
    rw [Masullo.ADII.qInt_eq_sum, map_sum, map_sum, sec7h1_periodXiTilde_eq_sum p C ε hε] at hq
    refine Eq.trans ?_ hq
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_pow]
  set Q : Ainf(p.val, C) :=
    ∑ j ∈ Finset.range p.val, ∑ k ∈ Finset.range j, x ^ k * u ^ (j - 1 - k)
  have hprod : (x - u) * Q = 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : ℕ, (x - u) * (∑ k ∈ Finset.range j, x ^ k * u ^ (j - 1 - k)) = x ^ j - u ^ j := by
      intro j
      cases j with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
      | succ j =>
        have hsum_eq : ∑ k ∈ Finset.range (j + 1), x ^ k * u ^ (j + 1 - 1 - k) =
            ∑ k ∈ Finset.range (j + 1), x ^ k * u ^ (j - k) := by
          refine Finset.sum_congr rfl fun k _ ↦ rfl
        rw [hsum_eq]
        have hg' : (x - u) * ∑ k ∈ Finset.range (j + 1), x ^ k * u ^ (j - k) = x ^ (j + 1) - u ^ (j + 1) := by
          rw [mul_comm]
          exact geom_sum₂_mul x u (j + 1)
        exact hg'
    calc
      ∑ j ∈ Finset.range p.val, (x - u) * ∑ k ∈ Finset.range j, x ^ k * u ^ (j - 1 - k)
          = ∑ j ∈ Finset.range p.val, (x ^ j - u ^ j) := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (∑ j ∈ Finset.range p.val, x ^ j) - ∑ j ∈ Finset.range p.val, u ^ j :=
            Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum
  have hθx : WittVector.fontaineTheta (valuationRing C) p.val x = 1 := by
    have hsub_mem : ∀ a : ℕ, x - 1 ∈ Ideal.span {((p.val : ℕ) : Ainf(p.val, C)) ^ a, mu p.val C ε} := by
      intro a
      have hle := (periodMapDp_ideal_le p C ε hε a 1).1
      have hh : algebraMap S Dp[p] h ∈
          Ideal.span {((p.val : ℕ) : Dp[p]) ^ a, (algebraMap S Dp[p] h) ^ 1} := by
        rw [pow_one]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hmem := hle hh
      rw [Ideal.mem_comap] at hmem
      have hxh : periodMapDp p C ε hε (algebraMap S Dp[p] h) = x - 1 := by
        rw [Masullo.ADII.h, map_sub, map_one, map_sub, map_one]
      rw [hxh, pow_one] at hmem
      exact hmem
    have hθ_mem : ∀ a : ℕ, WittVector.fontaineTheta (valuationRing C) p.val (x - 1) ∈
        Ideal.span {((p.val : ℕ) : valuationRing C) ^ a} := by
      intro a
      have hmap : Ideal.map (WittVector.fontaineTheta (valuationRing C) p.val)
          (Ideal.span {((p.val : ℕ) : Ainf(p.val, C)) ^ a, mu p.val C ε}) ≤
          Ideal.span {((p.val : ℕ) : valuationRing C) ^ a} := by
        rw [Ideal.map_span, Set.image_pair, Ideal.span_le, Set.pair_subset_iff]
        refine ⟨?_, ?_⟩
        · rw [SetLike.mem_coe, map_pow, map_natCast]
          exact Ideal.subset_span (Set.mem_singleton _)
        · rw [SetLike.mem_coe, mu, map_sub (WittVector.fontaineTheta (valuationRing C) p.val),
            WittVector.fontaineTheta_teichmuller, map_one, hε.1, sub_self]
          exact Ideal.zero_mem _
      exact hmap (Ideal.mem_map_of_mem _ (hsub_mem a))
    have hle : ∀ a : ℕ,
        ‖((WittVector.fontaineTheta (valuationRing C) p.val (x - 1) : valuationRing C) : C)‖ ≤
          (p.val : ℝ)⁻¹ ^ a := by
      intro a
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hθ_mem a)
      have hnorm : ‖((WittVector.fontaineTheta (valuationRing C) p.val (x - 1) : valuationRing C) : C)‖ =
          ‖((p.val : ℕ) : C)‖ ^ a * ‖(c : C)‖ := by
        have := congrArg (fun r : valuationRing C ↦ ‖(r : C)‖) hc
        simpa only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, norm_mul, norm_pow]
          using this
      have hpnorm : ‖((p.val : ℕ) : C)‖ = (p.val : ℝ)⁻¹ := by
        rw [← map_natCast (algebraMap ℚ_[p.val] C), norm_algebraMap', Padic.norm_p]
      have hc1 : ‖(c : C)‖ ≤ 1 := c.2
      calc
        ‖((WittVector.fontaineTheta (valuationRing C) p.val (x - 1) : valuationRing C) : C)‖
            = (p.val : ℝ)⁻¹ ^ a * ‖(c : C)‖ := by rw [hnorm, hpnorm]
        _ ≤ (p.val : ℝ)⁻¹ ^ a * 1 := mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ = (p.val : ℝ)⁻¹ ^ a := mul_one _
    have hplt : (p.val : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr p.property.one_lt)
    have hzero : ‖((WittVector.fontaineTheta (valuationRing C) p.val (x - 1) : valuationRing C) : C)‖ ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hplt)
        (Filter.Eventually.of_forall hle)
    have h0 : WittVector.fontaineTheta (valuationRing C) p.val (x - 1) = 0 :=
      Subtype.ext (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
    rw [map_sub (WittVector.fontaineTheta (valuationRing C) p.val), map_one] at h0
    exact sub_eq_zero.mp h0
  have hθu : WittVector.fontaineTheta (valuationRing C) p.val u = 1 := by
    rw [WittVector.fontaineTheta_teichmuller, hε.1]
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hθQ := congrArg (WittVector.fontaineTheta (valuationRing C) p.val) hQ0
    rw [map_zero] at hθQ
    have hval : WittVector.fontaineTheta (valuationRing C) p.val Q =
        ((∑ j ∈ Finset.range p.val, j : ℕ) : valuationRing C) := by
      simp only [Q, map_sum, map_mul, map_pow, hθx, hθu, one_pow, mul_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_sum]
    rw [hval] at hθQ
    have hpos : 0 < ∑ j ∈ Finset.range p.val, j := by
      have h1 : 1 ∈ Finset.range p.val := Finset.mem_range.mpr p.property.one_lt
      exact lt_of_lt_of_le Nat.zero_lt_one (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) h1)
    have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] C).injective
    have hC0 : (((∑ j ∈ Finset.range p.val, j : ℕ) : ℕ) : C) = 0 := by
      have := congrArg (fun r : valuationRing C ↦ (r : C)) hθQ
      simpa only [Subring.coe_natCast, ZeroMemClass.coe_zero] using this
    exact (Nat.cast_ne_zero.mpr hpos.ne') hC0
  exact sub_eq_zero.mp ((sec7h1_witt_mul_eq_zero p.val hprod).resolve_right hQne)

private theorem sec7h1_frobEquiv_symm_iterate_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] [PerfectRing R p] (a : R) :
    ∀ n : ℕ, (((frobeniusEquiv R p).symm)^[n] a) ^ (p ^ n) = a := by
  intro n
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]

private theorem sec7h1_coeff_frobEquiv_symm_iterate {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit ((p : ℕ) : O)] (a : PreTilt O p) :
    ∀ n : ℕ, PreTilt.coeff 0 (((frobeniusEquiv (PreTilt O p) p).symm)^[n] a) =
      PreTilt.coeff n a := by
  intro n
  induction n generalizing a with
  | zero => rw [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, PreTilt.coeff_frobeniusEquiv_symm]

private theorem sec7h1_untilt_eq_zero (p : ℕ) [Fact p.Prime] (C : Type)
    [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
    {a : tilt(p, C)} (ha : PreTilt.untilt a = 0) : a = 0 := by
  refine Perfection.ext fun n ↦ ?_
  change PreTilt.coeff n a = PreTilt.coeff n 0
  rw [map_zero, ← sec7h1_coeff_frobEquiv_symm_iterate p a n]
  set b : tilt(p, C) := ((frobeniusEquiv (tilt(p, C)) p).symm)^[n] a
  have hpow : (PreTilt.untilt b) ^ (p ^ n) = 0 := by
    rw [← map_pow, sec7h1_frobEquiv_symm_iterate_pow p a n, ha]
  have hb0 : PreTilt.untilt b = 0 := eq_zero_of_pow_eq_zero hpow
  have hmk : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : valuationRing C)}) (PreTilt.untilt b) =
      PreTilt.coeff 0 b :=
    Perfection.mk_teichmuller (I := Ideal.span {((p : ℕ) : valuationRing C)}) b
  rw [← hmk, hb0, map_zero]

private theorem sec7h1_norm_untilt_eps_sub_one_lt_one (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    ‖((PreTilt.untilt (ε - 1) : valuationRing C) : C)‖ < 1 := by
  have hc0 : (WittVector.teichmuller p.val (ε - 1) - mu p.val C ε).coeff 0 = 0 := by
    change WittVector.constantCoeff (WittVector.teichmuller p.val (ε - 1) -
      (WittVector.teichmuller p.val ε - 1)) = 0
    rw [map_sub WittVector.constantCoeff, map_sub WittVector.constantCoeff, map_one]
    change (WittVector.teichmuller p.val (ε - 1)).coeff 0 -
      ((WittVector.teichmuller p.val ε).coeff 0 - 1) = 0
    rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self]
  obtain ⟨w, hw⟩ := sec7h1_dvd_p_of_coeff_zero p.val hc0
  have hθ := congrArg (WittVector.fontaineTheta (valuationRing C) p.val) hw
  rw [map_sub (WittVector.fontaineTheta (valuationRing C) p.val),
    WittVector.fontaineTheta_teichmuller, mu,
    map_sub (WittVector.fontaineTheta (valuationRing C) p.val),
    WittVector.fontaineTheta_teichmuller, map_one, hε.1, sub_self, sub_zero,
    map_mul, map_natCast] at hθ
  have hnorm : ‖((PreTilt.untilt (ε - 1) : valuationRing C) : C)‖ =
      ‖((p.val : ℕ) : C)‖ * ‖(WittVector.fontaineTheta (valuationRing C) p.val w : C)‖ := by
    have := congrArg (fun x : valuationRing C ↦ ‖(x : C)‖) hθ
    simpa only [Subring.coe_mul, Subring.coe_natCast, norm_mul] using this
  have hpnorm : ‖((p.val : ℕ) : C)‖ = (p.val : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p.val] C), norm_algebraMap', Padic.norm_p]
  have hw1 : ‖(WittVector.fontaineTheta (valuationRing C) p.val w : C)‖ ≤ 1 :=
    (WittVector.fontaineTheta (valuationRing C) p.val w).2
  have hplt : (p.val : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr p.property.one_lt)
  calc
    ‖((PreTilt.untilt (ε - 1) : valuationRing C) : C)‖
        = (p.val : ℝ)⁻¹ * ‖(WittVector.fontaineTheta (valuationRing C) p.val w : C)‖ := by
          rw [hnorm, hpnorm]
    _ ≤ (p.val : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
    _ < 1 := by rw [mul_one]; exact hplt

private theorem sec7h1_tilt_sep (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    {a : tilt(p.val, C)} (ha : ∀ n : ℕ, (ε - 1) ^ n ∣ a) : a = 0 := by
  have hlt := sec7h1_norm_untilt_eps_sub_one_lt_one p C ε hε
  have hle : ∀ n : ℕ, ‖((PreTilt.untilt a : valuationRing C) : C)‖ ≤
      ‖((PreTilt.untilt (ε - 1) : valuationRing C) : C)‖ ^ n := by
    intro n
    obtain ⟨b, hb⟩ := ha n
    have hu : PreTilt.untilt a = PreTilt.untilt (ε - 1) ^ n * PreTilt.untilt b := by
      rw [hb, map_mul, map_pow]
    have hnorm : ‖((PreTilt.untilt a : valuationRing C) : C)‖ =
        ‖((PreTilt.untilt (ε - 1) : valuationRing C) : C)‖ ^ n *
          ‖((PreTilt.untilt b : valuationRing C) : C)‖ := by
      have := congrArg (fun x : valuationRing C ↦ ‖(x : C)‖) hu
      simpa only [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow] using this
    have hb1 : ‖((PreTilt.untilt b : valuationRing C) : C)‖ ≤ 1 := (PreTilt.untilt b).2
    calc
      ‖((PreTilt.untilt a : valuationRing C) : C)‖
          = ‖((PreTilt.untilt (ε - 1) : valuationRing C) : C)‖ ^ n *
              ‖((PreTilt.untilt b : valuationRing C) : C)‖ := hnorm
      _ ≤ ‖((PreTilt.untilt (ε - 1) : valuationRing C) : C)‖ ^ n * 1 :=
        mul_le_mul_of_nonneg_left hb1 (pow_nonneg (norm_nonneg _) _)
      _ = ‖((PreTilt.untilt (ε - 1) : valuationRing C) : C)‖ ^ n := mul_one _
  have hzero : ‖((PreTilt.untilt a : valuationRing C) : C)‖ ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt)
      (Filter.Eventually.of_forall hle)
  have hnorm0 : ‖((PreTilt.untilt a : valuationRing C) : C)‖ = 0 := le_antisymm hzero (norm_nonneg _)
  exact sec7h1_untilt_eq_zero p.val C (Subtype.ext (norm_eq_zero.mp hnorm0))

private theorem sec7h1_eps_sub_one_ne_zero (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) : ε - 1 ≠ 0 := by
  intro h0
  have heq : ε = 1 := sub_eq_zero.mp h0
  exact hε.2 (by rw [heq, map_one, map_one])

private theorem sec7h1_span_pair_pow_succ {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    Ideal.span {a, b} ^ (n + 1) =
      Ideal.span {a} * Ideal.span {a, b} ^ n ⊔ Ideal.span {b ^ (n + 1)} := by
  set I : Ideal R := Ideal.span {a, b}
  have hI : I = Ideal.span {a} + Ideal.span {b} := by
    rw [Ideal.add_eq_sup, ← Ideal.span_insert]
  induction n with
  | zero =>
    rw [pow_one, pow_zero, mul_one, pow_one, hI, Ideal.add_eq_sup]
  | succ n ih =>
    have hmul : I ^ (n + 2) = (Ideal.span {a} + Ideal.span {b}) *
        (Ideal.span {a} * I ^ n + Ideal.span {b ^ (n + 1)}) := by
      rw [pow_succ', ih, ← Ideal.add_eq_sup, ← hI]
    have h1 : Ideal.span {a} * (Ideal.span {a} * I ^ n) +
        Ideal.span {a} * Ideal.span {b ^ (n + 1)} = Ideal.span {a} * I ^ (n + 1) := by
      rw [← mul_add, Ideal.add_eq_sup, ← ih]
    have h2 : Ideal.span {b} * (Ideal.span {a} * I ^ n) ≤ Ideal.span {a} * I ^ (n + 1) := by
      rw [mul_left_comm, pow_succ']
      exact Ideal.mul_mono_right (Ideal.mul_mono_left
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))))
    have h3 : Ideal.span {b} * Ideal.span {b ^ (n + 1)} = Ideal.span {b ^ (n + 2)} := by
      rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ']
    rw [hmul, add_mul, mul_add, mul_add, h1, h3, Ideal.add_eq_sup, Ideal.add_eq_sup]
    exact le_antisymm
      (sup_le le_sup_left (sup_le (h2.trans le_sup_left) le_sup_right))
      (sup_le le_sup_left (le_sup_right.trans le_sup_right))

private theorem sec7h1_ainf_ph_separated (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    {z : Ainf(p.val, C)}
    (hz : ∀ n : ℕ, z ∈ Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} ^ n) :
    z = 0 := by
  have : IsDomain (tilt(p.val, C)) := sec7h1_isDomain_tilt p.val C
  have hstep : ∀ y : Ainf(p.val, C),
      (∀ n : ℕ, y ∈ Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} ^ n) →
      ∃ w : Ainf(p.val, C), y = ((p.val : ℕ) : Ainf(p.val, C)) * w ∧
        ∀ m : ℕ, w ∈ Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} ^ m := by
    intro y hy
    have hc_le : Ideal.map (WittVector.constantCoeff (p := p.val) (R := tilt(p.val, C)))
        (Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε}) ≤ Ideal.span {ε - 1} := by
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.pair_subset_iff]
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast, CharP.cast_eq_zero]
        exact Ideal.zero_mem _
      · rw [SetLike.mem_coe, Ideal.mem_comap, mu, map_sub, map_one]
        change (WittVector.teichmuller p.val ε).coeff 0 - 1 ∈ Ideal.span {ε - 1}
        rw [WittVector.teichmuller_coeff_zero]
        exact Ideal.subset_span (Set.mem_singleton _)
    have hy0 : y.coeff 0 = 0 := by
      refine sec7h1_tilt_sep p C ε hε fun n ↦ ?_
      have hmem : WittVector.constantCoeff y ∈ Ideal.span {(ε - 1) ^ n} := by
        rw [← Ideal.span_singleton_pow]
        exact Ideal.pow_right_mono hc_le n (by
          rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hy n))
      exact Ideal.mem_span_singleton.mp hmem
    obtain ⟨w, hw⟩ := sec7h1_dvd_p_of_coeff_zero p.val hy0
    refine ⟨w, hw, fun m ↦ ?_⟩
    have hm := hy (m + 1)
    rw [sec7h1_span_pair_pow_succ] at hm
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hm
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} ^ m,
        ((p.val : ℕ) : Ainf(p.val, C)) * a = u := by
      rw [Ideal.mem_span_singleton_mul] at hu
      exact hu
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
    have heq : ((p.val : ℕ) : Ainf(p.val, C)) * w =
        ((p.val : ℕ) : Ainf(p.val, C)) * a + mu p.val C ε ^ (m + 1) * b := hw.symm.trans huv.symm
    have hconst := congrArg (WittVector.constantCoeff (p := p.val) (R := tilt(p.val, C))) heq
    rw [map_mul, map_add, map_mul, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_mul,
      zero_mul, zero_add] at hconst
    have hμ0 : WittVector.constantCoeff (mu p.val C ε) = ε - 1 := by
      rw [mu, map_sub, map_one]
      change (WittVector.teichmuller p.val ε).coeff 0 - 1 = ε - 1
      rw [WittVector.teichmuller_coeff_zero]
    rw [hμ0] at hconst
    have hb0 : b.coeff 0 = 0 :=
      (mul_eq_zero.mp hconst.symm).resolve_left
        (pow_ne_zero (m + 1) (sec7h1_eps_sub_one_ne_zero p C ε hε))
    obtain ⟨b', rfl⟩ := sec7h1_dvd_p_of_coeff_zero p.val hb0
    have hreg := sec7h1_isRegular_p_witt p.val (R := tilt(p.val, C))
    have hw_eq : w = a + mu p.val C ε ^ (m + 1) * b' := hreg.left (by
      dsimp only
      rw [heq]
      ring)
    rw [hw_eq]
    refine Ideal.add_mem _ ha (Ideal.mul_mem_right _ _ ?_)
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) m)
  have hpow : ∀ k : ℕ, ∃ w : Ainf(p.val, C),
      z = ((p.val : ℕ) : Ainf(p.val, C)) ^ k * w ∧
      ∀ m : ℕ, w ∈ Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} ^ m := by
    intro k
    induction k with
    | zero => exact ⟨z, by rw [pow_zero, one_mul], hz⟩
    | succ k ih =>
      obtain ⟨w, rfl, hw⟩ := ih
      obtain ⟨w', rfl, hw'⟩ := hstep w hw
      exact ⟨w', by rw [pow_succ, mul_assoc], hw'⟩
  ext k
  rw [WittVector.zero_coeff]
  obtain ⟨w, hw, _⟩ := hpow (k + 1)
  rw [hw]
  exact sec7h1_coeff_p_pow_mul_zero p.val k w

private theorem sec7h1_periodMapDp_frob (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (x : Dp[p]) :
    periodMapDp p C ε hε (frobDp p x) = φinf(p.val, C) (periodMapDp p C ε hε x) := by
  let ψ₁ : Dp[p] →+* Ainf(p.val, C) := (periodMapDp p C ε hε).comp (frobDp p)
  let ψ₂ : Dp[p] →+* Ainf(p.val, C) := (φinf(p.val, C)).toRingHom.comp (periodMapDp p C ε hε)
  have hagree : ψ₁.comp (algebraMap S Dp[p]) = ψ₂.comp (algebraMap S Dp[p]) := by
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    simp only [ψ₁, ψ₂, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      frobDp_algebraMap, Polynomial.expand_X, map_pow, sec7h1_periodMapDp_X]
    rw [WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, map_pow]
  have hmap_ph : Ideal.map (algebraMap S Dp[p]) (phIdeal p S) =
      Ideal.span {(p.val : Dp[p]), algebraMap S Dp[p] h} := by
    change Ideal.map (algebraMap S Dp[p]) (Ideal.span {(p.val : S), algebraMap S S h}) = _
    rw [Ideal.map_span, Set.image_pair, map_natCast]
    rfl
  have hfrob_le : Ideal.map (frobDp p) (Ideal.span {(p.val : Dp[p]), algebraMap S Dp[p] h}) ≤
      Ideal.span {(p.val : Dp[p]), algebraMap S Dp[p] h} := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.pair_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, Ideal.mem_comap, frobDp_h]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hφ_le : Ideal.map (φinf(p.val, C)).toRingHom
      (Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε}) ≤
      Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.pair_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        mu, map_sub, map_one, WittVector.frobeniusEquiv_apply,
        WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]
      have hdvd : mu p.val C ε ∣ WittVector.teichmuller p.val ε ^ p.val - 1 := by
        simpa only [mu, one_pow] using sub_dvd_pow_sub_pow (WittVector.teichmuller p.val ε) 1 p.val
      exact Ideal.mem_of_dvd _ hdvd (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hsub0 : ψ₁ x - ψ₂ x = 0 := by
    refine sec7h1_ainf_ph_separated p C ε hε fun n ↦ ?_
    obtain ⟨s, hs⟩ := sec7h1_dp_approx p x n
    rw [hmap_ph] at hs
    have hsub : ψ₁ x - ψ₂ x = ψ₁ (x - algebraMap S Dp[p] s) - ψ₂ (x - algebraMap S Dp[p] s) := by
      have hEq := RingHom.congr_fun hagree s
      simp only [RingHom.comp_apply] at hEq
      rw [map_sub, map_sub, hEq]
      ring
    rw [hsub]
    refine Ideal.sub_mem _ ?_ ?_
    · have h1 : frobDp p (x - algebraMap S Dp[p] s) ∈
          Ideal.span {(p.val : Dp[p]), algebraMap S Dp[p] h} ^ n :=
        Ideal.pow_right_mono hfrob_le n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hs)
      exact (periodMapDp_spec p C ε hε).2 n (Ideal.mem_map_of_mem _ h1)
    · have h2 : periodMapDp p C ε hε (x - algebraMap S Dp[p] s) ∈
          Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), mu p.val C ε} ^ n :=
        (periodMapDp_spec p C ε hε).2 n (Ideal.mem_map_of_mem _ hs)
      exact Ideal.pow_right_mono hφ_le n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h2)
  exact sub_eq_zero.mp hsub0

end Sec7h1PeriodEq

section PeriodGraphs

/-- Paper: Complete Definition A.6.1.3 and §A.7.6.1, p. 563. The unique `δ`-ring structure on `D_p` whose
Frobenius lift is `φ = frobDp p`. -/
theorem exists_deltaRingDp (p : Nat.Primes) :
    ∃! δ : TauCeti.DeltaRing p.val Dp[p],
      ∀ x : Dp[p], frobDp p x = x ^ p.val + (p.val : Dp[p]) * δ.delta x := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hreg := sec7h1_isRegular_p_dp p
  have hlift := sec7h1_isFrobeniusLift_frobDp p
  refine ⟨TauCeti.DeltaRing.ofFrobeniusLift hreg (frobDp p) hlift, fun x ↦ ?_, fun δ hδ ↦ ?_⟩
  · have h := TauCeti.DeltaRing.natCast_mul_delta_ofFrobeniusLift hreg (frobDp p) hlift x
    exact eq_add_of_sub_eq' h.symm
  · refine TauCeti.DeltaRing.ext (funext fun x ↦ hreg.left ?_)
    have h1 := hδ x
    have h2 := TauCeti.DeltaRing.natCast_mul_delta_ofFrobeniusLift hreg (frobDp p) hlift x
    change (p.val : Dp[p]) * δ.delta x =
      (p.val : Dp[p]) * (TauCeti.DeltaRing.ofFrobeniusLift hreg (frobDp p) hlift).delta x
    rw [h2]
    exact eq_sub_of_add_eq' h1.symm

/-- Paper: Complete Definition A.6.1.3 and §A.7.6.1, p. 563. The `δ`-ring structure on `D_p`. -/
@[instance_reducible] def deltaRingDp (p : Nat.Primes) : TauCeti.DeltaRing p.val Dp[p] :=
  (exists_deltaRingDp p).exists.choose

/-- Paper: Complete Definition A.6.1.3 and §A.7.6.1, p. 563. Characterizing lemma for `deltaRingDp`. -/
theorem deltaRingDp_spec (p : Nat.Primes) (x : Dp[p]) :
    frobDp p x = x ^ p.val + (p.val : Dp[p]) * (deltaRingDp p).delta x :=
  (exists_deltaRingDp p).exists.choose_spec x

/-- Paper: Complete §A.7.6.1. The unique `δ`-ring structure on `A_inf = W(𝒪^♭)` whose Frobenius lift
is the Witt vector Frobenius `φ`. -/
theorem exists_deltaRingAinf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    ∃! δ : TauCeti.DeltaRing p.val (Ainf(p.val, C)),
      ∀ x : Ainf(p.val, C),
        φinf(p.val, C) x = x ^ p.val + ((p.val : ℕ) : Ainf(p.val, C)) * δ.delta x := by
  have hreg := sec7h1_isRegular_p_witt p.val (R := tilt(p.val, C))
  have hlift := sec7h1_isFrobeniusLift_witt p.val (R := tilt(p.val, C))
  refine ⟨TauCeti.DeltaRing.ofFrobeniusLift hreg (φinf(p.val, C)).toRingHom hlift,
    fun x ↦ ?_, fun δ hδ ↦ ?_⟩
  · have h := TauCeti.DeltaRing.natCast_mul_delta_ofFrobeniusLift hreg
      (φinf(p.val, C)).toRingHom hlift x
    exact eq_add_of_sub_eq' h.symm
  · refine TauCeti.DeltaRing.ext (funext fun x ↦ hreg.left ?_)
    have h1 := hδ x
    have h2 := TauCeti.DeltaRing.natCast_mul_delta_ofFrobeniusLift hreg
      (φinf(p.val, C)).toRingHom hlift x
    change ((p.val : ℕ) : Ainf(p.val, C)) * δ.delta x =
      ((p.val : ℕ) : Ainf(p.val, C)) * (TauCeti.DeltaRing.ofFrobeniusLift hreg
        (φinf(p.val, C)).toRingHom hlift).delta x
    rw [h2]
    exact eq_sub_of_add_eq' h1.symm

/-- Paper: Complete §A.7.6.1. The `δ`-ring structure on `A_inf = W(𝒪^♭)`. -/
@[instance_reducible] def deltaRingAinf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    TauCeti.DeltaRing p.val (Ainf(p.val, C)) :=
  (exists_deltaRingAinf p C).exists.choose

/-- Paper: Complete §A.7.6.1. Characterizing lemma for `deltaRingAinf`. -/
theorem deltaRingAinf_spec (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (x : Ainf(p.val, C)) :
    φinf(p.val, C) x = x ^ p.val + ((p.val : ℕ) : Ainf(p.val, C)) * (deltaRingAinf p C).delta x :=
  (exists_deltaRingAinf p C).exists.choose_spec x

/-- Paper: Complete proof of Lemma A.7.6.3, p. 592, display (ADI 7.6.6). The map `α = f : D_p → A_inf` is a
`δ`-ring homomorphism, so extending any complete `δ`-ring graph relation along a `δ`-map `β`
extending `α` carries `δᵏ(d u_{j,0} − φ(f_j))` to `δᵏ(ξ̃ β(u_{j,0}) − φ(β(f_j)))` for every
`k ≥ 0`. -/
theorem period_graphs_eq (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    letI : TauCeti.DeltaRing p.val Dp[p] := deltaRingDp p
    letI : TauCeti.DeltaRing p.val (Ainf(p.val, C)) := deltaRingAinf p C
    TauCeti.DeltaRing.IsDeltaMap p.val (periodMapDp p C ε hε) ∧
    ∀ {T T' : Type} [CommRing T] [CommRing T'] [TauCeti.DeltaRing p.val T]
      [TauCeti.DeltaRing p.val T'] [Algebra Dp[p] T] [Algebra (Ainf(p.val, C)) T']
      (β : T →+* T') (u f : T) (k : ℕ),
      TauCeti.DeltaRing.IsDeltaMap p.val β →
      (∀ z : Dp[p], β (algebraMap Dp[p] T z) =
        algebraMap (Ainf(p.val, C)) T' (periodMapDp p C ε hε z)) →
      β ((TauCeti.DeltaRing.delta p.val)^[k]
          (algebraMap Dp[p] T (algebraMap S Dp[p] (qInt p.val)) * u -
            TauCeti.DeltaRing.frobenius p.val T f)) =
        (TauCeti.DeltaRing.delta p.val)^[k]
          (algebraMap (Ainf(p.val, C)) T' (periodXiTilde p C ε hε) * β u -
            TauCeti.DeltaRing.frobenius p.val T' (β f)) := by
  let : TauCeti.DeltaRing p.val Dp[p] := deltaRingDp p
  let : TauCeti.DeltaRing p.val (Ainf(p.val, C)) := deltaRingAinf p C
  refine ⟨⟨fun x ↦ ?_⟩, ?_⟩
  · refine (sec7h1_isRegular_p_witt p.val (R := tilt(p.val, C))).left ?_
    change ((p.val : ℕ) : Ainf(p.val, C)) * periodMapDp p C ε hε ((deltaRingDp p).delta x) =
      ((p.val : ℕ) : Ainf(p.val, C)) * (deltaRingAinf p C).delta (periodMapDp p C ε hε x)
    have h1 := congrArg (periodMapDp p C ε hε) (deltaRingDp_spec p x)
    have h2 := deltaRingAinf_spec p C (periodMapDp p C ε hε x)
    rw [map_add, map_pow, map_mul, map_natCast, sec7h1_periodMapDp_frob p C ε hε x] at h1
    exact add_left_cancel (h1.symm.trans h2)
  · intro T T' _ _ _ _ _ _ β u f k hβ hβ_ext
    have hiter : ∀ (n : ℕ) (y : T),
        β ((TauCeti.DeltaRing.delta p.val)^[n] y) =
          (TauCeti.DeltaRing.delta p.val)^[n] (β y) := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ n ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hβ.map_delta, ih]
    rw [hiter k, map_sub, map_mul, hβ_ext, sec7h1_periodMapDp_qInt p C ε hε, hβ.map_frobenius]

/-- Paper: Complete Lemma A.7.6.3, p. 592, `lem:i7-period-graphs`, display (ADI 7.6.7), TeX 7562–7604. For
`α = f : D_p → A_inf`, after derived `(p, ξ)`-completed scalar extension, the comparison (6.1.7)
on a constant family is computed on presentations with étale coordinates (`𝒫`) by a functorial
primewise graph complex `J : 𝒫 ⥤ Ch≥0(D_p)` (agreeing with `completeComplex` and `primeMap` at
every precision `m`) whose completed extension `G ≃ extA ∘ J` naturally computes both
`K_p ⊗̂^L_{D_p, α} A` (`eK`) and `Δ_{𝔛_p^{(1)}/D_p} ⊗̂^L_{D_p, α} A` (`eΔ`), commuting with inclusions
of graph factors and changes of étale coordinates (arrows of `𝒫`). The two isomorphisms of (A.6.1.9)
are given: `e₁ : (𝒦)^{∧,L}_p ≃ qΩ` with the properties of `primeNat` (`he₁`, `hn₁`) and
`e₂ : qΩ ≃ Δ` with the property of `prismSquares` (`hn₂`), for a selected system. The graph computes
the extension of this very comparison: `eK⁻¹ ≫ eΔ = extA(e₁ ≫ e₂)` on global sections.
Deviation: `eK` itself is required to be natural in `𝒫`, but its identification with the last-object
map of Lemma A.6.1.6 through the strings of `Selected` is not stated. Joint non-vacuity of the
hypotheses is part of `periodPart1Witness`. -/
theorem period_graphs (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    (Lp : DPCompletion p) (LA : PeriodCompletion p C ε hε)
    (D : Action) (sys : QSystem p) (_hsel : Selected p sys)
    (e₁ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
      (V : (EtaleSite.thickening f 0).Etale),
      Lp.F.obj (DerivedCategory.Q.obj (sectionsCx (D.M f hf).I V)) ≅
        DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.B f hf).I).obj (op V)))
    (_he₁ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      primeRoof p Lp (D.M f hf) (sys.B f hf) (e₁ f hf))
    (_hn₁ : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
      {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f)
      (hg : Smooth g) (W : (EtaleSite.thickening g 0).Etale)
      (V : (EtaleSite.thickening f 0).Etale) (t : V.left ⟶ W.left)
      (ht : t ≫ W.hom = V.hom ≫ specialMap a ha),
      Lp.F.map (DerivedCategory.Q.map (D.θ a ha hf hg W V t ht)) ≫ (e₁ f hf V).hom =
        (e₁ g hg W).hom ≫ DerivedCategory.Q.map (sys.u a ha hf hg W V t ht))
    (e₂ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
      (V : (EtaleSite.thickening f 0).Etale),
      DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.B f hf).I).obj (op V)) ≅
        DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.Δ f hf).J).obj (op V)))
    (_hn₂ : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
      {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f)
      (hg : Smooth g) (W : (EtaleSite.thickening g 0).Etale)
      (V : (EtaleSite.thickening f 0).Etale) (t : V.left ⟶ W.left)
      (ht : t ≫ W.hom = V.hom ≫ specialMap a ha),
      DerivedCategory.Q.map (sys.u a ha hf hg W V t ht) ≫ (e₂ f hf V).hom =
        (e₂ g hg W).hom ≫ DerivedCategory.Q.map (sys.v a ha hf hg W V t ht)) :
    let α := periodMapDp p C ε hε
    let extA := completedExt p C LA α
    ∃ (J : 𝒫 ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℕ)
      (G : 𝒫 ⥤ DerivedCategory (ModuleCat.{0} (Ainf(p.val, C)))),
      (let U := (ModuleCat.restrictScalars.{0} (algebraMap S Dp[p])).mapHomologicalComplex (.up ℕ)
       ∃ e : ∀ P : 𝒫, U.obj (J.obj P) ≅ completeComplex p (P.obj.idealAt p),
         ∀ {P P' : 𝒫} (v : P ⟶ P') (m : ℕ),
           U.map (J.map v) ≫ (e P').hom ≫ toHPrecComplex p _ m =
             (e P).hom ≫ toHPrecComplex p _ m ≫ primeMap p m v.hom) ∧
      Nonempty (J ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q ⋙ extA ≅ G) ∧
      ∃ (eK : ∀ P : 𝒫,
          G.obj P ≅ extA.obj (periodCompletedComplex p Lp
            (D.M (constMap P.obj.R.ring) (constMap_smooth P.obj.R.ring P.obj.R.smooth))))
        (eΔ : ∀ P : 𝒫,
          G.obj P ≅ extA.obj (DerivedCategory.Q.obj
            ((secFunctor Dp[p] (sys.Δ (constMap P.obj.R.ring)
              (constMap_smooth P.obj.R.ring P.obj.R.smooth)).J).obj (op (topEtale _))))),
        (∀ {P P' : 𝒫} (u : P ⟶ P'),
          G.map u ≫ (eK P').hom = (eK P).hom ≫
            extA.map (Lp.F.map (DerivedCategory.Q.map
              (pb D (Spec.map (constHom u.hom.base)) (constHom_over u.hom.base)
                (constMap_smooth P'.obj.R.ring P'.obj.R.smooth)
                (constMap_smooth P.obj.R.ring P.obj.R.smooth))))) ∧
        (∀ {P P' : 𝒫} (u : P ⟶ P'),
          G.map u ≫ (eΔ P').hom = (eΔ P).hom ≫
            extA.map (DerivedCategory.Q.map
              (sys.v (Spec.map (constHom u.hom.base)) (constHom_over u.hom.base)
                (constMap_smooth P'.obj.R.ring P'.obj.R.smooth)
                (constMap_smooth P.obj.R.ring P.obj.R.smooth)
                (topEtale _) (topEtale _)
                (specialMap _ (constHom_over u.hom.base))
                ((Category.comp_id _).trans (Category.id_comp _).symm)))) ∧
        ∀ P : 𝒫, (eK P).inv ≫ (eΔ P).hom =
          extA.map ((e₁ (constMap P.obj.R.ring)
              (constMap_smooth P.obj.R.ring P.obj.R.smooth) (topEtale _)).hom ≫
            (e₂ (constMap P.obj.R.ring)
              (constMap_smooth P.obj.R.ring P.obj.R.smooth) (topEtale _)).hom) := by
  sorry

/-- Paper: Complete Example A.7.6.4, p. 592 ("A polynomial chart over the period ring"), TeX 7606–7619.
On a polynomial chart `ℤ[T₁, …, T_d]`, `[ε]` is a unit of `A_inf` with `[a]_{[ε]} · μ = [ε]ᵃ − 1`
for all `a : ℤ`; the commuting `A_inf`-linear Jackson operators `Dᵢ` on
`(A_inf[T₁, …, T_d])^∧_{(p, ξ)}` send `Tᵃ` to `[aᵢ]_{[ε]} T^{a − eᵢ}` for `aᵢ > 0` and `0` for
`aᵢ = 0`, and assemble via the ordered exterior differential into a complex `J` representing
`K_p ⊗̂^L_{D_p, f} A_inf`. -/
theorem period_polynomial_chart (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (d : ℕ) :
    (∃ u : (Ainf(p.val, C))ˣ, (u : Ainf(p.val, C)) = periodU p C ε ∧
      ∀ a : ℤ, qIntOp a u * mu p.val C ε = (u ^ a : (Ainf(p.val, C))ˣ) - 1) ∧
    (let A := Ainf(p.val, C)
     let I : Ideal (MvPolynomial (Fin d) A) :=
       Ideal.span {((p.val : ℕ) : MvPolynomial (Fin d) A), MvPolynomial.C (xi p.val C ε hε)}
     let APoly := AdicCompletion I (MvPolynomial (Fin d) A)
     let ofPoly : MvPolynomial (Fin d) A →+* APoly := algebraMap (MvPolynomial (Fin d) A) APoly
     let _ : Algebra A APoly := (ofPoly.comp MvPolynomial.C).toAlgebra
     ∃ D : Fin d → APoly →ₗ[A] APoly,
       (∀ i j x, D i (D j x) = D j (D i x)) ∧
       (∀ (i : Fin d) (a : Fin d →₀ ℕ),
         D i (ofPoly (MvPolynomial.monomial a 1)) =
           if 0 < a i then
             (∑ k ∈ Finset.range (a i), periodU p C ε ^ k) •
               ofPoly (MvPolynomial.monomial (a - Finsupp.single i 1) 1)
           else 0) ∧
       ∃ (J : CochainComplex (ModuleCat.{0} A) ℕ)
         (e : ∀ n : ℕ, J.X n ≃ₗ[A] ((Fin n ↪o Fin d) → APoly)),
         (∀ (n : ℕ) (x : J.X n) (I : Fin (n + 1) ↪o Fin d),
           e (n + 1) ((J.d n (n + 1)).hom x) I =
             ∑ j : Fin (n + 1), ((-1 : ℤ) ^ j.val) •
               D (I j) (e n x (j.succAboveOrderEmb.trans I))) ∧
         ∀ (Lp : DPCompletion p) (LA : PeriodCompletion p C ε hε)
           (M : GlobalModel (constMap (CommRingCat.of (MvPolynomial (Fin d) ℤ)))),
           Nonempty (DerivedCategory.Q.obj (J.extend ComplexShape.embeddingUpNat) ≅
             (completedExt p C LA (periodMapDp p C ε hε)).obj (periodCompletedComplex p Lp M))) := by
  sorry

end PeriodGraphs

end Masullo.ADI.Scholze
