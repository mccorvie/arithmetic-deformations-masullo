module

public import Masullo.AppendixA.Relative.Projectivity
import Masullo.AppendixA.Relative.GaussManin_Imports
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Results

/-! Complete, Appendix A.

ADI v1, §7.3 "Relative cohomology over a base with étale coordinates", third part, pp. 92–94
(TeX lines 6702–6862): Definition 7.3.9 (`def:i7-gm-operator`, display (7.3.5)
`eq:i7-gm-operator`), Lemma 7.3.10 (`lem:i7-graph-derivative`, displays (7.3.6)
`eq:i7-graph-derivative` and (7.3.7) `eq:i7-base-taylor`), Lemma 7.3.11 (`lem:i7-gm-graph`) and
Proposition 7.3.12 (`prop:scholze-gauss-manin`). Conventions are in the headers of `Sec7a` and
`Sec7d`.

Conventions and deviations (whole file).
* The finite Taylor operator `N_{i,m}` is defined on modules over rings in which the factorials
  `(k+1)!`, `k < m`, are units (`finiteTaylor`, guarded by these units); its transport under a
  comparison is `TaylorTransport`.
* The ordinary derivatives of Lemma 7.3.10 are derivations of the rationalized envelope
  `E_{p,m}(P, I)[1/p]`, characterized by (7.3.6) after multiplying by the unit `log(1+h)/h`.
* The identification of the base operator of Lemma 7.3.11 with (7.3.5) on primewise relative
  cohomology, and the identification of the specialization in Proposition 7.3.12 with the
  Gauss–Manin connection (the `dTᵢ`-component of the connecting map of `F¹/F² → Ω^•/F² → Ω^•_{X/R}`),
  need primewise relative cohomology of `X` and a Gauss–Manin connection on `Hʲ_dR(X/R)`, which
  the upstream interfaces do not provide (see `REPORT`). The specialization is the derived one,
  through the reduction isomorphism of Proposition 7.3.8, and the connection on `Pʲ` is a flat
  connection over `∂ᵢ` (`Specializes`). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame RelFrame smoothAlgebras relDeRham relCoh relDeRhamCoh constIncl
  constAug IsRelativeComplex IsRelativeComplexModel ProperProjective QConnection)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R]
variable {F : ZFrame d R}

/-! ### Definition 7.3.9 and Lemmas 7.3.10–7.3.11 -/

section Taylor

/-- Paper: Complete Definition A.7.3.9, p. 579, display (A.7.3.5). The finite Taylor operator
`N_{i,m} = ∑_{k=0}^{m−1} hᵏ Tᵢᵏ/(k+1)! Dᵢ^{k+1}` built from an additive operator `D` on a module over
an `S`-algebra `A` in which the factorials `(k+1)!`, `k < m`, are units (`hu`), at the parameter
`t = Tᵢ`. -/
@[expose] def finiteTaylor {A M : Type*} [CommRing A] [Algebra S A] [AddCommGroup M] [Module A M]
    (t : A) (D : M →+ M) (m : ℕ) (hu : ∀ k < m, IsUnit (((k + 1).factorial : ℕ) : A)) : M →+ M :=
  ∑ k : Fin m,
    (DistribSMul.toAddMonoidHom M
      ((↑((hu k.val k.isLt).unit⁻¹) : A) * algebraMap S A h ^ k.val * t ^ k.val)).comp
      (AddMonoidHom.mk' ((⇑D)^[k.val + 1]) (iterate_map_add D (k.val + 1)))

/-- Paper: Complete proof of Lemma A.7.3.11, p. 580 ("For example, modulo `h²` the formula reads
`N_{i,2} = Dᵢ + ½ hTᵢDᵢ²`"). -/
theorem finiteTaylor_two {A M : Type*} [CommRing A] [Algebra S A] [AddCommGroup M] [Module A M]
    (t : A) (D : M →+ M) (v : M) :
    ∀ hu, finiteTaylor t D 2 hu v = D v + (Ring.inverse (2 : A) * algebraMap S A h * t) • D (D v) := by
  intro hu
  have h0 : (↑((hu (0 : Fin 2).val (0 : Fin 2).isLt).unit⁻¹) : A) = 1 := by
    have hspec : (↑((hu (0 : Fin 2).val (0 : Fin 2).isLt).unit) : A) = 1 := by
      simpa only [Fin.val_zero, Nat.reduceAdd, Nat.factorial_one, Nat.cast_one] using
        (hu (0 : Fin 2).val (0 : Fin 2).isLt).unit_spec
    have hmul := (hu (0 : Fin 2).val (0 : Fin 2).isLt).unit.mul_inv
    rw [hspec, one_mul] at hmul
    exact hmul
  have h1 : (↑((hu (1 : Fin 2).val (1 : Fin 2).isLt).unit⁻¹) : A) = Ring.inverse (2 : A) := by
    have hspec : (↑((hu (1 : Fin 2).val (1 : Fin 2).isLt).unit) : A) = (2 : A) := by
      simpa only [Fin.val_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] using
        (hu (1 : Fin 2).val (1 : Fin 2).isLt).unit_spec
    rw [← hspec, Ring.inverse_unit]
  simp only [finiteTaylor, Fin.sum_univ_two, AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, DistribSMul.toAddMonoidHom_apply,
    h0, h1, Fin.val_zero, Fin.val_one, Nat.zero_add, Function.iterate_succ_apply',
    Function.iterate_zero, id_eq, pow_zero, pow_one, mul_one, one_smul]

/-- Paper: Complete Definition A.7.3.9 and Lemma A.7.3.11, pp. 579, 580 ("After inverting `p` it agrees with (A.7.3.5) under
ordinary evaluation"). An operator `op` on `N` is carried by a comparison `cmp : N → M` to the finite
Taylor operator of `D` at the parameter `t` and precision `m`. -/
@[expose] def TaylorTransport {A M N : Type} [CommRing A] [Algebra S A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] (t : A) (m : ℕ) (hu : ∀ k < m, IsUnit (((k + 1).factorial : ℕ) : A))
    (D : M →+ M) (cmp : N →+ M) (op : N →+ N) : Prop :=
  ∀ v, cmp (op v) = finiteTaylor t D m hu (cmp v)

/-- Paper: Complete Lemma A.7.3.10, p. 580, display (A.7.3.6), with its proof ("On polynomial coefficients it is
`∂/∂t`, as we see on each monomial"). The monomial identity behind
`∂_t = (h/log(1+h)) ∑_{a=1}^{m} (−1)^{a−1} h^{a−1}/a ∇_{q,t}(t∇_{q,t})^{a−1}`: since
`t∇_{q,t}(tᵏ) = [k]_q tᵏ`, on `tᵏ` the sum multiplied by `h` is
`∑_{a=1}^{m} (−1)^{a−1}(h[k]_q)ᵃ/a ≡ log(qᵏ) = k log(1+h)` modulo `h^{m+1}`, where `[k]_q` is the
power series `∑_{j<k} (1+h)ʲ`. -/
theorem graph_derivative_monomial (m k : ℕ) :
    PowerSeries.trunc (m + 1)
        (PowerSeries.X * ∑ a ∈ Finset.range m, PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) *
          PowerSeries.X ^ a * (∑ j ∈ Finset.range k, (1 + PowerSeries.X : PowerSeries ℚ) ^ j) ^ (a + 1)) =
      PowerSeries.trunc (m + 1)
        ((k : PowerSeries ℚ) * PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / n) := by
  rcases k with _ | k
  · simp only [Finset.range_zero, Finset.sum_empty, zero_pow (Nat.succ_ne_zero _), mul_zero,
      Finset.sum_const_zero, Nat.cast_zero, zero_mul]
  · set Q : PowerSeries ℚ := ∑ j ∈ Finset.range (k + 1), (1 + PowerSeries.X) ^ j
    set U : PowerSeries ℚ := (1 + PowerSeries.X) ^ (k + 1) - 1
    set L : PowerSeries ℚ := PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / n
    set F : PowerSeries ℚ :=
      ∑ a ∈ Finset.range m, PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) * U ^ (a + 1)
    have hXQ : PowerSeries.X * Q = U := by
      have hg := geom_sum_mul (1 + (PowerSeries.X : PowerSeries ℚ)) (k + 1)
      rw [add_sub_cancel_left, mul_comm] at hg
      exact hg
    have hF : PowerSeries.X * ∑ a ∈ Finset.range m, PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) *
          PowerSeries.X ^ a * Q ^ (a + 1) = F := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hXQ, mul_pow]
      ring
    rw [hF]
    have hU' : PowerSeries.derivative U =
        ((k + 1 : ℕ) : PowerSeries ℚ) * (1 + PowerSeries.X) ^ k := by
      simp only [U, map_sub, PowerSeries.derivative_pow, Nat.add_sub_cancel, map_add,
        PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add, mul_one, sub_zero]
    have h1XU' : (1 + PowerSeries.X) * PowerSeries.derivative U =
        ((k + 1 : ℕ) : PowerSeries ℚ) * (1 + U) := by
      rw [hU']
      simp only [U]
      ring
    have hF' : PowerSeries.derivative F =
        (∑ a ∈ Finset.range m, (-U) ^ a) * PowerSeries.derivative U := by
      rw [Finset.sum_mul]
      simp only [F, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
        PowerSeries.derivative_pow, Nat.add_sub_cancel]
      have ha : ((a : ℚ) + 1) ≠ 0 := by positivity
      have hC : PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) * ((a + 1 : ℕ) : PowerSeries ℚ) =
          PowerSeries.C ((-1 : ℚ) ^ a) := by
        rw [← map_natCast PowerSeries.C, ← map_mul, Nat.cast_add, Nat.cast_one,
          div_mul_cancel₀ _ ha]
      have hneg : PowerSeries.C ((-1 : ℚ) ^ a) * U ^ a = (-U) ^ a := by
        rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
      calc
        PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) * (((a + 1 : ℕ) : PowerSeries ℚ) * U ^ a *
            PowerSeries.derivative U)
          = (PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) * ((a + 1 : ℕ) : PowerSeries ℚ)) * U ^ a *
              PowerSeries.derivative U := by ring
        _ = (PowerSeries.C ((-1 : ℚ) ^ a) * U ^ a) * PowerSeries.derivative U := by rw [hC]
        _ = (-U) ^ a * PowerSeries.derivative U := by rw [hneg]
    have h1XF' : (1 + PowerSeries.X) * PowerSeries.derivative F =
        ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - (-U) ^ m) := by
      have hg := geom_sum_mul_neg (-U) m
      rw [sub_neg_eq_add] at hg
      calc
        (1 + PowerSeries.X) * PowerSeries.derivative F
          = (∑ a ∈ Finset.range m, (-U) ^ a) * ((1 + PowerSeries.X) * PowerSeries.derivative U) := by
              rw [hF']; ring
        _ = ((k + 1 : ℕ) : PowerSeries ℚ) * ((∑ a ∈ Finset.range m, (-U) ^ a) * (1 + U)) := by
              rw [h1XU']; ring
        _ = ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - (-U) ^ m) := by rw [hg]
    have hL'_coeff : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.derivative L) = (-1 : ℚ) ^ n := by
      intro n
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hn, pow_add, pow_add, pow_one]
      ring
    have h1XL' : (1 + PowerSeries.X) * PowerSeries.derivative L = 1 := by
      ext n
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_one]
      rcases n with _ | n
      · simp only [PowerSeries.coeff_zero_X_mul, add_zero, ↓reduceIte, hL'_coeff, pow_zero]
      · simp only [PowerSeries.coeff_succ_X_mul, Nat.succ_ne_zero, ↓reduceIte, hL'_coeff,
          pow_succ]
        ring
    have hdiff : (1 + PowerSeries.X) *
        PowerSeries.derivative (F - ((k + 1 : ℕ) : PowerSeries ℚ) * L) =
        -((k + 1 : ℕ) : PowerSeries ℚ) * (-U) ^ m := by
      rw [map_sub, Derivation.leibniz, ← map_natCast PowerSeries.C, PowerSeries.derivative_C,
        smul_zero, add_zero, smul_eq_mul, map_natCast, mul_sub, h1XF', ← mul_assoc,
        mul_comm (1 + PowerSeries.X), mul_assoc, h1XL', mul_one]
      ring
    have hcoeff_deriv : ∀ n < m, PowerSeries.coeff n
        (PowerSeries.derivative (F - ((k + 1 : ℕ) : PowerSeries ℚ) * L)) = 0 := by
      intro n
      induction n with
      | zero =>
        intro hm
        have h0 := congrArg (PowerSeries.coeff 0) hdiff
        rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero] at h0
        rw [h0, ← hXQ, show -(PowerSeries.X * Q) = PowerSeries.X * (-Q) by ring, mul_pow,
          show -((k + 1 : ℕ) : PowerSeries ℚ) * (PowerSeries.X ^ m * (-Q) ^ m) =
            PowerSeries.X ^ m * (-((k + 1 : ℕ) : PowerSeries ℚ) * (-Q) ^ m) by ring,
          PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hm)]
      | succ n ih =>
        intro hnm
        have hsn := congrArg (PowerSeries.coeff (n + 1)) hdiff
        rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
          ih (Nat.lt_of_succ_lt hnm), add_zero] at hsn
        rw [hsn, ← hXQ, show -(PowerSeries.X * Q) = PowerSeries.X * (-Q) by ring, mul_pow,
          show -((k + 1 : ℕ) : PowerSeries ℚ) * (PowerSeries.X ^ m * (-Q) ^ m) =
            PowerSeries.X ^ m * (-((k + 1 : ℕ) : PowerSeries ℚ) * (-Q) ^ m) by ring,
          PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hnm)]
    have h0F : PowerSeries.coeff 0 F = 0 := by
      simp only [F, map_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← hXQ, mul_pow,
        show PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) * (PowerSeries.X ^ (a + 1) * Q ^ (a + 1)) =
          PowerSeries.X ^ (a + 1) * (PowerSeries.C ((-1 : ℚ) ^ a / (a + 1)) * Q ^ (a + 1)) by ring,
        PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    have h0L : PowerSeries.coeff 0 (((k + 1 : ℕ) : PowerSeries ℚ) * L) = 0 := by
      rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        ite_eq_left rfl, mul_zero]
    ext r
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split_ifs with hr
    · rcases r with _ | r
      · rw [h0F, h0L]
      · have hd := hcoeff_deriv r (Nat.lt_of_succ_lt_succ hr)
        rw [PowerSeries.coeff_derivative, map_sub] at hd
        have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
        have hsub : PowerSeries.coeff (r + 1) F -
            PowerSeries.coeff (r + 1) (((k + 1 : ℕ) : PowerSeries ℚ) * L) = 0 :=
          mul_right_cancel₀ (by exact_mod_cast hr1) (hd.trans (zero_mul _).symm)
        exact sub_eq_zero.mp hsub
    · rfl

section Sec7d3GraphDeriv

private theorem sec7d3_primeToDenoms_le (p : Nat.Primes) : primeToDenoms p ≤ nonZeroDivisors S := by
  rw [primeToDenoms, Submonoid.map_le_iff_le_comap, Submonoid.closure_le]
  intro n hn
  refine mem_nonZeroDivisors_of_ne_zero ?_
  simp only [Int.coe_castRingHom, ne_eq, Int.cast_eq_zero]
  rintro rfl
  exact hn (dvd_zero _)

private theorem sec7d3_isDomain_Sp (p : Nat.Primes) : IsDomain (Sp p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := primeToDenoms p) (Sp p)
    (sec7d3_primeToDenoms_le p)

private theorem sec7d3_algebraMap_Sp_injective (p : Nat.Primes) :
    Function.Injective (algebraMap S (Sp p)) :=
  IsLocalization.injective _ (sec7d3_primeToDenoms_le p)

private theorem sec7d3_charZero_Sp (p : Nat.Primes) : CharZero (Sp p) := by
  refine ⟨fun a b h ↦ ?_⟩
  have h' : algebraMap S (Sp p) (a : S) = algebraMap S (Sp p) (b : S) := by
    simpa only [map_natCast] using h
  exact Nat.cast_injective (sec7d3_algebraMap_Sp_injective p h')

private theorem sec7d3_hX_ne_zero (p : Nat.Primes) {e : ℕ} (i : Fin e) :
    algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i ≠ 0 := by
  have := sec7d3_isDomain_Sp p
  refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero i)
  rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero,
    map_eq_zero_iff _ (sec7d3_algebraMap_Sp_injective p)]
  simpa only [show (h : S) = Polynomial.X - Polynomial.C 1 from rfl] using
    Polynomial.X_sub_C_ne_zero (1 : ℤ)

private theorem sec7d3_ploc_cancel (p : Nat.Primes) {e : ℕ}
    (a : MvPolynomial (Fin e) (Sp p)) (ha : a ≠ 0)
    {x y : Localization (ADII.Ambient.denoms (toricAmbient p e) p)}
    (hxy : algebraMap (MvPolynomial (Fin e) (Sp p)) _ a * x =
      algebraMap (MvPolynomial (Fin e) (Sp p)) _ a * y) : x = y := by
  have := sec7d3_isDomain_Sp p
  by_cases h0 : (0 : MvPolynomial (Fin e) (Sp p)) ∈ (toricAmbient p e).denoms p
  · have : Unique (Localization ((toricAmbient p e).denoms p)) := IsLocalization.uniqueOfZeroMem h0
    exact Subsingleton.elim _ _
  · have hM : (toricAmbient p e).denoms p ≤ nonZeroDivisors (MvPolynomial (Fin e) (Sp p)) :=
      fun m hm ↦ mem_nonZeroDivisors_of_ne_zero fun hm0 ↦ h0 (hm0 ▸ hm)
    have := IsLocalization.isDomain_localization hM
    have hne : algebraMap (MvPolynomial (Fin e) (Sp p))
        (Localization ((toricAmbient p e).denoms p)) a ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective _ hM)).mpr ha
    exact mul_left_cancel₀ hne hxy

private theorem sec7d3_exists_coeff (p : Nat.Primes) :
    ∀ n m : ℕ, 0 < n → n ≤ m → ∃ c : Sp p, (n : Sp p) * c = ((p : ℕ) : Sp p) ^ m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hn0 hnm
    by_cases hdvd : (p : ℕ) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hp2 : 2 ≤ (p : ℕ) := p.property.two_le
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun hk ↦ by simp [hk] at hn0)
      have hkn : k < (p : ℕ) * k := lt_mul_of_one_lt_left hk0 (by omega)
      have hm1 : 1 ≤ m := by omega
      have hkm : k ≤ m - 1 := by omega
      obtain ⟨c, hc⟩ := ih k hkn (m - 1) hk0 hkm
      refine ⟨c, ?_⟩
      rw [Nat.cast_mul, mul_assoc, hc, ← pow_succ', Nat.sub_add_cancel hm1]
    · have hdvdZ : ¬ ((p : ℕ) : ℤ) ∣ (n : ℤ) := fun h ↦ hdvd (Int.ofNat_dvd.mp h)
      have hu : IsUnit ((n : ℕ) : Sp p) := by
        simpa only [Int.cast_natCast] using isUnit_intCast_Sp p (n : ℤ) hdvdZ
      refine ⟨↑hu.unit⁻¹ * ((p : ℕ) : Sp p) ^ m, ?_⟩
      have hmul := congrArg (fun z : Sp p ↦ z * ((p : ℕ) : Sp p) ^ m) hu.unit.mul_inv
      rw [hu.unit_spec, one_mul, mul_assoc] at hmul
      exact hmul

private def sec7d3_spCoeff (p : Nat.Primes) (m a : ℕ) : Sp p :=
  if ha : a < m then (sec7d3_exists_coeff p (a + 1) m (Nat.succ_pos a) ha).choose else 0

private theorem sec7d3_spCoeff_spec (p : Nat.Primes) (m a : ℕ) (ha : a < m) :
    ((a + 1 : ℕ) : Sp p) * sec7d3_spCoeff p m a = ((p : ℕ) : Sp p) ^ m := by
  simp only [sec7d3_spCoeff, dite_eq_left ha]
  exact (sec7d3_exists_coeff p (a + 1) m (Nat.succ_pos a) ha).choose_spec

private def sec7d3_logPoly (p : Nat.Primes) (m : ℕ) : MvPolynomial (Fin 2) (Sp p) :=
  let u : MvPolynomial (Fin 2) (Sp p) := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) (Sp p) := MvPolynomial.X 1
  ∑ a ∈ Finset.range m,
    MvPolynomial.C (sec7d3_spCoeff p m a * (-1 : Sp p) ^ a) *
      ((u + v + u * v) ^ (a + 1) - u ^ (a + 1) - v ^ (a + 1))

private theorem sec7d3_coeff_zero_of_eval_zero {R : Type*} [CommRing R] (k : Fin 2)
    (P : MvPolynomial (Fin 2) R)
    (hP : MvPolynomial.aeval (R := R)
      (fun i : Fin 2 ↦ if i = k then (0 : MvPolynomial (Fin 2) R) else MvPolynomial.X i) P = 0)
    (d : Fin 2 →₀ ℕ) (hdk : d k = 0) : P.coeff d = 0 := by
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = k then (0 : MvPolynomial (Fin 2) R) else MvPolynomial.X i)
  have hmon : ∀ (d' : Fin 2 →₀ ℕ) (c : R),
      φ (MvPolynomial.monomial d' c) = if d' k = 0 then MvPolynomial.monomial d' c else 0 := by
    intro d' c
    rw [MvPolynomial.aeval_monomial]
    split_ifs with h0
    · rw [MvPolynomial.monomial_eq]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      dsimp only
      have hik : i ≠ k := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hi) h0
      rw [ite_eq_right hik]
    · have hkmem : k ∈ d'.support := Finsupp.mem_support_iff.mpr h0
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hkmem, ite_eq_left rfl, zero_pow h0,
        zero_mul, mul_zero]
  have h1 : (φ P).coeff d = P.coeff d := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have : ∑ d' ∈ P.support, (φ (MvPolynomial.monomial d' (P.coeff d'))).coeff d =
        ∑ d' ∈ P.support, if d' = d then P.coeff d' else 0 := by
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [hmon]
      split_ifs with h0 h1 h1
      · rw [h1, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · rw [MvPolynomial.coeff_monomial, ite_eq_right h1]
      · exact (h0 (h1 ▸ hdk)).elim
      · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [this, Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hd).symm
  rw [← h1]
  have hφP : φ P = 0 := hP
  rw [hφP]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

private theorem sec7d3_coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 2) R) (h0 : P.coeff 0 = 0) :
    ∀ k (d : Fin 2 →₀ ℕ), d 0 + d 1 < k → (P ^ k).coeff d = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    intro d hd
    rw [pow_succ, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    have hsum : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
    have hdeg : (xy.1 0 + xy.1 1) + (xy.2 0 + xy.2 1) = d 0 + d 1 := by
      have h0' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hsum
      have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hsum
      simp only [Finsupp.coe_add, Pi.add_apply] at h0' h1'
      omega
    by_cases hy : xy.2 0 + xy.2 1 = 0
    · have hy0 : xy.2 = 0 := by
        ext j
        fin_cases j
        · change xy.2 0 = 0; omega
        · change xy.2 1 = 0; omega
      rw [hy0, h0, mul_zero]
    · rw [ih xy.1 (by omega), zero_mul]

private theorem sec7d3_logPoly_pderiv (p : Nat.Primes) (m : ℕ) :
    (1 + MvPolynomial.X 0) * MvPolynomial.pderiv 0 (sec7d3_logPoly p m) =
      MvPolynomial.C (((p : ℕ) : Sp p) ^ m) *
        ((-MvPolynomial.X 0) ^ m -
          (-(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1)) ^ m) := by
  set u : MvPolynomial (Fin 2) (Sp p) := MvPolynomial.X 0
  set v : MvPolynomial (Fin 2) (Sp p) := MvPolynomial.X 1
  set w : MvPolynomial (Fin 2) (Sp p) := u + v + u * v
  have hdu : MvPolynomial.pderiv (0 : Fin 2) u = 1 := MvPolynomial.pderiv_X_self 0
  have hdv : MvPolynomial.pderiv (0 : Fin 2) v = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
  have hdw : MvPolynomial.pderiv (0 : Fin 2) w = 1 + v := by
    simp only [w, map_add, MvPolynomial.pderiv_mul, hdu, hdv, mul_zero, one_mul, add_zero]
  have hp : MvPolynomial.pderiv (0 : Fin 2) (sec7d3_logPoly p m) =
      MvPolynomial.C (((p : ℕ) : Sp p) ^ m) *
        ((∑ a ∈ Finset.range m, (-w) ^ a) * (1 + v) - ∑ a ∈ Finset.range m, (-u) ^ a) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [sec7d3_logPoly, map_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a < m := Finset.mem_range.mp ha
    rw [MvPolynomial.pderiv_C_mul, map_sub, map_sub, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, Nat.add_sub_cancel, hdw, hdu, hdv,
      mul_zero, mul_one, sub_zero]
    have hcoeff : MvPolynomial.C (sec7d3_spCoeff p m a * (-1 : Sp p) ^ a) *
        ((a + 1 : ℕ) : MvPolynomial (Fin 2) (Sp p)) =
        MvPolynomial.C (((p : ℕ) : Sp p) ^ m) * MvPolynomial.C ((-1 : Sp p) ^ a) := by
      rw [← map_natCast MvPolynomial.C, ← map_mul, ← map_mul]
      congr 1
      have hs := sec7d3_spCoeff_spec p m a ham
      calc
        sec7d3_spCoeff p m a * (-1 : Sp p) ^ a * ((a + 1 : ℕ) : Sp p)
          = ((a + 1 : ℕ) : Sp p) * sec7d3_spCoeff p m a * (-1 : Sp p) ^ a := by ring
        _ = ((p : ℕ) : Sp p) ^ m * (-1 : Sp p) ^ a := by rw [hs]
    have hneg : ∀ z : MvPolynomial (Fin 2) (Sp p),
        MvPolynomial.C ((-1 : Sp p) ^ a) * z ^ a = (-z) ^ a := fun z ↦ by
      rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
    calc
      MvPolynomial.C (sec7d3_spCoeff p m a * (-1 : Sp p) ^ a) *
          (((a + 1 : ℕ) : MvPolynomial (Fin 2) (Sp p)) * w ^ a * (1 + v) -
            ((a + 1 : ℕ) : MvPolynomial (Fin 2) (Sp p)) * u ^ a)
        = (MvPolynomial.C (sec7d3_spCoeff p m a * (-1 : Sp p) ^ a) *
            ((a + 1 : ℕ) : MvPolynomial (Fin 2) (Sp p))) * (w ^ a * (1 + v) - u ^ a) := by ring
      _ = MvPolynomial.C (((p : ℕ) : Sp p) ^ m) *
            ((MvPolynomial.C ((-1 : Sp p) ^ a) * w ^ a) * (1 + v) -
              MvPolynomial.C ((-1 : Sp p) ^ a) * u ^ a) := by rw [hcoeff]; ring
      _ = MvPolynomial.C (((p : ℕ) : Sp p) ^ m) * ((-w) ^ a * (1 + v) - (-u) ^ a) := by
            rw [hneg w, hneg u]
  rw [hp]
  have h1w : (1 + u) * (1 + v) = 1 - (-w) := by simp only [w]; ring
  have hgw := geom_sum_mul_neg (-w) m
  have hgu := geom_sum_mul_neg (-u) m
  have h1u : 1 - (-u) = 1 + u := by ring
  rw [h1u] at hgu
  calc
    (1 + u) * (MvPolynomial.C (((p : ℕ) : Sp p) ^ m) *
        ((∑ a ∈ Finset.range m, (-w) ^ a) * (1 + v) - ∑ a ∈ Finset.range m, (-u) ^ a))
      = MvPolynomial.C (((p : ℕ) : Sp p) ^ m) *
          ((∑ a ∈ Finset.range m, (-w) ^ a) * ((1 + u) * (1 + v)) -
            (∑ a ∈ Finset.range m, (-u) ^ a) * (1 + u)) := by ring
    _ = MvPolynomial.C (((p : ℕ) : Sp p) ^ m) * ((1 - (-w) ^ m) - (1 - (-u) ^ m)) := by
          rw [h1w, hgw, hgu]
    _ = MvPolynomial.C (((p : ℕ) : Sp p) ^ m) * ((-u) ^ m - (-w) ^ m) := by ring

private theorem sec7d3_logPoly_coeff (p : Nat.Primes) (m : ℕ) (d : Fin 2 →₀ ℕ)
    (hd : (sec7d3_logPoly p m).coeff d ≠ 0) :
    1 ≤ d 0 ∧ 1 ≤ d 1 ∧ m + 1 ≤ d 0 + d 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hd0 : 1 ≤ d 0 := by
    by_contra h
    have h0 : d 0 = 0 := by omega
    apply hd
    refine sec7d3_coeff_zero_of_eval_zero 0 (sec7d3_logPoly p m) ?_ d h0
    simp only [sec7d3_logPoly, map_sum, map_mul, map_sub, map_add, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, ite_true, ite_eq_right h10,
      zero_add, zero_mul, add_zero, zero_pow (Nat.succ_ne_zero _), sub_zero, sub_self,
      mul_zero, Finset.sum_const_zero]
  have hd1 : 1 ≤ d 1 := by
    by_contra h
    have h0 : d 1 = 0 := by omega
    apply hd
    refine sec7d3_coeff_zero_of_eval_zero 1 (sec7d3_logPoly p m) ?_ d h0
    simp only [sec7d3_logPoly, map_sum, map_mul, map_sub, map_add, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, ite_true, ite_eq_right h01,
      add_zero, mul_zero, zero_pow (Nat.succ_ne_zero _), sub_self,
      Finset.sum_const_zero]
  have hderiv_zero : ∀ n : ℕ, ∀ d' : Fin 2 →₀ ℕ, d' 0 = n → d' 0 + d' 1 < m →
      (MvPolynomial.pderiv 0 (sec7d3_logPoly p m)).coeff d' = 0 := by
    intro n
    induction n with
    | zero =>
      intro d' h0 hlt
      have heq := congrArg (fun P : MvPolynomial (Fin 2) (Sp p) ↦ P.coeff d')
        (sec7d3_logPoly_pderiv p m)
      rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        MvPolynomial.coeff_X_mul', ite_eq_right (by simp [h0]), add_zero,
        MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply] at heq
      have hu0 : (-MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (Sp p)).coeff 0 = 0 := by
        simp [MvPolynomial.coeff_X]
      have hw0 : (-(MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 +
          MvPolynomial.X 0 * MvPolynomial.X 1) : MvPolynomial (Fin 2) (Sp p)).coeff 0 = 0 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_mul]
      rw [sec7d3_coeff_pow_eq_zero_of_lt _ hu0 m d' hlt,
        sec7d3_coeff_pow_eq_zero_of_lt _ hw0 m d' hlt, sub_self, mul_zero] at heq
      exact heq
    | succ n ih =>
      intro d' h0 hlt
      have heq := congrArg (fun P : MvPolynomial (Fin 2) (Sp p) ↦ P.coeff d')
        (sec7d3_logPoly_pderiv p m)
      have hmem : (0 : Fin 2) ∈ d'.support := Finsupp.mem_support_iff.mpr (by omega)
      rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        MvPolynomial.coeff_X_mul', ite_eq_left hmem, MvPolynomial.coeff_C_mul,
        AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply] at heq
      have hu0 : (-MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (Sp p)).coeff 0 = 0 := by
        simp [MvPolynomial.coeff_X]
      have hw0 : (-(MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 +
          MvPolynomial.X 0 * MvPolynomial.X 1) : MvPolynomial (Fin 2) (Sp p)).coeff 0 = 0 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_mul]
      rw [sec7d3_coeff_pow_eq_zero_of_lt _ hu0 m d' hlt,
        sec7d3_coeff_pow_eq_zero_of_lt _ hw0 m d' hlt, sub_self, mul_zero] at heq
      have hprev : (MvPolynomial.pderiv 0 (sec7d3_logPoly p m)).coeff (d' - Finsupp.single 0 1) = 0 :=
        ih (d' - Finsupp.single 0 1) (by simp [h0]) (by simp [h0]; omega)
      rw [hprev, add_zero] at heq
      exact heq
  refine ⟨hd0, hd1, ?_⟩
  by_contra hlt
  have hle : d 0 + d 1 ≤ m := by omega
  let d' : Fin 2 →₀ ℕ := d - Finsupp.single 0 1
  have hd'_add : d' + Finsupp.single 0 1 = d := by
    ext j
    fin_cases j
    · change d' 0 + (Finsupp.single (0 : Fin 2) 1) 0 = d 0
      simp only [d', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    · change d' 1 + (Finsupp.single (0 : Fin 2) 1) 1 = d 1
      simp only [d', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne h10, tsub_zero, add_zero]
  have hd'_deg : d' 0 + d' 1 < m := by
    have h0' : d' 0 = d 0 - 1 := by simp [d']
    have h1' : d' 1 = d 1 := by simp [d']
    omega
  have hpd := hderiv_zero (d' 0) d' rfl hd'_deg
  rw [MvPolynomial.coeff_pderiv, hd'_add] at hpd
  have _ : IsDomain (Sp p) := sec7d3_isDomain_Sp p
  have _ : CharZero (Sp p) := sec7d3_charZero_Sp p
  have hne : ((d' 0 : Sp p) + 1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact hd (mul_right_cancel₀ hne (hpd.trans (zero_mul _).symm))

private def sec7d3_algDelta (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))
    (i : Fin e) : envelopeAlg p I →ₗ[Sp p] envelopeAlg p I :=
  (LinearMap.mulLeft (Sp p)
    (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)
      (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i))).comp (jackson p I i)

private theorem sec7d3_algDelta_coe (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y : envelopeAlg p I) :
    (sec7d3_algDelta p I i y : Localization ((toricAmbient p e).denoms p)) =
      locScaling p i y - y := by
  simp only [sec7d3_algDelta, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Subalgebra.coe_mul, Subalgebra.coe_algebraMap, jackson_spec]

private theorem sec7d3_algDelta_mul (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I) :
    sec7d3_algDelta p I i (y * z) =
      sec7d3_algDelta p I i y * z + y * sec7d3_algDelta p I i z +
        sec7d3_algDelta p I i y * sec7d3_algDelta p I i z := by
  refine Subtype.ext ?_
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, sec7d3_algDelta_coe, map_mul]
  ring

private def sec7d3_algStep (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))
    (i : Fin e) (y : envelopeAlg p I) : envelopeAlg p I :=
  algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
    jackson p I i y

private theorem sec7d3_algDelta_iterate_succ (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (a : ℕ) (y : envelopeAlg p I) :
    (⇑(sec7d3_algDelta p I i))^[a + 1] y =
      algebraMap S (envelopeAlg p I) h ^ (a + 1) *
        algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
        jackson p I i ((sec7d3_algStep p I i)^[a] y) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq, pow_one,
      sec7d3_algDelta, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_mul,
      IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)]
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hcomm : ∀ (s : S) (w : envelopeAlg p I),
        sec7d3_algDelta p I i (algebraMap S (envelopeAlg p I) s * w) =
          algebraMap S (envelopeAlg p I) s * sec7d3_algDelta p I i w := fun s w ↦ by
      rw [IsScalarTower.algebraMap_apply S (Sp p) (envelopeAlg p I), ← Algebra.smul_def,
        ← Algebra.smul_def, LinearMap.map_smul]
    rw [mul_assoc, ← map_pow, hcomm, map_pow]
    change algebraMap S (envelopeAlg p I) h ^ (a + 1) *
      (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i) *
        jackson p I i (sec7d3_algStep p I i ((sec7d3_algStep p I i)^[a] y))) = _
    rw [map_mul, ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)]
    ring

private def sec7d3_evalBilin (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))
    (i : Fin e) (y z : envelopeAlg p I) (Q : MvPolynomial (Fin 2) (Sp p)) : envelopeAlg p I :=
  Q.coeff.sum fun d c ↦ c • ((⇑(sec7d3_algDelta p I i))^[d 0] y * (⇑(sec7d3_algDelta p I i))^[d 1] z)

private theorem sec7d3_evalBilin_add (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I)
    (P Q : MvPolynomial (Fin 2) (Sp p)) :
    sec7d3_evalBilin p I i y z (P + Q) =
      sec7d3_evalBilin p I i y z P + sec7d3_evalBilin p I i y z Q := by
  simp only [sec7d3_evalBilin, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private theorem sec7d3_evalBilin_zero (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I) :
    sec7d3_evalBilin p I i y z 0 = 0 := by
  simp only [sec7d3_evalBilin, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

private theorem sec7d3_evalBilin_sub (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I)
    (P Q : MvPolynomial (Fin 2) (Sp p)) :
    sec7d3_evalBilin p I i y z (P - Q) =
      sec7d3_evalBilin p I i y z P - sec7d3_evalBilin p I i y z Q := by
  rw [eq_sub_iff_add_eq, ← sec7d3_evalBilin_add, sub_add_cancel]

private theorem sec7d3_evalBilin_sum {ι : Type*} (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I)
    (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (Sp p)) :
    sec7d3_evalBilin p I i y z (∑ j ∈ s, f j) = ∑ j ∈ s, sec7d3_evalBilin p I i y z (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sec7d3_evalBilin_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sec7d3_evalBilin_add, ih]

private theorem sec7d3_evalBilin_monomial (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I)
    (d : Fin 2 →₀ ℕ) (c : Sp p) :
    sec7d3_evalBilin p I i y z (MvPolynomial.monomial d c) =
      c • ((⇑(sec7d3_algDelta p I i))^[d 0] y * (⇑(sec7d3_algDelta p I i))^[d 1] z) := by
  have hsingle : (MvPolynomial.monomial d c).coeff = Finsupp.single d c := by
    ext d'
    simp only [MvPolynomial.coeff_monomial, Finsupp.single_apply]
  simp only [sec7d3_evalBilin, hsingle]
  exact Finsupp.sum_single_index (zero_smul _ _)

private theorem sec7d3_evalBilin_C_mul (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I)
    (c : Sp p) (Q : MvPolynomial (Fin 2) (Sp p)) :
    sec7d3_evalBilin p I i y z (MvPolynomial.C c * Q) = c • sec7d3_evalBilin p I i y z Q := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, sec7d3_evalBilin_add, sec7d3_evalBilin_add, smul_add, hP, hQ]
  | monomial d a =>
    rw [MvPolynomial.C_mul_monomial, sec7d3_evalBilin_monomial, sec7d3_evalBilin_monomial,
      mul_smul]

private theorem sec7d3_evalBilin_mul_X0 (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I)
    (Q : MvPolynomial (Fin 2) (Sp p)) :
    sec7d3_evalBilin p I i y z (Q * MvPolynomial.X 0) =
      sec7d3_evalBilin p I i (sec7d3_algDelta p I i y) z Q := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [add_mul, sec7d3_evalBilin_add, sec7d3_evalBilin_add, hP, hQ]
  | monomial d a =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, sec7d3_evalBilin_monomial,
      sec7d3_evalBilin_monomial]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero,
      Function.iterate_succ_apply]

private theorem sec7d3_evalBilin_mul_X1 (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (y z : envelopeAlg p I)
    (Q : MvPolynomial (Fin 2) (Sp p)) :
    sec7d3_evalBilin p I i y z (Q * MvPolynomial.X 1) =
      sec7d3_evalBilin p I i y (sec7d3_algDelta p I i z) Q := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [add_mul, sec7d3_evalBilin_add, sec7d3_evalBilin_add, hP, hQ]
  | monomial d a =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, sec7d3_evalBilin_monomial,
      sec7d3_evalBilin_monomial]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero,
      Function.iterate_succ_apply]

private theorem sec7d3_evalBilin_w_pow (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) :
    ∀ k (y z : envelopeAlg p I),
      sec7d3_evalBilin p I i y z
        ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ k) =
      (⇑(sec7d3_algDelta p I i))^[k] (y * z) := by
  intro k
  induction k with
  | zero =>
    intro y z
    rw [pow_zero, Function.iterate_zero, id_eq]
    have h1 : (1 : MvPolynomial (Fin 2) (Sp p)) = MvPolynomial.monomial 0 1 := by
      rw [MvPolynomial.monomial_zero', map_one]
    rw [h1, sec7d3_evalBilin_monomial]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Function.iterate_zero, id_eq, one_smul]
  | succ k ih =>
    intro y z
    have hadd : ∀ a b : envelopeAlg p I,
        (⇑(sec7d3_algDelta p I i))^[k] (a + b) =
          (⇑(sec7d3_algDelta p I i))^[k] a + (⇑(sec7d3_algDelta p I i))^[k] b :=
      iterate_map_add (sec7d3_algDelta p I i).toAddMonoidHom k
    rw [pow_succ, mul_add, mul_add, sec7d3_evalBilin_add, sec7d3_evalBilin_add,
      sec7d3_evalBilin_mul_X0, sec7d3_evalBilin_mul_X1, ← mul_assoc, sec7d3_evalBilin_mul_X1,
      sec7d3_evalBilin_mul_X0, ih, ih, ih, ← hadd, ← hadd,
      ← sec7d3_algDelta_mul, ← Function.iterate_succ_apply]

private theorem sec7d3_evalBilin_X0_pow (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (k : ℕ) (y z : envelopeAlg p I) :
    sec7d3_evalBilin p I i y z (MvPolynomial.X 0 ^ k) =
      (⇑(sec7d3_algDelta p I i))^[k] y * z := by
  rw [MvPolynomial.X_pow_eq_monomial, sec7d3_evalBilin_monomial]
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.iterate_zero, id_eq, one_smul]

private theorem sec7d3_evalBilin_X1_pow (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i : Fin e) (k : ℕ) (y z : envelopeAlg p I) :
    sec7d3_evalBilin p I i y z (MvPolynomial.X 1 ^ k) =
      y * (⇑(sec7d3_algDelta p I i))^[k] z := by
  rw [MvPolynomial.X_pow_eq_monomial, sec7d3_evalBilin_monomial]
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.iterate_zero, id_eq, one_smul]

private def sec7d3_tildeTAlg (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))
    (m : ℕ) (i : Fin e) (y : envelopeAlg p I) : envelopeAlg p I :=
  ∑ a ∈ Finset.range m,
    sec7d3_spCoeff p m a • ((-algebraMap S (envelopeAlg p I) h) ^ a *
      jackson p I i ((sec7d3_algStep p I i)^[a] y))

private theorem sec7d3_tildeTAlg_leibniz (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (i : Fin e) (y z : envelopeAlg p I) :
    sec7d3_tildeTAlg p I m i (y * z) -
        (sec7d3_tildeTAlg p I m i y * z + y * sec7d3_tildeTAlg p I m i z) ∈
      Ideal.span {(algebraMap S (envelopeAlg p I) h) ^ m} := by
  let hX : envelopeAlg p I :=
    algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)
      (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i)
  have hterm : ∀ (a : ℕ) (w : envelopeAlg p I),
      hX * (sec7d3_spCoeff p m a • ((-algebraMap S (envelopeAlg p I) h) ^ a *
          jackson p I i ((sec7d3_algStep p I i)^[a] w))) =
        (sec7d3_spCoeff p m a * (-1 : Sp p) ^ a) • (⇑(sec7d3_algDelta p I i))^[a + 1] w := by
    intro a w
    rw [sec7d3_algDelta_iterate_succ, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow,
      map_neg, map_one, neg_pow]
    have hhX : hX = algebraMap S (envelopeAlg p I) h *
        algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) := by
      simp only [hX, map_mul,
        IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)]
    rw [hhX]
    ring
  have heq_eval : hX * (sec7d3_tildeTAlg p I m i (y * z) -
      (sec7d3_tildeTAlg p I m i y * z + y * sec7d3_tildeTAlg p I m i z)) =
      sec7d3_evalBilin p I i y z (sec7d3_logPoly p m) := by
    rw [sec7d3_logPoly, sec7d3_evalBilin_sum]
    simp only [sec7d3_tildeTAlg, mul_sub, mul_add, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sec7d3_evalBilin_sub, sec7d3_evalBilin_sub, sec7d3_evalBilin_C_mul,
      sec7d3_evalBilin_C_mul, sec7d3_evalBilin_C_mul,
      sec7d3_evalBilin_w_pow, sec7d3_evalBilin_X0_pow, sec7d3_evalBilin_X1_pow,
      ← mul_assoc hX, hterm a (y * z), hterm a y, mul_left_comm hX y, hterm a z,
      smul_mul_assoc, mul_smul_comm]
    ring
  let W : envelopeAlg p I :=
    (sec7d3_logPoly p m).coeff.sum fun d c ↦
      if hd : 1 ≤ d 0 ∧ 1 ≤ d 1 ∧ m + 1 ≤ d 0 + d 1 then
        c • (algebraMap S (envelopeAlg p I) h ^ (d 0 + d 1 - 1 - m) *
          jackson p I i ((sec7d3_algStep p I i)^[d 0 - 1] y) *
          algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
          jackson p I i ((sec7d3_algStep p I i)^[d 1 - 1] z))
      else 0
  have hW : hX * ((algebraMap S (envelopeAlg p I) h) ^ m * W) =
      sec7d3_evalBilin p I i y z (sec7d3_logPoly p m) := by
    simp only [W, sec7d3_evalBilin, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hdmem ↦ ?_
    have hd := sec7d3_logPoly_coeff p m d (Finsupp.mem_support_iff.mp hdmem)
    rw [dite_eq_left hd]
    obtain ⟨hd0, hd1, hdm⟩ := hd
    have h0 : d 0 = (d 0 - 1) + 1 := (Nat.sub_add_cancel hd0).symm
    have h1 : d 1 = (d 1 - 1) + 1 := (Nat.sub_add_cancel hd1).symm
    conv_rhs => rw [h0, h1, sec7d3_algDelta_iterate_succ, sec7d3_algDelta_iterate_succ]
    have hhX : hX = algebraMap S (envelopeAlg p I) h *
        algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) := by
      simp only [hX, map_mul,
        IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)]
    rw [hhX, Algebra.smul_def, Algebra.smul_def]
    have hexp : 1 + m + (d 0 + d 1 - 1 - m) = (d 0 - 1 + 1) + (d 1 - 1 + 1) := by omega
    have hpow : algebraMap S (envelopeAlg p I) h * algebraMap S (envelopeAlg p I) h ^ m *
        algebraMap S (envelopeAlg p I) h ^ (d 0 + d 1 - 1 - m) =
        algebraMap S (envelopeAlg p I) h ^ (d 0 - 1 + 1) *
          algebraMap S (envelopeAlg p I) h ^ (d 1 - 1 + 1) := by
      rw [← pow_succ', ← pow_add, ← pow_add, Nat.add_comm m 1, hexp]
    calc
      algebraMap S (envelopeAlg p I) h *
          algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
          (algebraMap S (envelopeAlg p I) h ^ m *
            (algebraMap (Sp p) (envelopeAlg p I) ((sec7d3_logPoly p m).coeff d) *
              (algebraMap S (envelopeAlg p I) h ^ (d 0 + d 1 - 1 - m) *
                jackson p I i ((sec7d3_algStep p I i)^[d 0 - 1] y) *
                algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
                jackson p I i ((sec7d3_algStep p I i)^[d 1 - 1] z))))
        = algebraMap (Sp p) (envelopeAlg p I) ((sec7d3_logPoly p m).coeff d) *
            ((algebraMap S (envelopeAlg p I) h * algebraMap S (envelopeAlg p I) h ^ m *
                algebraMap S (envelopeAlg p I) h ^ (d 0 + d 1 - 1 - m)) *
              algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
              jackson p I i ((sec7d3_algStep p I i)^[d 0 - 1] y) *
              algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
              jackson p I i ((sec7d3_algStep p I i)^[d 1 - 1] z)) := by ring
      _ = algebraMap (Sp p) (envelopeAlg p I) ((sec7d3_logPoly p m).coeff d) *
            (algebraMap S (envelopeAlg p I) h ^ (d 0 - 1 + 1) *
              algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
              jackson p I i ((sec7d3_algStep p I i)^[d 0 - 1] y) *
              (algebraMap S (envelopeAlg p I) h ^ (d 1 - 1 + 1) *
                algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i) *
                jackson p I i ((sec7d3_algStep p I i)^[d 1 - 1] z))) := by rw [hpow]; ring
  have hcancel : sec7d3_tildeTAlg p I m i (y * z) -
      (sec7d3_tildeTAlg p I m i y * z + y * sec7d3_tildeTAlg p I m i z) =
      (algebraMap S (envelopeAlg p I) h) ^ m * W := by
    refine Subtype.ext (sec7d3_ploc_cancel p _ (sec7d3_hX_ne_zero p i) ?_)
    have h1 := congrArg Subtype.val (heq_eval.trans hW.symm)
    simpa only [Subalgebra.coe_mul, hX, Subalgebra.coe_algebraMap] using h1
  rw [hcancel]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private theorem sec7d3_h_pow_m (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) :
    (algebraMap S (envelopeHPrec p I m) h) ^ m = 0 := by
  refine Subtype.ext (funext fun a ↦ ?_)
  change Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) a m)
    ((algebraMap S (envelopeAlg p I) h) ^ m) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem sec7d3_isUnit_natCast (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) :
    ∀ n : ℕ, n ≠ 0 →
      IsUnit ((n : ℕ) : Localization.Away (((p : ℕ) : envelopeHPrec p I m))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdvd : (p : ℕ) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk0 : k ≠ 0 := fun hk ↦ hn (by simp [hk])
      have hkn : k < (p : ℕ) * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) p.property.one_lt
      rw [Nat.cast_mul]
      refine IsUnit.mul ?_ (ih k hkn hk0)
      have hp : ((p : ℕ) : Localization.Away (((p : ℕ) : envelopeHPrec p I m))) =
          algebraMap (envelopeHPrec p I m) _ (((p : ℕ) : envelopeHPrec p I m)) :=
        (map_natCast _ _).symm
      rw [hp]
      exact IsLocalization.Away.algebraMap_isUnit _
    · have hdvdZ : ¬ ((p : ℕ) : ℤ) ∣ (n : ℤ) := fun h ↦ hdvd (Int.ofNat_dvd.mp h)
      have hu : IsUnit ((n : ℕ) : Sp p) := by
        simpa only [Int.cast_natCast] using isUnit_intCast_Sp p (n : ℤ) hdvdZ
      let φ : Sp p →+* Localization.Away (((p : ℕ) : envelopeHPrec p I m)) :=
        (algebraMap (envelopeHPrec p I m) _).comp
          ((rectSystem p (envelopeAlg p I) m).of.comp (algebraMap (Sp p) (envelopeAlg p I)))
      simpa only [map_natCast] using hu.map φ

private theorem sec7d3_isUnit_logUnit_abstract {E Erat : Type*}
    [CommRing E] [Algebra S E] [CommRing Erat] [Algebra E Erat]
    (m : ℕ) (hm : 1 ≤ m) (hhm : (algebraMap S E h) ^ m = 0) :
    IsUnit (∑ j ∈ Finset.range m, Ring.inverse (((j + 1 : ℕ) : Erat)) *
      (-(algebraMap E Erat (algebraMap S E h))) ^ j) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Finset.sum_range_succ']
  have h0 : Ring.inverse (((0 + 1 : ℕ) : Erat)) * (-(algebraMap E Erat (algebraMap S E h))) ^ 0 = 1 := by
    simp only [Nat.zero_add, Nat.cast_one, Ring.inverse_one, pow_zero, mul_one]
  rw [h0]
  set u : Erat := -(∑ j ∈ Finset.range m', Ring.inverse (((j + 1 + 1 : ℕ) : Erat)) *
      (-(algebraMap E Erat (algebraMap S E h))) ^ (j + 1))
  have hsum : (∑ j ∈ Finset.range m', Ring.inverse (((j + 1 + 1 : ℕ) : Erat)) *
      (-(algebraMap E Erat (algebraMap S E h))) ^ (j + 1)) + 1 = 1 - u := by
    simp only [u]; ring
  rw [hsum]
  have hu_dvd : -(algebraMap E Erat (algebraMap S E h)) ∣ u := by
    refine ⟨-(∑ j ∈ Finset.range m', Ring.inverse (((j + 1 + 1 : ℕ) : Erat)) *
      (-(algebraMap E Erat (algebraMap S E h))) ^ j), ?_⟩
    simp only [u, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  obtain ⟨w, hw⟩ := hu_dvd
  have hnil : u ^ (m' + 1) = 0 := by
    rw [hw, mul_pow, neg_pow, ← map_pow, hhm, map_zero, mul_zero, zero_mul]
  have hmul : (1 - u) * (∑ r ∈ Finset.range (m' + 1), u ^ r) = 1 := by
    rw [mul_comm, geom_sum_mul_neg, hnil, sub_zero]
  exact isUnit_iff_exists_inv.mpr ⟨∑ r ∈ Finset.range (m' + 1), u ^ r, hmul⟩

private theorem sec7d3_extend_deriv {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (s₀ : A) [IsLocalization.Away s₀ B]
    (D : A →+ B)
    (hLeib : ∀ a b : A, D (a * b) = algebraMap A B a * D b + algebraMap A B b * D a)
    (hs₀ : D s₀ = 0) :
    ∃ D' : Derivation ℤ B B, ∀ a : A, D' (algebraMap A B a) = D a := by
  let ι : A →+* B := algebraMap A B
  have hDpow_nat : ∀ k : ℕ, D (s₀ ^ k) = 0 := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      have h1 := hLeib 1 1
      rw [mul_one, map_one (algebraMap A B), one_mul] at h1
      have h2 : D 1 + 0 = D 1 + D 1 := by rw [add_zero]; exact h1
      exact (add_left_cancel h2).symm
    | succ k ih =>
      rw [pow_succ, hLeib, ih, hs₀, mul_zero, mul_zero, add_zero]
  have hDpow : ∀ s : Submonoid.powers s₀, D s = 0 := fun s ↦ by
    obtain ⟨k, hk⟩ := s.property
    rw [← hk]
    exact hDpow_nat k
  have hDmul_s : ∀ (s : Submonoid.powers s₀) (a : A), D ((s : A) * a) = ι s * D a := fun s a ↦ by
    rw [hLeib, hDpow s, mul_zero, add_zero]
  let u : Submonoid.powers s₀ → Bˣ := fun s ↦ (IsLocalization.map_units B s).unit
  have hu : ∀ s : Submonoid.powers s₀, (u s : B) = ι s :=
    fun s ↦ (IsLocalization.map_units B s).unit_spec
  have hwd : ∀ (x : B) (a b : A) (s t : Submonoid.powers s₀),
      x * ι s = ι a → x * ι t = ι b →
      (↑(u s)⁻¹ : B) * D a = (↑(u t)⁻¹ : B) * D b := by
    intro x a b s t hs ht
    have heq : ι ((t : A) * a) = ι ((s : A) * b) := by
      rw [map_mul, map_mul, ← hs, ← ht]; ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s₀) B).mp heq
    have hD := congrArg D hc
    rw [hDmul_s c, hDmul_s c, hDmul_s t, hDmul_s s] at hD
    have h1 : (u c : B) * ((u t : B) * D a) = (u c : B) * ((u s : B) * D b) := by
      simpa only [hu] using hD
    have h2 : (u t : B) * D a = (u s : B) * D b := by
      have := congrArg (fun z : B ↦ (↑(u c)⁻¹ : B) * z) h1
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
    have h3 := congrArg (fun z : B ↦ (↑(u s)⁻¹ : B) * ((↑(u t)⁻¹ : B) * z)) h2
    have hL : (↑(u s)⁻¹ : B) * ((↑(u t)⁻¹ : B) * ((u t : B) * D a)) = (↑(u s)⁻¹ : B) * D a := by
      rw [← mul_assoc (↑(u t)⁻¹ : B), Units.inv_mul, one_mul]
    have hR : (↑(u s)⁻¹ : B) * ((↑(u t)⁻¹ : B) * ((u s : B) * D b)) = (↑(u t)⁻¹ : B) * D b := by
      rw [mul_left_comm (↑(u t)⁻¹ : B), ← mul_assoc (↑(u s)⁻¹ : B), Units.inv_mul, one_mul]
    exact hL.symm.trans (h3.trans hR)
  let f : B → B := fun x ↦
    let h := IsLocalization.surj (Submonoid.powers s₀) x
    (↑(u h.choose.2)⁻¹ : B) * D h.choose.1
  have hf_eq : ∀ (x : B) (a : A) (s : Submonoid.powers s₀),
      x * ι s = ι a → f x = (↑(u s)⁻¹ : B) * D a := fun x a s hxs ↦
    hwd x _ a _ s (IsLocalization.surj (Submonoid.powers s₀) x).choose_spec hxs
  have hf_map : ∀ a : A, f (ι a) = D a := fun a ↦ by
    have h1 := hf_eq (ι a) a 1 (by simp [ι])
    have hu1 : (↑(u 1)⁻¹ : B) = 1 := by
      have hspec : (u 1 : B) = 1 := (hu 1).trans (map_one ι)
      have hmul := (u 1).mul_inv
      rw [hspec, one_mul] at hmul
      exact hmul
    rw [h1, hu1, one_mul]
  have hust : ∀ (s t : Submonoid.powers s₀),
      (↑(u (s * t))⁻¹ : B) = (↑(u s)⁻¹ : B) * (↑(u t)⁻¹ : B) := fun s t ↦ by
    have hspec : (u (s * t) : B) = (u s : B) * (u t : B) := by
      simp only [hu, Submonoid.coe_mul, map_mul]
    have hmul := (u (s * t)).mul_inv
    rw [hspec] at hmul
    have h3 := congrArg (fun z : B ↦ (↑(u s)⁻¹ : B) * ((↑(u t)⁻¹ : B) * z)) hmul
    rw [mul_one] at h3
    have hL : (↑(u s)⁻¹ : B) * ((↑(u t)⁻¹ : B) * ((u s : B) * (u t : B) * ↑(u (s * t))⁻¹)) =
        ↑(u (s * t))⁻¹ := by
      calc
        (↑(u s)⁻¹ : B) * ((↑(u t)⁻¹ : B) * ((u s : B) * (u t : B) * ↑(u (s * t))⁻¹))
          = ((↑(u s)⁻¹ : B) * (u s : B)) * ((↑(u t)⁻¹ : B) * (u t : B)) * ↑(u (s * t))⁻¹ := by ring
        _ = ↑(u (s * t))⁻¹ := by rw [Units.inv_mul, Units.inv_mul, one_mul, one_mul]
    exact hL.symm.trans h3
  have hf_add : ∀ x y : B, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers s₀) x
    obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers s₀) y
    have hst : (x + y) * ι (s * t : Submonoid.powers s₀) = ι ((t : A) * a + (s : A) * b) := by
      rw [Submonoid.coe_mul, map_add, map_mul, map_mul, map_mul]
      linear_combination ι t * hs + ι s * ht
    rw [hf_eq (x + y) ((t : A) * a + (s : A) * b) (s * t) hst, hf_eq x a s hs, hf_eq y b t ht,
      map_add, hDmul_s t, hDmul_s s, hust s t, ← hu t, ← hu s, mul_add]
    have hL : (↑(u s)⁻¹ : B) * (↑(u t)⁻¹ : B) * ((u t : B) * D a) = (↑(u s)⁻¹ : B) * D a := by
      calc
        (↑(u s)⁻¹ : B) * (↑(u t)⁻¹ : B) * ((u t : B) * D a)
          = (↑(u s)⁻¹ : B) * ((↑(u t)⁻¹ : B) * (u t : B)) * D a := by ring
        _ = (↑(u s)⁻¹ : B) * D a := by rw [Units.inv_mul, mul_one]
    have hR : (↑(u s)⁻¹ : B) * (↑(u t)⁻¹ : B) * ((u s : B) * D b) = (↑(u t)⁻¹ : B) * D b := by
      calc
        (↑(u s)⁻¹ : B) * (↑(u t)⁻¹ : B) * ((u s : B) * D b)
          = ((↑(u s)⁻¹ : B) * (u s : B)) * ((↑(u t)⁻¹ : B) * D b) := by ring
        _ = (↑(u t)⁻¹ : B) * D b := by rw [Units.inv_mul, one_mul]
    rw [hL, hR]
  have hf_leib : ∀ x y : B, f (x * y) = x * f y + y * f x := by
    intro x y
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers s₀) x
    obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers s₀) y
    have hst : (x * y) * ι (s * t : Submonoid.powers s₀) = ι (a * b) := by
      rw [Submonoid.coe_mul, map_mul, map_mul]
      calc
        x * y * (ι s * ι t) = (x * ι s) * (y * ι t) := by ring
        _ = ι a * ι b := by rw [hs, ht]
    rw [hf_eq (x * y) (a * b) (s * t) hst, hf_eq x a s hs, hf_eq y b t ht, hLeib a b, hust s t]
    have hx : x = ι a * (↑(u s)⁻¹ : B) := by
      have := congrArg (fun z : B ↦ z * (↑(u s)⁻¹ : B)) hs
      rw [mul_assoc, ← hu s, Units.mul_inv, mul_one] at this
      exact this
    have hy : y = ι b * (↑(u t)⁻¹ : B) := by
      have := congrArg (fun z : B ↦ z * (↑(u t)⁻¹ : B)) ht
      rw [mul_assoc, ← hu t, Units.mul_inv, mul_one] at this
      exact this
    rw [hx, hy]
    ring
  have hf_one : f 1 = 0 := by
    rw [← map_one ι, hf_map]
    exact hDpow 1
  let fAdd : B →+ B := AddMonoidHom.mk' f hf_add
  refine ⟨{ toFun := f
            map_add' := hf_add
            map_smul' := fun (z : ℤ) (x : B) ↦ by
              rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
              exact fAdd.map_zsmul z x
            map_one_eq_zero' := hf_one
            leibniz' := fun x y ↦ by
              simp only [smul_eq_mul]
              exact hf_leib x y },
    fun a ↦ hf_map a⟩

private theorem sec7d3_jackson_mul_X_ne (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (i j : Fin e) (hij : i ≠ j)
    (y : envelopeAlg p I) :
    jackson p I i (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X j) * y) =
      algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X j) *
        jackson p I i y := by
  refine Subtype.ext (sec7d3_ploc_cancel p _ (sec7d3_hX_ne_zero p i) ?_)
  have hXj : locScaling p i (algebraMap (MvPolynomial (Fin e) (Sp p))
      (Localization ((toricAmbient p e).denoms p)) (MvPolynomial.X j)) =
      algebraMap (MvPolynomial (Fin e) (Sp p)) _ (MvPolynomial.X j) := by
    dsimp only [locScaling]
    rw [IsLocalization.map_eq (denoms_le_comap_scaling p i), AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, scaling, MvPolynomial.aeval_X, ite_eq_right hij.symm]
  rw [jackson_spec, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul, hXj,
    Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  have hspec := jackson_spec p I i y
  linear_combination algebraMap (MvPolynomial (Fin e) (Sp p))
    (Localization ((toricAmbient p e).denoms p)) (MvPolynomial.X j) * hspec.symm

private theorem sec7d3_jacksonHPrec_mul_envX_ne (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (i j : Fin e) (hij : i ≠ j)
    (x : envelopeHPrec p I m) :
    jacksonHPrec p I m i (envX p m I j * x) = envX p m I j * jacksonHPrec p I m i x := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  have hmul : (envX p m I j * x).val a = Ideal.Quotient.mk _
      (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X j) * y) := by
    change (envX p m I j).val a * x.val a = _
    rw [← hy, map_mul]
    rfl
  rw [jacksonHPrec_spec p I m i _ a _ hmul, sec7d3_jackson_mul_X_ne p I i j hij y, map_mul]
  change _ = (envX p m I j).val a * (jacksonHPrec p I m i x).val a
  rw [jacksonHPrec_spec p I m i x a y hy.symm]
  rfl

private theorem sec7d3_jacksonHPrec_envX_self (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (i : Fin e) :
    jacksonHPrec p I m i (envX p m I i) = 1 := by
  have hpj : polyJackson p i (MvPolynomial.X i) = 1 := by
    have := sec7d3_isDomain_Sp p
    have hspec := polyJackson_spec p i (MvPolynomial.X i)
    rw [scaling, MvPolynomial.aeval_X, ite_eq_left rfl] at hspec
    have h1 : algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i *
        polyJackson p i (MvPolynomial.X i) =
        algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X i * 1 := by
      rw [hspec, mul_one, show (h : S) = Polynomial.X - 1 from rfl, map_sub, map_one,
        sub_mul, one_mul]
    exact mul_left_cancel₀ (sec7d3_hX_ne_zero p i) h1
  refine Subtype.ext (funext fun a ↦ ?_)
  rw [jacksonHPrec_spec p I m i (envX p m I i) a
    (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X i)) rfl,
    jackson_algebraMap, hpj, map_one, map_one]
  rfl

private theorem sec7d3_jacksonHPrec_envX_ne (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (i j : Fin e) (hij : i ≠ j) :
    jacksonHPrec p I m i (envX p m I j) = 0 := by
  have hpj : polyJackson p i (MvPolynomial.X j) = 0 := by
    have := sec7d3_isDomain_Sp p
    have hspec := polyJackson_spec p i (MvPolynomial.X j)
    rw [scaling, MvPolynomial.aeval_X, ite_eq_right hij.symm, sub_self] at hspec
    exact mul_left_cancel₀ (sec7d3_hX_ne_zero p i) (hspec.trans (mul_zero _).symm)
  refine Subtype.ext (funext fun a ↦ ?_)
  rw [jacksonHPrec_spec p I m i (envX p m I j) a
    (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X j)) rfl,
    jackson_algebraMap, hpj, map_zero, map_zero]
  rfl

private theorem sec7d3_jacksonHPrec_algebraMap (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (i : Fin e) (s : S) :
    jacksonHPrec p I m i (algebraMap S (envelopeHPrec p I m) s) = 0 := by
  have hp1 : jackson p I i 1 = 0 := by
    refine Subtype.ext (sec7d3_ploc_cancel p _ (sec7d3_hX_ne_zero p i) ?_)
    rw [jackson_spec, Subalgebra.coe_one, map_one, sub_self, Subalgebra.coe_zero, mul_zero]
  have h1 : jacksonHPrec p I m i 1 = 0 := by
    refine Subtype.ext (funext fun a ↦ ?_)
    rw [jacksonHPrec_spec p I m i 1 a 1 rfl, hp1, map_zero]
    rfl
  rw [← mul_one (algebraMap S (envelopeHPrec p I m) s), ← Algebra.smul_def,
    LinearMap.map_smul, h1, smul_zero]

private def sec7d3_graphStep (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (t : Fin e) :
    envelopeHPrec p I m →+ envelopeHPrec p I m :=
  AddMonoidHom.mk' (fun y ↦ envX p m I t * jacksonHPrec p I m t y) fun y₁ y₂ ↦ by
    rw [map_add, mul_add]

private theorem sec7d3_tildeT_comm (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (t k : Fin e) (htk : t ≠ k)
    (b : envelopeHPrec p I m) (a c : ℕ) :
    jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a]
      (jacksonHPrec p I m k ((⇑(sec7d3_graphStep p I m k))^[c] b))) =
      jacksonHPrec p I m k ((⇑(sec7d3_graphStep p I m k))^[c]
        (jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a] b))) := by
  have hcomm_step_j : ∀ (j₁ j₂ : Fin e), j₁ ≠ j₂ → ∀ n (x : envelopeHPrec p I m),
      jacksonHPrec p I m j₁ ((⇑(sec7d3_graphStep p I m j₂))^[n] x) =
        (⇑(sec7d3_graphStep p I m j₂))^[n] (jacksonHPrec p I m j₁ x) := by
    intro j₁ j₂ hne n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change jacksonHPrec p I m j₁ (envX p m I j₂ * jacksonHPrec p I m j₂ _) =
        envX p m I j₂ * jacksonHPrec p I m j₂ _
      rw [sec7d3_jacksonHPrec_mul_envX_ne p I m j₁ j₂ hne,
        jacksonHPrec_commute p I m j₁ j₂, ih]
  have hcomm_step_step : ∀ (n₁ n₂ : ℕ) (x : envelopeHPrec p I m),
      (⇑(sec7d3_graphStep p I m t))^[n₁] ((⇑(sec7d3_graphStep p I m k))^[n₂] x) =
        (⇑(sec7d3_graphStep p I m k))^[n₂] ((⇑(sec7d3_graphStep p I m t))^[n₁] x) := by
    intro n₁
    induction n₁ with
    | zero => intro n₂ x; rfl
    | succ n₁ ih =>
      intro n₂ x
      rw [Function.iterate_succ_apply', ih]
      have hstep1 : ∀ (y : envelopeHPrec p I m),
          sec7d3_graphStep p I m t ((⇑(sec7d3_graphStep p I m k))^[n₂] y) =
            (⇑(sec7d3_graphStep p I m k))^[n₂] (sec7d3_graphStep p I m t y) := by
        induction n₂ with
        | zero => intro y; rfl
        | succ n₂ ih2 =>
          intro y
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih2]
          change envX p m I t * jacksonHPrec p I m t (envX p m I k * jacksonHPrec p I m k _) =
            envX p m I k * jacksonHPrec p I m k (envX p m I t * jacksonHPrec p I m t _)
          rw [sec7d3_jacksonHPrec_mul_envX_ne p I m t k htk,
            sec7d3_jacksonHPrec_mul_envX_ne p I m k t (Ne.symm htk),
            jacksonHPrec_commute p I m t k, mul_left_comm]
      exact (hstep1 ((⇑(sec7d3_graphStep p I m t))^[n₁] x)).trans
        (Function.iterate_succ_apply' (⇑(sec7d3_graphStep p I m t)) n₁ x ▸ rfl)
  calc
    jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a]
        (jacksonHPrec p I m k ((⇑(sec7d3_graphStep p I m k))^[c] b)))
      = jacksonHPrec p I m t (jacksonHPrec p I m k
          ((⇑(sec7d3_graphStep p I m t))^[a] ((⇑(sec7d3_graphStep p I m k))^[c] b))) := by
          rw [hcomm_step_j k t (Ne.symm htk) a]
    _ = jacksonHPrec p I m k (jacksonHPrec p I m t
          ((⇑(sec7d3_graphStep p I m k))^[c] ((⇑(sec7d3_graphStep p I m t))^[a] b))) := by
          rw [hcomm_step_step a c, jacksonHPrec_commute p I m t k]
    _ = jacksonHPrec p I m k ((⇑(sec7d3_graphStep p I m k))^[c]
          (jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a] b))) := by
          rw [hcomm_step_j t k htk c]

private def sec7d3_tildeTE (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (t : Fin e) (x : envelopeHPrec p I m) :
    envelopeHPrec p I m :=
  let φSp : Sp p →+* envelopeHPrec p I m :=
    (rectSystem p (envelopeAlg p I) m).of.comp (algebraMap (Sp p) (envelopeAlg p I))
  ∑ a ∈ Finset.range m,
    φSp (sec7d3_spCoeff p m a) * ((-algebraMap S (envelopeHPrec p I m) h) ^ a *
      jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a] x))

private theorem sec7d3_tildeTE_leib (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) (t : Fin e)
    (b c : envelopeHPrec p I m) :
    sec7d3_tildeTE p I m t (b * c) =
      sec7d3_tildeTE p I m t b * c + b * sec7d3_tildeTE p I m t c := by
  have htilde_val : ∀ (x : envelopeHPrec p I m) (n : ℕ) (y : envelopeAlg p I),
      x.val n = Ideal.Quotient.mk _ y →
      (sec7d3_tildeTE p I m t x).val n = Ideal.Quotient.mk _ (sec7d3_tildeTAlg p I m t y) := by
    intro x n y hy
    have hstep_val : ∀ (a : ℕ), ((⇑(sec7d3_graphStep p I m t))^[a] x).val n =
        Ideal.Quotient.mk _ ((sec7d3_algStep p I t)^[a] y) := by
      intro a
      induction a with
      | zero => exact hy
      | succ a ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hval : (sec7d3_graphStep p I m t ((⇑(sec7d3_graphStep p I m t))^[a] x)).val n =
            hPrecToRect p I m n
              (envX p m I t * jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a] x)) := rfl
        have hX : hPrecToRect p I m n (envX p m I t) =
            Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n m)
              (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.X t)) := rfl
        have hJ : hPrecToRect p I m n
            (jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a] x)) =
            Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n m)
              (jackson p I t ((sec7d3_algStep p I t)^[a] y)) :=
          jacksonHPrec_spec p I m t _ n _ ih
        rw [hval, map_mul, hX, hJ, ← map_mul]
        rfl
    have hsum_val : ∀ (s : Finset ℕ) (f : ℕ → envelopeHPrec p I m),
        (∑ a ∈ s, f a).val n = ∑ a ∈ s, (f a).val n :=
      fun s f ↦ map_sum (hPrecToRect p I m n) f s
    simp only [sec7d3_tildeTE, sec7d3_tildeTAlg, hsum_val, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let φSp : Sp p →+* envelopeHPrec p I m :=
      (rectSystem p (envelopeAlg p I) m).of.comp (algebraMap (Sp p) (envelopeAlg p I))
    have hterm :
        (φSp (sec7d3_spCoeff p m a) *
          (((-algebraMap S (envelopeHPrec p I m) h) ^ a) *
            jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a] x))).val n =
        hPrecToRect p I m n
          (φSp (sec7d3_spCoeff p m a) *
            (((-algebraMap S (envelopeHPrec p I m) h) ^ a) *
              jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a] x))) := rfl
    have hc : hPrecToRect p I m n (φSp (sec7d3_spCoeff p m a)) =
        Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n m)
          (algebraMap (Sp p) (envelopeAlg p I) (sec7d3_spCoeff p m a)) := rfl
    have hh : hPrecToRect p I m n (algebraMap S (envelopeHPrec p I m) h) =
        Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n m)
          (algebraMap S (envelopeAlg p I) h) := rfl
    have hhneg : hPrecToRect p I m n (-algebraMap S (envelopeHPrec p I m) h) =
        -Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n m)
          (algebraMap S (envelopeAlg p I) h) := by
      rw [← hh]
      exact eq_neg_of_add_eq_zero_left
        (((hPrecToRect p I m n).map_add' _ _).symm.trans
          (by rw [neg_add_cancel]; exact (hPrecToRect p I m n).map_zero'))
    have hmk_neg : Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n m)
        (-algebraMap S (envelopeAlg p I) h) =
        -Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n m)
          (algebraMap S (envelopeAlg p I) h) :=
      eq_neg_of_add_eq_zero_left (by rw [← map_add, neg_add_cancel, map_zero])
    have hJ : hPrecToRect p I m n
        (jacksonHPrec p I m t ((⇑(sec7d3_graphStep p I m t))^[a] x)) =
        Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n m)
          (jackson p I t ((sec7d3_algStep p I t)^[a] y)) :=
      jacksonHPrec_spec p I m t _ n _ (hstep_val a)
    rw [hterm, map_mul, map_mul, map_pow, hc, hhneg, hJ, Algebra.smul_def,
      map_mul, map_mul, map_pow, hmk_neg]
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b.val n)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (c.val n)
  have hbc : (b * c).val n = Ideal.Quotient.mk _ (y * z) := by
    change b.val n * c.val n = _
    rw [← hy, ← hz, map_mul]
  rw [htilde_val (b * c) n (y * z) hbc]
  change Ideal.Quotient.mk _ (sec7d3_tildeTAlg p I m t (y * z)) =
    (sec7d3_tildeTE p I m t b).val n * c.val n + b.val n * (sec7d3_tildeTE p I m t c).val n
  rw [htilde_val b n y hy.symm, htilde_val c n z hz.symm, ← hy, ← hz,
    ← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq]
  have hmem := sec7d3_tildeTAlg_leibniz p I m t y z
  have hle : Ideal.span {(algebraMap S (envelopeAlg p I) h) ^ m} ≤
      rectIdeal p (envelopeAlg p I) n m :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  exact hle hmem

private theorem sec7d3_exists_graphDerivative_abstract
    {E Erat : Type} [CommRing E] [Algebra S E] [CommRing Erat] [Algebra E Erat]
    (p : Nat.Primes) [IsLocalization.Away (((p : ℕ) : E)) Erat]
    {e : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (hhm : (algebraMap S E h) ^ m = 0)
    (hUnitNat : ∀ n : ℕ, n ≠ 0 → IsUnit ((n : ℕ) : Erat))
    (nabla : Fin e → E →+ E)
    (ex : Fin e → E)
    (poly : MvPolynomial (Fin e) S →+* E)
    (hpolyC : ∀ s : S, poly (MvPolynomial.C s) = algebraMap S E s)
    (hpolyX : ∀ j : Fin e, poly (MvPolynomial.X j) = ex j)
    (hNablaS : ∀ (t : Fin e) (s : S), nabla t (algebraMap S E s) = 0)
    (hNablaSelf : ∀ t : Fin e, nabla t (ex t) = 1)
    (hNablaNe : ∀ t j : Fin e, t ≠ j → nabla t (ex j) = 0)
    (hComm : ∀ (t k : Fin e), t ≠ k → ∀ (b : E) (a c : ℕ),
      nabla t ((fun y ↦ ex t * nabla t y)^[a] (nabla k ((fun y ↦ ex k * nabla k y)^[c] b))) =
      nabla k ((fun y ↦ ex k * nabla k y)^[c] (nabla t ((fun y ↦ ex t * nabla t y)^[a] b))))
    (hTLeib : ∀ (t : Fin e) (b c : E),
      let step := fun y : E ↦ ex t * nabla t y
      let T : E → Erat := fun x ↦ ∑ a ∈ Finset.range m,
        Ring.inverse (((a + 1 : ℕ) : Erat)) * (-(algebraMap E Erat (algebraMap S E h))) ^ a *
          algebraMap E Erat (nabla t (step^[a] x))
      T (b * c) = algebraMap E Erat b * T c + algebraMap E Erat c * T b) :
    let ι : E →+* Erat := algebraMap E Erat
    ∃ D : Fin e → Erat → Erat,
      (∀ t x y, D t (x + y) = D t x + D t y) ∧
      (∀ t, D t 1 = 0) ∧
      (∀ t x y, D t (x * y) = x * D t y + y * D t x) ∧
      (∀ t k x, D t (D k x) = D k (D t x)) ∧
      (∀ t (b : MvPolynomial (Fin e) S),
        D t (ι (poly b)) = ι (poly (MvPolynomial.pderiv t b))) ∧
      ∀ t (b : E),
        (∑ j ∈ Finset.range m, Ring.inverse (((j + 1 : ℕ) : Erat)) *
            (-(ι (algebraMap S E h))) ^ j) * D t (ι b) =
          ∑ a ∈ Finset.range m, Ring.inverse (((a + 1 : ℕ) : Erat)) *
            (-(ι (algebraMap S E h))) ^ a *
            ι (nabla t ((fun y ↦ ex t * nabla t y)^[a] b)) := by
  intro ι
  let L : Erat := ∑ j ∈ Finset.range m,
    Ring.inverse (((j + 1 : ℕ) : Erat)) * (-(ι (algebraMap S E h))) ^ j
  have hL : IsUnit L := sec7d3_isUnit_logUnit_abstract m hm hhm
  let step : Fin e → E →+ E := fun t ↦
    AddMonoidHom.mk' (fun y ↦ ex t * nabla t y) fun y₁ y₂ ↦ by rw [map_add, mul_add]
  let T : Fin e → E →+ Erat := fun t ↦
    AddMonoidHom.mk' (fun b ↦ ∑ a ∈ Finset.range m,
      Ring.inverse (((a + 1 : ℕ) : Erat)) * (-(ι (algebraMap S E h))) ^ a *
        ι (nabla t ((⇑(step t))^[a] b))) fun b₁ b₂ ↦ by
      simp only [iterate_map_add, map_add, mul_add, Finset.sum_add_distrib]
  have hT_algS : ∀ (t : Fin e) (s : S), T t (algebraMap S E s) = 0 := by
    intro t s
    simp only [T, AddMonoidHom.mk'_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hj0 : nabla t ((⇑(step t))^[a] (algebraMap S E s)) = 0 := by
      cases a with
      | zero => exact hNablaS t s
      | succ a =>
        rw [Function.iterate_succ_apply]
        have hstep0 : step t (algebraMap S E s) = 0 := by
          simp only [step, AddMonoidHom.mk'_apply, hNablaS, mul_zero]
        rw [hstep0]
        have hzero : ∀ k, (⇑(step t))^[k] 0 = 0 := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
        rw [hzero a, map_zero]
    rw [hj0, map_zero, mul_zero]
  have hD_exists : ∀ t : Fin e,
      ∃ Dt : Derivation ℤ Erat Erat, ∀ b : E, Dt (ι b) = (↑hL.unit⁻¹ : Erat) * T t b := by
    intro t
    let D0 : E →+ Erat := (DistribSMul.toAddMonoidHom Erat (↑hL.unit⁻¹ : Erat)).comp (T t)
    refine sec7d3_extend_deriv (((p : ℕ) : E)) D0 ?_ ?_
    · intro b c
      simp only [D0, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, smul_eq_mul]
      have hleib := hTLeib t b c
      change (↑hL.unit⁻¹ : Erat) * T t (b * c) =
        ι b * ((↑hL.unit⁻¹ : Erat) * T t c) + ι c * ((↑hL.unit⁻¹ : Erat) * T t b)
      rw [show T t (b * c) = ι b * T t c + ι c * T t b from hleib]
      ring
    · simp only [D0, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, smul_eq_mul]
      have hTp : T t ((p : ℕ) : E) = 0 := by
        have hpS : ((p : ℕ) : E) = algebraMap S E ((p : ℕ) : S) := (map_natCast _ _).symm
        rw [hpS]
        exact hT_algS t ((p : ℕ) : S)
      rw [hTp, mul_zero]
  choose D hD using hD_exists
  have hD_algS : ∀ (t : Fin e) (s : S), D t (ι (algebraMap S E s)) = 0 := fun t s ↦ by
    rw [hD t, hT_algS t, mul_zero]
  have hD_unit_inv : ∀ (t : Fin e) (u : Eratˣ), D t (u : Erat) = 0 →
      D t (↑u⁻¹ : Erat) = 0 := by
    intro t u hu
    have h1 := (D t).leibniz (u : Erat) (↑u⁻¹ : Erat)
    rw [Units.mul_inv, Derivation.map_one_eq_zero, hu, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero] at h1
    have h2 := congrArg (fun z : Erat ↦ (↑u⁻¹ : Erat) * z) h1.symm
    rw [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h2
    exact h2
  have hD_nat : ∀ (t : Fin e) (n : ℕ), D t ((n : ℕ) : Erat) = 0 := fun t n ↦ by
    have : ((n : ℕ) : Erat) = algebraMap ℤ Erat (n : ℤ) := by simp
    rw [this, Derivation.map_algebraMap]
  have hD_inv_nat : ∀ (t : Fin e) (n : ℕ), n ≠ 0 →
      D t (Ring.inverse ((n : ℕ) : Erat)) = 0 := fun t n hn ↦ by
    have hu := hUnitNat n hn
    rw [← hu.unit_spec, Ring.inverse_unit]
    exact hD_unit_inv t hu.unit (by rw [hu.unit_spec]; exact hD_nat t n)
  have hD_h_pow : ∀ (t : Fin e) (a : ℕ), D t ((-(ι (algebraMap S E h))) ^ a) = 0 := by
    intro t a
    rw [neg_pow, ← map_pow, ← map_pow]
    have : (-1 : Erat) ^ a * ι (algebraMap S E (h ^ a)) =
        algebraMap ℤ Erat ((-1 : ℤ) ^ a) * ι (algebraMap S E (h ^ a)) := by simp
    rw [this, (D t).leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_algebraMap,
      hD_algS t, mul_zero, mul_zero, add_zero]
  have hD_L : ∀ t : Fin e, D t L = 0 := by
    intro t
    simp only [L, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(D t).leibniz, smul_eq_mul, smul_eq_mul, hD_inv_nat t (j + 1) (Nat.succ_ne_zero j),
      hD_h_pow t j, mul_zero, mul_zero, add_zero]
  have hD_Linv : ∀ t : Fin e, D t (↑hL.unit⁻¹ : Erat) = 0 := fun t ↦
    hD_unit_inv t hL.unit (by rw [hL.unit_spec]; exact hD_L t)
  have hD_const_mul : ∀ (t : Fin e) (c x : Erat), D t c = 0 →
      D t (c * x) = c * D t x := fun t c x hc ↦ by
    rw [(D t).leibniz, smul_eq_mul, smul_eq_mul, hc, mul_zero, add_zero]
  refine ⟨fun t x ↦ D t x, fun t x y ↦ (D t).map_add x y, fun t ↦ (D t).map_one_eq_zero,
    fun t x y ↦ by simpa only [smul_eq_mul] using (D t).leibniz x y, ?_, ?_, ?_⟩
  · intro t k x
    by_cases htk : t = k
    · subst htk; rfl
    · have hcomm_ι : ∀ b : E, D t (D k (ι b)) = D k (D t (ι b)) := by
        intro b
        have hexpand : ∀ (u v : Fin e),
            D u (D v (ι b)) = (↑hL.unit⁻¹ : Erat) * (↑hL.unit⁻¹ : Erat) *
              ∑ c ∈ Finset.range m, ∑ a ∈ Finset.range m,
                Ring.inverse (((c + 1 : ℕ) : Erat)) * Ring.inverse (((a + 1 : ℕ) : Erat)) *
                (-(ι (algebraMap S E h))) ^ c * (-(ι (algebraMap S E h))) ^ a *
                ι (nabla u ((⇑(step u))^[a] (nabla v ((⇑(step v))^[c] b)))) := by
          intro u v
          rw [hD v, hD_const_mul u _ _ (hD_Linv u)]
          simp only [T, AddMonoidHom.mk'_apply, map_sum]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hcoeff0 : D u (Ring.inverse (((c + 1 : ℕ) : Erat)) *
              (-(ι (algebraMap S E h))) ^ c) = 0 := by
            rw [(D u).leibniz, smul_eq_mul, smul_eq_mul,
              hD_inv_nat u (c + 1) (Nat.succ_ne_zero c), hD_h_pow u c, mul_zero, mul_zero,
              add_zero]
          rw [hD_const_mul u _ _ hcoeff0, hD u]
          simp only [T, AddMonoidHom.mk'_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
        rw [hexpand t k, hexpand k t]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have hc := hComm t k htk b a c
        change Ring.inverse (((c + 1 : ℕ) : Erat)) * Ring.inverse (((a + 1 : ℕ) : Erat)) *
            (-(ι (algebraMap S E h))) ^ c * (-(ι (algebraMap S E h))) ^ a *
            ι (nabla t ((fun y ↦ ex t * nabla t y)^[a]
              (nabla k ((fun y ↦ ex k * nabla k y)^[c] b)))) =
          Ring.inverse (((a + 1 : ℕ) : Erat)) * Ring.inverse (((c + 1 : ℕ) : Erat)) *
            (-(ι (algebraMap S E h))) ^ a * (-(ι (algebraMap S E h))) ^ c *
            ι (nabla k ((fun y ↦ ex k * nabla k y)^[c]
              (nabla t ((fun y ↦ ex t * nabla t y)^[a] b))))
        rw [hc]
        ring
      obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((p : ℕ) : E)) x
      have hDs : ∀ u : Fin e, D u (ι s) = 0 := by
        intro u
        obtain ⟨r, hr⟩ := s.property
        have hs_eq : (s : E) = ((p : ℕ) : E) ^ r := hr.symm
        rw [hs_eq, map_pow, map_natCast]
        have : ((p : ℕ) : Erat) ^ r = algebraMap ℤ Erat (((p : ℕ) : ℤ) ^ r) := by simp
        rw [this, Derivation.map_algebraMap]
      have hmul : ∀ (u v : Fin e), D u (D v x) * ι s = D u (D v (ι b)) := fun u v ↦ by
        rw [← hs, mul_comm x (ι s), hD_const_mul v _ _ (hDs v),
          hD_const_mul u _ _ (hDs u), mul_comm]
      have hu_s := IsLocalization.map_units Erat s
      have heq : D t (D k x) * ι s = D k (D t x) * ι s := by
        rw [hmul t k, hmul k t, hcomm_ι b]
      exact (IsUnit.mul_left_inj hu_s).mp heq
  · intro t b
    have hDX_self : D t (ι (ex t)) = 1 := by
      rw [hD t]
      have hTself : T t (ex t) = L := by
        have hiter : ∀ k : ℕ, (⇑(step t))^[k] (ex t) = ex t := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih]
            simp only [step, AddMonoidHom.mk'_apply, hNablaSelf, mul_one]
        simp only [T, AddMonoidHom.mk'_apply, L]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hiter a, hNablaSelf, map_one, mul_one]
      rw [hTself]
      exact (congrArg (fun z : Erat ↦ (↑hL.unit⁻¹ : Erat) * z) hL.unit_spec.symm).trans
        (Units.inv_mul hL.unit)
    have hDX_ne : ∀ j : Fin e, j ≠ t → D t (ι (ex j)) = 0 := by
      intro j hjt
      rw [hD t]
      have hTne : T t (ex j) = 0 := by
        simp only [T, AddMonoidHom.mk'_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hj0 : nabla t ((⇑(step t))^[a] (ex j)) = 0 := by
          cases a with
          | zero => exact hNablaNe t j hjt.symm
          | succ a =>
            rw [Function.iterate_succ_apply]
            have hstep0 : step t (ex j) = 0 := by
              simp only [step, AddMonoidHom.mk'_apply, hNablaNe t j hjt.symm, mul_zero]
            rw [hstep0]
            have hzero : ∀ k, (⇑(step t))^[k] 0 = 0 := fun k ↦ by
              induction k with
              | zero => rfl
              | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
            rw [hzero a, map_zero]
        rw [hj0, map_zero, mul_zero]
      rw [hTne, mul_zero]
    dsimp only
    induction b using MvPolynomial.induction_on with
    | C s =>
      rw [hpolyC s, hD_algS t s, MvPolynomial.pderiv_C, map_zero, map_zero]
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, hp₁, hp₂]
    | mul_X p₁ j hp₁ =>
      rw [map_mul, map_mul, (D t).leibniz, smul_eq_mul, smul_eq_mul, hp₁, hpolyX j,
        MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul, hpolyX j]
      by_cases hjt : j = t
      · subst hjt
        rw [hDX_self, MvPolynomial.pderiv_X_self, map_one, map_one]
        ring
      · rw [hDX_ne j hjt, MvPolynomial.pderiv_X_of_ne hjt, map_zero, map_zero]
        ring
  · intro t b
    dsimp only
    rw [hD t, ← mul_assoc]
    have hLmul : L * (↑hL.unit⁻¹ : Erat) = 1 :=
      (congrArg (fun z : Erat ↦ z * (↑hL.unit⁻¹ : Erat)) hL.unit_spec.symm).trans
        (Units.mul_inv hL.unit)
    change L * (↑hL.unit⁻¹ : Erat) * T t b = _
    rw [hLmul, one_mul]
    rfl

private theorem sec7d3_graphT_leib_abstract
    {E Erat : Type} [CommRing E] [Algebra S E] [CommRing Erat] [Algebra E Erat]
    (p : Nat.Primes) (m : ℕ)
    (hUnitNat : ∀ n : ℕ, n ≠ 0 → IsUnit ((n : ℕ) : Erat))
    (φSp : Sp p →+* E)
    (nabla : E → E) (step : E → E) (tildeT : E → E)
    (htildeT_eq : ∀ x : E, tildeT x = ∑ a ∈ Finset.range m,
      φSp (sec7d3_spCoeff p m a) * ((-algebraMap S E h) ^ a * nabla (step^[a] x)))
    (htildeT_leib : ∀ b c : E, tildeT (b * c) = tildeT b * c + b * tildeT c)
    (b c : E) :
    let ι : E →+* Erat := algebraMap E Erat
    let T : E → Erat := fun x ↦ ∑ a ∈ Finset.range m,
      Ring.inverse (((a + 1 : ℕ) : Erat)) * (-(ι (algebraMap S E h))) ^ a *
        ι (nabla (step^[a] x))
    T (b * c) = ι b * T c + ι c * T b := by
  intro ι T
  have hpm_inv : ∀ a < m, ((p : ℕ) : Erat) ^ m * Ring.inverse (((a + 1 : ℕ) : Erat)) =
      ι (φSp (sec7d3_spCoeff p m a)) := by
    intro a ha
    have hu := hUnitNat (a + 1) (Nat.succ_ne_zero a)
    refine (IsUnit.mul_right_inj hu).mp ?_
    have h1 : (((a + 1 : ℕ) : Erat) * (((p : ℕ) : Erat) ^ m *
        Ring.inverse (((a + 1 : ℕ) : Erat)))) = ((p : ℕ) : Erat) ^ m := by
      rw [mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
    have h2 : (((a + 1 : ℕ) : Erat) * ι (φSp (sec7d3_spCoeff p m a))) =
        ((p : ℕ) : Erat) ^ m := by
      have hnat : ((a + 1 : ℕ) : Erat) = ι (φSp ((a + 1 : ℕ) : Sp p)) := by
        simp only [map_natCast]
      rw [hnat, ← map_mul, ← map_mul, sec7d3_spCoeff_spec p m a ha, map_pow, map_pow,
        map_natCast, map_natCast]
    exact h1.trans h2.symm
  have hpmT : ∀ x : E, ((p : ℕ) : Erat) ^ m * T x = ι (tildeT x) := by
    intro x
    rw [htildeT_eq x]
    simp only [T, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← mul_assoc, ← mul_assoc, hpm_inv a (Finset.mem_range.mp ha), map_mul, map_mul,
      map_pow, map_neg, mul_assoc]
  have hpmu : IsUnit (((p : ℕ) : Erat) ^ m) := (hUnitNat p p.property.ne_zero).pow m
  refine (IsUnit.mul_right_inj hpmu).mp ?_
  rw [hpmT (b * c), htildeT_leib b c, map_add, map_mul, map_mul, mul_add,
    mul_left_comm _ (ι b), mul_left_comm _ (ι c), hpmT c, hpmT b]
  ring

private theorem sec7d3_exists_graphDerivative_aux (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ) :
    let E := envelopeHPrec p I m
    let Erat := Localization.Away (((p : ℕ) : E))
    let ι : E →+* Erat := algebraMap E Erat
    ∃ D : Fin e → Derivation ℤ Erat Erat,
      (∀ t k x, D t (D k x) = D k (D t x)) ∧
      (∀ t (b : MvPolynomial (Fin e) S),
        D t (ι ((rectSystem p (envelopeAlg p I) m).of
          (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (toSp p _ b)))) =
        ι ((rectSystem p (envelopeAlg p I) m).of
          (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)
            (toSp p _ (MvPolynomial.pderiv t b))))) ∧
      ∀ t (b : E),
        (∑ j ∈ Finset.range m, Ring.inverse (((j + 1 : ℕ) : Erat)) *
            (-(ι (algebraMap S E h))) ^ j) * D t (ι b) =
          ∑ a ∈ Finset.range m, Ring.inverse (((a + 1 : ℕ) : Erat)) *
            (-(ι (algebraMap S E h))) ^ a *
            ι (jacksonHPrec p I m t
              ((fun y ↦ envX p m I t * jacksonHPrec p I m t y)^[a] b)) := by
  intro E Erat ι
  rcases eq_or_ne m 0 with rfl | hm0
  · have h10 : (1 : E) = 0 := by
      simpa only [pow_zero] using sec7d3_h_pow_m p I 0
    have _ : Subsingleton E := subsingleton_of_zero_eq_one h10.symm
    have _ : Subsingleton Erat := Unique.instSubsingleton
    exact ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ Subsingleton.elim _ _⟩
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let poly : MvPolynomial (Fin e) S →+* E :=
      (rectSystem p (envelopeAlg p I) m).of.comp
        ((algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)).comp (toSp p e).toRingHom)
    obtain ⟨D, hadd, hone, hleib, hcomm, hpoly, hlog⟩ :=
      sec7d3_exists_graphDerivative_abstract (E := E) (Erat := Erat) p m hm
        (sec7d3_h_pow_m p I m)
        (sec7d3_isUnit_natCast p I m)
        (fun t ↦ (jacksonHPrec p I m t).toAddMonoidHom)
        (envX p m I)
        poly
        (fun s ↦ by
          show (rectSystem p (envelopeAlg p I) m).of
            (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)
              (toSp p e (MvPolynomial.C s))) =
            algebraMap S (envelopeHPrec p I m) s
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
            ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)]
          rfl)
        (fun j ↦ by
          show (rectSystem p (envelopeAlg p I) m).of
            (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)
              (toSp p e (MvPolynomial.X j))) =
            envX p m I j
          rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
          rfl)
        (fun t s ↦ sec7d3_jacksonHPrec_algebraMap p I m t s)
        (fun t ↦ sec7d3_jacksonHPrec_envX_self p I m t)
        (fun t j hne ↦ sec7d3_jacksonHPrec_envX_ne p I m t j hne)
        (fun t k htk b a c ↦ sec7d3_tildeT_comm p I m t k htk b a c)
        (fun t b c ↦ sec7d3_graphT_leib_abstract (E := E) (Erat := Erat) p m
          (sec7d3_isUnit_natCast p I m)
          ((rectSystem p (envelopeAlg p I) m).of.comp (algebraMap (Sp p) (envelopeAlg p I)))
          (fun y ↦ jacksonHPrec p I m t y)
          (fun y ↦ envX p m I t * jacksonHPrec p I m t y)
          (sec7d3_tildeTE p I m t)
          (fun _ ↦ rfl)
          (sec7d3_tildeTE_leib p I m t)
          b c)
    let D' : Fin e → Derivation ℤ Erat Erat := fun t ↦
      { toFun := D t
        map_add' := hadd t
        map_smul' := fun (z : ℤ) (x : Erat) ↦ by
          rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
          exact (AddMonoidHom.mk' (D t) (hadd t)).map_zsmul z x
        map_one_eq_zero' := hone t
        leibniz' := fun x y ↦ by
          change D t (x * y) = x • D t y + y • D t x
          simpa only [smul_eq_mul] using hleib t x y }
    exact ⟨D', fun t k x ↦ hcomm t k x, fun t b ↦ hpoly t b, fun t b ↦ hlog t b⟩

end Sec7d3GraphDeriv

variable (p : Nat.Primes) (m : ℕ)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete Lemma A.7.3.10, p. 580, `lem:i7-graph-derivative`, displays (A.7.3.6)–(A.7.3.7), with its proof.
At precision `hᵐ` and after inverting `p`, the Jackson operators of a relative graph recover
commuting ordinary derivations `∂_t` of `E_{p,m}(P, I)[1/p]`, one for each variable `t` (base or
fiber), which are `∂/∂t` on polynomial coefficients and satisfy (7.3.6), written after multiplying
by the unit `log(1+h)/h = ∑_{j<m} (−h)ʲ/(j+1)`:
`(log(1+h)/h) ∂_t(b) = ∑_{a<m} (−h)ᵃ/(a+1) ∇_{q,t}((t∇_{q,t})ᵃ b)`.
Deviation: the conjugate (7.3.7) of the base Jackson operator under inverse Taylor is a consequence
of (7.3.6) and is not stated separately. -/
theorem exists_graphDerivative (P : RelPres F) :
    let E := envelopeHPrec p (P.idealAt p) m
    let Erat := Localization.Away (((p : ℕ) : E))
    let ι : E →+* Erat := algebraMap E Erat
    ∃ D : Fin (d + P.n) → Derivation ℤ Erat Erat,
      (∀ t k x, D t (D k x) = D k (D t x)) ∧
      (∀ t (b : P[d + P.n]),
        D t (ι ((rectSystem p (envelopeAlg p (P.idealAt p)) m).of
          (algebraMap Pₚ[d + P.n] (envelopeAlg p (P.idealAt p)) (toSp p _ b)))) =
        ι ((rectSystem p (envelopeAlg p (P.idealAt p)) m).of
          (algebraMap Pₚ[d + P.n] (envelopeAlg p (P.idealAt p))
            (toSp p _ (MvPolynomial.pderiv t b))))) ∧
      ∀ t (b : E),
        (∑ j ∈ Finset.range m, Ring.inverse (((j + 1 : ℕ) : Erat)) *
            (-(ι (algebraMap S E h))) ^ j) * D t (ι b) =
          ∑ a ∈ Finset.range m, Ring.inverse (((a + 1 : ℕ) : Erat)) *
            (-(ι (algebraMap S E h))) ^ a *
            ι (jacksonHPrec p (P.idealAt p) m t
              ((fun y ↦ envX p m (P.idealAt p) t * jacksonHPrec p (P.idealAt p) m t y)^[a] b)) :=
  sec7d3_exists_graphDerivative_aux p (P.idealAt p) m

section Sec7d3BaseOp

private theorem sec7d3_jacksonComplex_d {k : ℕ} {A : Type} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (comm : ∀ i j, Function.Commute (D i) (D j)) (r : ℕ) :
    (ADII.jacksonComplex D comm).d r (r + 1) = ModuleCat.ofHom (ADII.jacksonDifferential D r) :=
  CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
    (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin k) → A))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential D b)) r

private theorem sec7d3_envelopeHPrecMap_val (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I m) (a : ℕ) (y : envelopeAlg p I)
    (hy : x.val a = Ideal.Quotient.mk _ y) :
    (envelopeHPrecMap p I ι I' hI m x).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val a) = _
  rw [hy]
  rfl

private theorem sec7d3_envelopeHPrecMap_jackson (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (i : Fin e) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I' hI m (jacksonHPrec p I m i x) =
      jacksonHPrec p I' m (ι i) (envelopeHPrecMap p I ι I' hI m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec7d3_envelopeHPrecMap_val p I ι I' hI m _ a _ (jacksonHPrec_spec p I m i x a y hy.symm),
    jacksonHPrec_spec p I' m (ι i) _ a _ (sec7d3_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson]

private theorem sec7d3_relVars_castAdd {d n n' : ℕ} (v : Fin n ↪ Fin n') (i : Fin d) :
    relVars v (Fin.castAdd n i) = Fin.castAdd n' i := by
  simp only [relVars, Function.Embedding.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Function.Embedding.sumMap, Function.Embedding.coeFn_mk,
    Sum.map_inl, Function.Embedding.refl_apply, finSumFinEquiv_apply_left]

private theorem sec7d3_compLeft_comm {k : ℕ} {A : Type} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (φ : A →ₗ[S] A) (hφ : ∀ j, Function.Commute φ (D j))
    (r : ℕ) (x : (Fin r ↪o Fin k) → A) :
    ADII.jacksonDifferential D r (LinearMap.pi (fun J ↦ φ.comp (LinearMap.proj J)) x) =
      LinearMap.pi (fun J ↦ φ.comp (LinearMap.proj J)) (ADII.jacksonDifferential D r x) := by
  funext I
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hφ (I j)]

end Sec7d3BaseOp

/-- Paper: Complete Lemma A.7.3.11, p. 580, with its proof ("the Jackson operator `∇_{q,Tᵢ}` ... is a cochain map
of abelian groups on the relative complex and commutes with every graph inclusion"). The base
Jackson operator in the `Tᵢ`-direction commutes with the relative Jackson operators, so it is a
cochain endomorphism of the relative complex. -/
theorem exists_relBaseOp (p : Nat.Primes) (m : ℕ) (P : RelPres F) (i : Fin d) :
    ∃ N : relEntry p m P ⟶ relEntry p m P,
      ∀ r (x : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) (J : Fin r ↪o Fin P.n),
      ((N.f r).hom x : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) J = jacksonHPrec p (P.idealAt p) m (Fin.castAdd P.n i) (x J) := by
  refine ⟨CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (LinearMap.pi fun J ↦
      (jacksonHPrec p (P.idealAt p) m (Fin.castAdd P.n i)).comp (LinearMap.proj J)))
    fun r ↦ ?_, fun _ _ _ ↦ rfl⟩
  dsimp only [relEntry]
  rw [sec7d3_jacksonComplex_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (sec7d3_compLeft_comm _ _ (fun j ↦ jacksonHPrec_commute p (P.idealAt p) m _ _) r x).symm)

/-- Paper: Complete Lemma A.7.3.11, p. 580. The base operator on a relative graph. -/
def relBaseOp (p : Nat.Primes) (m : ℕ) (P : RelPres F) (i : Fin d) : relEntry p m P ⟶ relEntry p m P :=
  (exists_relBaseOp p m P i).choose

/-- Paper: Complete Lemma A.7.3.11, p. 580. `relBaseOp` acts coefficientwise by `∇_{q,Tᵢ}`. -/
theorem relBaseOp_spec (p : Nat.Primes) (m : ℕ) (P : RelPres F) (i : Fin d) (r : ℕ)
    (x : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) (J : Fin r ↪o Fin P.n) :
    (((relBaseOp p m P i).f r).hom x : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) J =
      jacksonHPrec p (P.idealAt p) m (Fin.castAdd P.n i) (x J) :=
  (exists_relBaseOp p m P i).choose_spec r x J

/-- Paper: Complete proof of Lemma A.7.3.11, p. 580 ("commutes with every graph inclusion, since all such
inclusions fix the single copy of `T`"). -/
theorem relBaseOp_natural (p : Nat.Primes) (m : ℕ) {P P' : RelPres F} (f : P.Hom P') (i : Fin d) :
    relBaseOp p m P i ≫ relFace p m f = relFace p m f ≫ relBaseOp p m P' i := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ?_
  simp only [HomologicalComplex.comp_f]
  refine ModuleCat.hom_ext ?_
  dsimp only [ModuleCat.hom_comp]
  refine LinearMap.ext fun x ↦ ?_
  classical
  have _ : Finite (Fin r ↪o Fin P.n) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (Fin r ↪o Fin P.n) := Fintype.ofFinite _
  let x' : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m := x
  let e : (Fin r ↪o Fin P.n) → ((relEntry p m P).X r) :=
    fun J ↦ (fun I ↦ if I = J then x' J else 0 :
      (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
  have hx : x = ∑ J : Fin r ↪o Fin P.n, e J := by
    funext I
    change x' I = (∑ J : Fin r ↪o Fin P.n, (fun K ↦ if K = J then x' J else 0)) I
    rw [Finset.sum_apply]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hx]
  simp only [LinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  funext K
  have hL : (((relBaseOp p m P i).f r).hom (e J) :
      (Fin r ↪o Fin P.n) → _) =
      fun I ↦ if I = J then jacksonHPrec p (P.idealAt p) m (Fin.castAdd P.n i) (x' J) else 0 := by
    funext I
    rw [relBaseOp_spec]
    split_ifs <;> simp only [map_zero]
  rw [hL, relFace_spec, relBaseOp_spec p m P' i r (((relFace p m f).f r).hom (e J)) K,
    relFace_spec, LinearMap.map_smul, sec7d3_envelopeHPrecMap_jackson, sec7d3_relVars_castAdd]

end Taylor

/-! ### Proposition 7.3.12: the relative `q`-connection -/

section GaussManin

/-- Paper: Complete Proposition A.7.3.12, p. 581 ("Its specialization is the ordinary Gauss–Manin connection").
The derivation `∂ᵢ = ∂/∂Tᵢ` of `R` extended from the étale coordinates: reduction modulo `h` of the
Jackson derivative of the base frame on constants. -/
@[expose] def baseDerivative (F : ZFrame d R) (i : Fin d) : R →+ R :=
  (constAug R).toAddMonoidHom.comp
    ((F.lift.partialOp i).toAddMonoidHom.comp (constIncl R).toAddMonoidHom)

/-- Paper: Complete Proposition A.7.3.12, p. 581 ("Its specialization is the ordinary Gauss–Manin connection").
A `q`-connection on `M` specializes under `red : M → P` to the operators `gm`: there is a
`q`-connection `C` for the coordinates `F` with `red ∘ Dᵢ = gmᵢ ∘ red`. -/
@[expose] def Specializes (F : ZFrame d R) {M P : Type} [AddCommGroup M] [Module Ah(R) M]
    [AddCommGroup P] (red : M → P) (gm : Fin d → P →+ P) : Prop :=
  ∃ C : QConnection F M, ∀ i v, red (C.D i v) = gm i (red v)

section Sec7d3GaussManin

private theorem sec7d3_hIdeal_map {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] (f : A →ₐ[S] T) :
    (hIdeal(A)).map f.toRingHom = hIdeal(T) := by
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x : T ↦ Ideal.span {x}) (f.commutes h)

private theorem sec7d3_hCompletion_complete {A : Type*} [CommRing A] [Algebra S A] :
    IsAdicComplete (hIdeal(hat(A))) (hat(A)) := by
  let i := IsScalarTower.toAlgHom S A (hat(A))
  rw [← sec7d3_hIdeal_map i]
  change IsAdicComplete ((hIdeal(A)).map (algebraMap A (hat(A)))) (hat(A))
  rw [IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem sec7d3_hIdeal_le_jacobson (R : Type) [CommRing R] :
    hIdeal(Ah(R)) ≤ Ring.jacobson Ah(R) :=
  @IsAdicComplete.le_jacobson Ah(R) _ (hIdeal(Ah(R))) (sec7d3_hCompletion_complete (A := S ⊗[ℤ] R))

private theorem sec7d3_constAug_constIncl (R : Type) [CommRing R] (r : R) :
    constAug R (constIncl R r) = r := by
  change (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
    (fun _ _ ↦ Commute.all _ _)) ((1 : S) ⊗ₜ[ℤ] r) = r
  simp only [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, one_mul]

private theorem sec7d3_constAug_h (R : Type) [CommRing R] :
    constAug R (algebraMap S Ah(R) h) = 0 := by
  rw [IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) Ah(R)]
  change (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
    (fun _ _ ↦ Commute.all _ _)) (algebraMap S (S ⊗[ℤ] R) h) = 0
  simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    show (h : S) = Polynomial.X - 1 from rfl, map_sub, Polynomial.aeval_X, sub_self]

private theorem sec7d3_ker_constAug (R : Type) [CommRing R] :
    RingHom.ker (constAug R) = hIdeal(Ah(R)) := by
  let f : S ⊗[ℤ] R →+* R :=
    (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
      (fun _ _ ↦ Commute.all _ _)).toRingHom
  have hmk : ∀ x : S ⊗[ℤ] R, Ideal.Quotient.mk (hIdeal(S ⊗[ℤ] R)) x =
      Ideal.Quotient.mk (hIdeal(S ⊗[ℤ] R)) ((1 : S) ⊗ₜ[ℤ] f x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, TensorProduct.tmul_add, map_add, hx, hy]
    | tmul s r =>
      symm
      rw [Ideal.Quotient.eq]
      have haev : Polynomial.aeval (1 : R) s = ((Polynomial.eval 1 s : ℤ) : R) := by
        induction s using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, Polynomial.eval_add, Int.cast_add, ha, hb]
        | monomial n a =>
          simp only [Polynomial.aeval_monomial, one_pow, mul_one, Polynomial.eval_monomial,
            eq_intCast]
      have hdvd : (h : S) ∣ s - Polynomial.C (Polynomial.eval 1 s) := by
        change Polynomial.X - Polynomial.C 1 ∣ s - Polynomial.C (Polynomial.eval 1 s)
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      have hfx : f (s ⊗ₜ[ℤ] r) = (Polynomial.eval 1 s : ℤ) • r := by
        simp only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply, haev, zsmul_eq_mul]
      have hsub : (1 : S) ⊗ₜ[ℤ] f (s ⊗ₜ[ℤ] r) - s ⊗ₜ[ℤ] r =
          algebraMap S (S ⊗[ℤ] R) h * (-q ⊗ₜ[ℤ] r) := by
        rw [hfx, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, ← TensorProduct.sub_tmul]
        have hC : ((Polynomial.eval 1 s : ℤ) : S) = Polynomial.C (Polynomial.eval 1 s) :=
          (map_intCast (Polynomial.C (R := ℤ)) _).symm
        have h1 : ((Polynomial.eval 1 s : ℤ) : S) - s = h * (-q) := by
          rw [hC, mul_neg, ← hq]
          ring
        rw [h1, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        calc
          (h * -q) ⊗ₜ[ℤ] r = (h * -q) ⊗ₜ[ℤ] ((1 : R) * r) := by rw [one_mul]
          _ = (h ⊗ₜ[ℤ] (1 : R)) * (-q ⊗ₜ[ℤ] r) :=
            (Algebra.TensorProduct.tmul_mul_tmul h (-q) (1 : R) r).symm
      rw [hsub]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hker_eval : RingHom.ker (AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R))).toRingHom =
      hIdeal(Ah(R)) := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _)]
    exact sec7d3_hIdeal_map (IsScalarTower.toAlgHom S (S ⊗[ℤ] R) Ah(R))
  ext x
  rw [RingHom.mem_ker, ← hker_eval, RingHom.mem_ker]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) x)
  have hval : constAug R x = f y := by
    dsimp only [constAug, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hy]
    rfl
  rw [hval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hy]
  constructor
  · intro hfy
    rw [hmk y, hfy, TensorProduct.tmul_zero, map_zero]
  · intro hy0
    have hyI : y ∈ hIdeal(S ⊗[ℤ] R) := Ideal.Quotient.eq_zero_iff_mem.mp hy0
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hyI
    rw [map_mul]
    have hfh : f (algebraMap S (S ⊗[ℤ] R) h) = 0 := by
      simp only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one,
        show (h : S) = Polynomial.X - 1 from rfl, map_sub, Polynomial.aeval_X, sub_self]
    rw [hfh, mul_zero]

private theorem sec7d3_mem_hIdeal_smul_iff {R : Type} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module Ah(R) M] (N : Submodule Ah(R) M) (x : M) :
    x ∈ hIdeal(Ah(R)) • N ↔ ∃ y ∈ N, algebraMap S Ah(R) h • y = x := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr n hn
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      exact ⟨c • n, N.smul_mem c hn, by rw [← mul_smul, mul_comm]⟩
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, N.add_mem hy₁ hy₂, smul_add _ _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hy

private def sec7d3_unitMap {R : Type} [CommRing R] (M : ModuleCat.{0} Ah(R)) :
    M →ₗ[Ah(R)] (ModuleCat.restrictScalars (constAug R)).obj
      ((ModuleCat.extendScalars (constAug R)).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app M).hom

private def sec7d3_quotObj {R : Type} [CommRing R] (M : ModuleCat.{0} Ah(R)) : ModuleCat.{0} R :=
  @ModuleCat.of R _ (M ⧸ (hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M))) _
    (Module.compHom _ (constIncl R))

private def sec7d3_quotSub {R : Type} [CommRing R] (N : ModuleCat.{0} R)
    (S_im : Submodule R N) : ModuleCat.{0} R :=
  ModuleCat.of R (N ⧸ S_im)

private theorem sec7d3_unit_surjective {R : Type} [CommRing R] (M : ModuleCat.{0} Ah(R)) :
    Function.Surjective (sec7d3_unitMap M) := by
  let S_im : Submodule R ((ModuleCat.extendScalars (constAug R)).obj M) :=
    { carrier := Set.range (fun x : M ↦ (sec7d3_unitMap M x :
        (ModuleCat.extendScalars (constAug R)).obj M))
      zero_mem' := ⟨0, map_zero (sec7d3_unitMap M)⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add (sec7d3_unitMap M) x y⟩
      smul_mem' := by
        rintro r _ ⟨x, rfl⟩
        refine ⟨constIncl R r • x, ?_⟩
        exact ((sec7d3_unitMap M).map_smul (constIncl R r) x).trans (by
          change constAug R (constIncl R r) • (sec7d3_unitMap M x :
            (ModuleCat.extendScalars (constAug R)).obj M) = _
          rw [sec7d3_constAug_constIncl]
          rfl) }
  let q : (ModuleCat.extendScalars (constAug R)).obj M ⟶
      sec7d3_quotSub ((ModuleCat.extendScalars (constAug R)).obj M) S_im :=
    ConcreteCategory.ofHom S_im.mkQ
  have hq0 : (ModuleCat.extendRestrictScalarsAdj (constAug R)).homEquiv M _ q = 0 := by
    rw [Adjunction.homEquiv_unit]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    change S_im.mkQ (sec7d3_unitMap M x) = 0
    exact (Submodule.Quotient.mk_eq_zero S_im).mpr ⟨x, rfl⟩
  have hq : q = 0 :=
    ((ModuleCat.extendRestrictScalarsAdj (constAug R)).homEquiv M _).injective
      (hq0.trans (by rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]))
  intro w
  have hw : S_im.mkQ (w : (ModuleCat.extendScalars (constAug R)).obj M) = 0 := by
    have h := congrArg (fun g : (ModuleCat.extendScalars (constAug R)).obj M ⟶
        sec7d3_quotSub ((ModuleCat.extendScalars (constAug R)).obj M) S_im ↦
        g.hom (w : (ModuleCat.extendScalars (constAug R)).obj M)) hq
    simp only [ModuleCat.hom_zero] at h
    exact h
  exact (Submodule.Quotient.mk_eq_zero S_im).mp hw

private theorem sec7d3_unit_ker {R : Type} [CommRing R] (M : ModuleCat.{0} Ah(R)) :
    LinearMap.ker (sec7d3_unitMap M) = hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M) := by
  refine le_antisymm ?_ ?_
  · let mkQ_B : M →ₗ[Ah(R)] (ModuleCat.restrictScalars (constAug R)).obj (sec7d3_quotObj M) :=
      { toFun := fun x ↦ (Submodule.Quotient.mk x : M ⧸ (hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M)))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun b x ↦ by
          change (Submodule.Quotient.mk (b • x) :
              M ⧸ (hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M))) =
            (Submodule.Quotient.mk (constIncl R (constAug R b) • x) :
              M ⧸ (hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M)))
          rw [Submodule.Quotient.eq, ← sub_smul]
          have hker : b - constIncl R (constAug R b) ∈ hIdeal(Ah(R)) := by
            rw [← sec7d3_ker_constAug R, RingHom.mem_ker, map_sub, sec7d3_constAug_constIncl,
              sub_self]
          exact Submodule.smul_mem_smul hker trivial }
    let mkQ_hom : M ⟶ (ModuleCat.restrictScalars (constAug R)).obj (sec7d3_quotObj M) :=
      ConcreteCategory.ofHom mkQ_B
    let ψ : (ModuleCat.extendScalars (constAug R)).obj M ⟶ sec7d3_quotObj M :=
      ((ModuleCat.extendRestrictScalarsAdj (constAug R)).homEquiv M (sec7d3_quotObj M)).symm
        mkQ_hom
    have hψ : ((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app M) ≫
        (ModuleCat.restrictScalars (constAug R)).map ψ = mkQ_hom := by
      have h := ((ModuleCat.extendRestrictScalarsAdj (constAug R)).homEquiv M
        (sec7d3_quotObj M)).apply_symm_apply mkQ_hom
      rw [Adjunction.homEquiv_unit] at h
      exact h
    intro x hx
    have h0 : mkQ_B x = 0 := by
      have h1 := congrArg (fun g : M ⟶ (ModuleCat.restrictScalars (constAug R)).obj
          (sec7d3_quotObj M) ↦ g.hom x) hψ
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
      change mkQ_hom.hom x = 0
      rw [← h1]
      have hux : sec7d3_unitMap M x = 0 := LinearMap.mem_ker.mp hx
      change ((ModuleCat.restrictScalars (constAug R)).map ψ).hom (sec7d3_unitMap M x) = 0
      rw [hux, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  · intro x hx
    rw [sec7d3_mem_hIdeal_smul_iff] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rw [LinearMap.mem_ker, (sec7d3_unitMap M).map_smul]
    change constAug R (algebraMap S Ah(R) h) • (sec7d3_unitMap M y :
      (ModuleCat.extendScalars (constAug R)).obj M) = 0
    rw [sec7d3_constAug_h, zero_smul]

private theorem sec7d3_equiv_of_mod_h {R : Type} [CommRing R]
    (M N : ModuleCat.{0} Ah(R))
    [Module.Finite Ah(R) M] [Module.Projective Ah(R) M]
    [Module.Finite Ah(R) N] [Module.Projective Ah(R) N]
    (e_bar : (ModuleCat.extendScalars (constAug R)).obj M ≅
      (ModuleCat.extendScalars (constAug R)).obj N) :
    Nonempty (M ≃ₗ[Ah(R)] N) := by
  let uM := sec7d3_unitMap M
  let uN := sec7d3_unitMap N
  let g : M →ₗ[Ah(R)] (ModuleCat.restrictScalars (constAug R)).obj
      ((ModuleCat.extendScalars (constAug R)).obj N) :=
    (((ModuleCat.restrictScalars (constAug R)).map e_bar.hom).hom).comp uM
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property uN g (sec7d3_unit_surjective N)
  have hφ_surj : Function.Surjective φ := by
    have htop : (⊤ : Submodule Ah(R) N) ≤ LinearMap.range φ ⊔ hIdeal(Ah(R)) • ⊤ := by
      intro y _
      have he_surj : Function.Surjective e_bar.hom.hom :=
        fun z ↦ ⟨e_bar.inv.hom z, congrArg (fun k ↦ k.hom z) e_bar.inv_hom_id⟩
      obtain ⟨w, hw⟩ := he_surj (uN y)
      obtain ⟨x, hx⟩ := sec7d3_unit_surjective M w
      have hdiff : y - φ x ∈ LinearMap.ker uN := by
        rw [LinearMap.mem_ker, map_sub]
        have hφx : uN (φ x) = g x := LinearMap.congr_fun hφ x
        rw [hφx]
        have h1 : (uN y : (ModuleCat.extendScalars (constAug R)).obj N) =
            e_bar.hom.hom (uM x : (ModuleCat.extendScalars (constAug R)).obj M) := by
          rw [hx, hw]
        exact sub_eq_zero.mpr h1
      rw [sec7d3_unit_ker N] at hdiff
      have hy : y = φ x + (y - φ x) := (add_sub_cancel _ _).symm
      rw [hy]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ hdiff
    have hrange : (⊤ : Submodule Ah(R) N) ≤ LinearMap.range φ :=
      Submodule.le_of_le_smul_of_le_jacobson (Module.Finite.fg_top)
        (sec7d3_hIdeal_le_jacobson R) htop
    exact LinearMap.range_eq_top.mp (top_le_iff.mp hrange)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ LinearMap.id hφ_surj
  have hfs : ∀ y : N, φ (s y) = y := fun y ↦ LinearMap.congr_fun hs y
  have hK_fg : (LinearMap.ker φ).FG := by
    let pK : M →ₗ[Ah(R)] LinearMap.ker φ :=
      { toFun := fun x ↦ ⟨x - s (φ x), by rw [LinearMap.mem_ker, map_sub, hfs, sub_self]⟩
        map_add' := fun x y ↦ Subtype.ext (by
          change (x + y) - s (φ (x + y)) = (x - s (φ x)) + (y - s (φ y))
          rw [map_add, map_add]; abel)
        map_smul' := fun c x ↦ Subtype.ext (by
          change c • x - s (φ (c • x)) = c • (x - s (φ x))
          rw [map_smul, map_smul, smul_sub]) }
    have hpK : LinearMap.range ((LinearMap.ker φ).subtype.comp pK) = LinearMap.ker φ := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact (pK y).property
      · intro hx
        refine ⟨x, ?_⟩
        change x - s (φ x) = x
        rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
    rw [← hpK, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ah(R)) (M := M)).map _
  have hK_le : LinearMap.ker φ ≤ hIdeal(Ah(R)) • LinearMap.ker φ := by
    intro x hx
    have huMx : uM x = 0 := by
      have hg0 : g x = 0 := by
        have h1 : uN (φ x) = g x := LinearMap.congr_fun hφ x
        rw [← h1, LinearMap.mem_ker.mp hx, map_zero]
      have hinv := congrArg ((ModuleCat.restrictScalars (constAug R)).map e_bar.inv).hom hg0
      rw [map_zero] at hinv
      change (uM x : (ModuleCat.extendScalars (constAug R)).obj M) = 0
      exact (congrArg (fun k ↦ k.hom (uM x)) e_bar.hom_inv_id).symm.trans hinv
    have hxI : x ∈ hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M) := by
      rw [← sec7d3_unit_ker M]; exact huMx
    rw [sec7d3_mem_hIdeal_smul_iff] at hxI
    obtain ⟨y, -, rfl⟩ := hxI
    rw [sec7d3_mem_hIdeal_smul_iff]
    refine ⟨y - s (φ y), ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hfs, sub_self]
    · rw [smul_sub, ← map_smul, ← map_smul, LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  have hφ_inj : Function.Injective φ :=
    LinearMap.ker_eq_bot.mp (Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ hK_fg hK_le
      (sec7d3_hIdeal_le_jacobson R))
  exact ⟨LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

private def sec7d3_transport_qconn {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    {M N : Type} [AddCommGroup M] [Module Ah(R) M] [AddCommGroup N] [Module Ah(R) N]
    (e : M ≃ₗ[Ah(R)] N) (C : QConnection F M) : QConnection F N where
  D i := e.toLinearMap.toAddMonoidHom.comp ((C.D i).comp e.symm.toLinearMap.toAddMonoidHom)
  comm i j v := by
    change e (C.D i (e.symm (e (C.D j (e.symm v))))) = e (C.D j (e.symm (e (C.D i (e.symm v)))))
    rw [e.symm_apply_apply, e.symm_apply_apply, C.comm]
  leibniz i f v := by
    change e (C.D i (e.symm (f • v))) =
      F.lift.partialOp i f • v + F.lift.shift i f • e (C.D i (e.symm v))
    rw [map_smul, C.leibniz, map_add, map_smul, map_smul, e.apply_symm_apply]

private theorem sec7d3_partial_h {e : ℕ} {B : Type} [CommRing B] [Algebra S B]
    (E : Masullo.ADII.EtaleFrame e B) (i : Fin e) :
    E.partialOp i (algebraMap S hat(B) h) = 0 := by
  refine E.ht_regular i ?_
  beta_reduce
  rw [E.partial_difference, AlgHom.commutes, sub_self, mul_zero]

private theorem sec7d3_constAug_shift {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i : Fin d) (b : Ah(R)) :
    constAug R (F.lift.shift i b) = constAug R b := by
  have hdiff := congrArg (constAug R) (F.lift.partial_difference i b)
  rw [map_mul, map_mul, map_sub, sec7d3_constAug_h, zero_mul, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff.symm

private theorem sec7d3_specialize_qconn {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (M : ModuleCat.{0} Ah(R)) (P : ModuleCat.{0} R)
    (ι : (ModuleCat.extendScalars (constAug R)).obj M ≅ P)
    (C : QConnection F M) :
    ∃ gm : Fin d → P →+ P,
      Specializes F (fun v ↦ (((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app M ≫
        (ModuleCat.restrictScalars (constAug R)).map ι.hom).hom v : P)) gm ∧
      (∀ i k v, gm i (gm k v) = gm k (gm i v)) ∧
      ∀ i (r : R) v, gm i (r • v) = baseDerivative F i r • v + r • gm i v := by
  let red : M →+ P :=
    { toFun := fun v ↦ (((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app M ≫
        (ModuleCat.restrictScalars (constAug R)).map ι.hom).hom v : P)
      map_zero' := map_zero _
      map_add' := fun x y ↦ map_add _ x y }
  have hred_eq : ∀ v : M, red v = ι.hom.hom (sec7d3_unitMap M v) := fun _ ↦ rfl
  have hred_smul : ∀ (b : Ah(R)) (v : M), red (b • v) = constAug R b • red v := fun b v ↦
    (((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app M ≫
      (ModuleCat.restrictScalars (constAug R)).map ι.hom).hom).map_smul b v
  have hred_surj : Function.Surjective red := by
    intro w
    obtain ⟨z, hz⟩ := sec7d3_unit_surjective M (ι.inv.hom w)
    refine ⟨z, ?_⟩
    rw [hred_eq, hz]
    exact congrArg (fun k ↦ k.hom w) ι.inv_hom_id
  have hred_ker : ∀ x : M, red x = 0 ↔ x ∈ hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M) := by
    intro x
    rw [← sec7d3_unit_ker M, LinearMap.mem_ker, hred_eq]
    constructor
    · intro hx
      have h1 : ι.inv.hom (ι.hom.hom (sec7d3_unitMap M x :
          (ModuleCat.extendScalars (constAug R)).obj M)) = 0 := by
        rw [hx, map_zero]
      exact (congrArg (fun k : (ModuleCat.extendScalars (constAug R)).obj M ⟶ _ ↦
        k.hom (sec7d3_unitMap M x : (ModuleCat.extendScalars (constAug R)).obj M))
        ι.hom_inv_id).symm.trans h1
    · intro hx
      have h0 : ((ModuleCat.restrictScalars (constAug R)).map ι.hom).hom (sec7d3_unitMap M x) = 0 := by
        rw [hx, map_zero]
      exact h0
  have hCD_ker : ∀ (i : Fin d) (x : M), red x = 0 → red (C.D i x) = 0 := by
    intro i x hx
    rw [hred_ker] at hx ⊢
    rw [sec7d3_mem_hIdeal_smul_iff] at hx ⊢
    obtain ⟨y, -, rfl⟩ := hx
    refine ⟨C.D i y, trivial, ?_⟩
    rw [C.leibniz, sec7d3_partial_h F.lift i, zero_smul, zero_add, AlgHom.commutes]
  have hCD_wd : ∀ (i : Fin d) (x₁ x₂ : M), red x₁ = red x₂ → red (C.D i x₁) = red (C.D i x₂) := by
    intro i x₁ x₂ h12
    have hsub : red (x₁ - x₂) = 0 := by rw [map_sub, h12, sub_self]
    have hd := hCD_ker i (x₁ - x₂) hsub
    rw [map_sub, map_sub, sub_eq_zero] at hd
    exact hd
  let gm : Fin d → P →+ P := fun i ↦
    AddMonoidHom.mk' (fun w ↦ red (C.D i (hred_surj w).choose)) fun w₁ w₂ ↦ by
      rw [← map_add, ← map_add]
      refine hCD_wd i _ _ ?_
      rw [map_add, (hred_surj (w₁ + w₂)).choose_spec, (hred_surj w₁).choose_spec,
        (hred_surj w₂).choose_spec]
  have hgm_red : ∀ (i : Fin d) (v : M), gm i (red v) = red (C.D i v) := fun i v ↦
    hCD_wd i (hred_surj (red v)).choose v (hred_surj (red v)).choose_spec
  refine ⟨gm, ⟨C, fun i v ↦ (hgm_red i v).symm⟩, ?_, ?_⟩
  · intro i k w
    obtain ⟨v, rfl⟩ := hred_surj w
    rw [hgm_red k v, hgm_red i (C.D k v), hgm_red i v, hgm_red k (C.D i v), C.comm]
  · intro i r w
    obtain ⟨v, rfl⟩ := hred_surj w
    have hr : r • red v = red (constIncl R r • v) := by
      rw [hred_smul, sec7d3_constAug_constIncl]
    rw [hr, hgm_red i, C.leibniz, map_add, hred_smul, hred_smul, sec7d3_constAug_shift,
      sec7d3_constAug_constIncl, hgm_red i]
    rfl

end Sec7d3GaussManin

/-- Paper: Complete Proposition A.7.3.12, p. 581, `prop:scholze-gauss-manin`, with its proof. For the
relative complex of Theorem 7.3.6 and `X/R` proper smooth with finite projective de Rham cohomology,
each `H_qʲ(X/R)` carries a flat `q`-connection for the étale coordinates `F` (`QConnection F`), and
it specializes (`Specializes`) along the derived specialization `H_qʲ(X/R) → R ⊗_B H_qʲ(X/R) ≅ Pʲ`
(through a reduction isomorphism `ι` as in Proposition 7.3.8) to a flat ordinary connection
`gm` on `Pʲ`: commuting additive operators with `gmᵢ(rv) = ∂ᵢ(r)v + r gmᵢ(v)`.
Deviation: this statement does not identify `gm` with the Gauss–Manin connection (the
`dTᵢ`-component of the connecting map); that identification is the separate statement
`scholze_gauss_manin_comparison` (`Masullo.AppendixA.Relative.GaussManinComparison`), and the
Gauss–Manin connection on `Hʲ_dR(X/R)` itself is `relative_gauss_manin`
(`Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Corollary`). -/
theorem scholze_gauss_manin (F : ZFrame d R) :
    ∃ K Knat, IsRelConstruction F K ∧ IsRelativeComplexModel F K Knat ∧ ProperProjective Knat ∧
      ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f],
        (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧ Module.Projective R (relDeRhamCoh f i)) →
        ∀ j : ℤ, ∃ (ι : (ModuleCat.extendScalars (constAug R)).obj (relCoh f Knat j) ≅
            relDeRhamCoh f j) (gm : Fin d → relDeRhamCoh f j →+ relDeRhamCoh f j),
          Specializes F (fun v ↦ (((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app _ ≫
            (ModuleCat.restrictScalars (constAug R)).map ι.hom).hom v : relDeRhamCoh f j)) gm ∧
          (∀ i k v, gm i (gm k v) = gm k (gm i v)) ∧
          ∀ i (r : R) v, gm i (r • v) = baseDerivative F i r • v + r • gm i v := by
  obtain ⟨K, Knat, hRel, hMod, -, -, hPP⟩ := scholze_relative_projectivity F
  obtain ⟨_, Knat', -, hPP', hConn⟩ := Masullo.ADII.Scholze.exists_relativeComplex_connection F
  refine ⟨K, Knat, hRel, hMod, hPP, ?_⟩
  intro X f _ _ hFP j
  obtain ⟨hFin, hProj, ⟨ι⟩⟩ := hPP X f hFP j
  obtain ⟨hFin', hProj', ⟨ι'⟩⟩ := hPP' X f hFP j
  obtain ⟨C'⟩ := hConn X f j
  obtain ⟨e⟩ := sec7d3_equiv_of_mod_h (relCoh f Knat' j) (relCoh f Knat j) (ι' ≪≫ ι.symm)
  obtain ⟨gm, hSpec, hComm, hLeib⟩ :=
    sec7d3_specialize_qconn F (relCoh f Knat j) (relDeRhamCoh f j) ι
      (sec7d3_transport_qconn e C')
  exact ⟨ι, gm, hSpec, hComm, hLeib⟩

/-- Paper: Complete Proposition A.7.3.12, p. 581. Joint non-vacuity witness on a one-dimensional base (applicable
to the polynomial coordinate `ZFrame.polynomial 1` of `ℤ[t]`): there are a relative construction with
a model, `X = Spec R` over itself (proper, with finite projective de Rham cohomology), and a
`q`-connection on `H_q⁰` whose operator is nonzero. -/
theorem scholze_gauss_manin_witness {R : Type} [CommRing R] [Nontrivial R] (F : ZFrame 1 R) :
    let f := 𝟙 (Spec (CommRingCat.of R))
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ADII.Higher.ChainAlgebra (CommRingCat.of Ah(R)))
      (Knat : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
      (C : QConnection F (relCoh (R := R) f Knat 0)),
      IsRelConstruction F K ∧ IsRelativeComplexModel F K Knat ∧ ProperProjective Knat ∧ IsProper f ∧
      (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧ Module.Projective R (relDeRhamCoh f i)) ∧
      C.D 0 ≠ 0 := by
  intro f
  obtain ⟨K, Knat, hRel, hMod, -, -, hPP⟩ := scholze_relative_projectivity F
  obtain ⟨_, L, C', -, hPPL, hProp, hFP, -, hC'ne⟩ :=
    Masullo.ADII.Scholze.relative_joint_witness F
  obtain ⟨hFin, hProj, ⟨ι⟩⟩ := hPP (Spec (CommRingCat.of R)) f hFP 0
  obtain ⟨hFin', hProj', ⟨ι'⟩⟩ := hPPL (Spec (CommRingCat.of R)) f hFP 0
  obtain ⟨e⟩ := sec7d3_equiv_of_mod_h (relCoh (R := R) f L 0) (relCoh (R := R) f Knat 0)
    (ι' ≪≫ ι.symm)
  let C := sec7d3_transport_qconn e C'
  refine ⟨K, Knat, C, hRel, hMod, hPP, hProp, hFP, ?_⟩
  intro hC0
  apply hC'ne
  ext w
  have h1 := congrArg (fun g : _ →+ _ ↦ e.symm (g (e w))) hC0
  change e.symm (e (C'.D 0 (e.symm (e w)))) = e.symm 0 at h1
  rw [e.symm_apply_apply, e.symm_apply_apply, map_zero] at h1
  exact h1

section Sec7d3BaseDeriv

private theorem sec7d3_partial_t {e : ℕ} {B : Type} [CommRing B] [Algebra S B]
    (E : Masullo.ADII.EtaleFrame e B) (i : Fin e) : E.partialOp i (E.t i) = 1 := by
  have h1 := E.partial_difference i (E.t i)
  rw [E.shift_t, ite_eq_left rfl] at h1
  have hh : algebraMap S hat(B) h = algebraMap S hat(B) Polynomial.X - 1 :=
    (congrArg (algebraMap S hat(B)) (rfl : (h : S) = Polynomial.X - 1)).trans
      ((map_sub (algebraMap S hat(B)) Polynomial.X 1).trans
        (congrArg (fun z ↦ algebraMap S hat(B) Polynomial.X - z) (map_one (algebraMap S hat(B)))))
  refine E.ht_regular i ?_
  beta_reduce
  rw [h1, mul_one, hh, sub_mul, one_mul]

end Sec7d3BaseDeriv

/-- Paper: Complete Proposition A.7.3.12, p. 581. The base derivative of the polynomial coordinate of `ℤ[t]` is
`∂/∂t`, which is nonzero (`∂_t(t) = 1`). -/
theorem baseDerivative_polynomial :
    baseDerivative (ZFrame.polynomial 1) 0 (MvPolynomial.X 0) = 1 := by
  have ht : constIncl (MvPolynomial (Fin 1) ℤ) (MvPolynomial.X 0) =
      (ZFrame.polynomial 1).lift.t 0 :=
    congrArg (algebraMap (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) _)
      (ZFrame.lift_g_X (ZFrame.polynomial 1) 0).symm
  simp only [baseDerivative, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe, ht,
    sec7d3_partial_t (ZFrame.polynomial 1).lift 0, map_one]

end GaussManin

end Masullo.ADI.Scholze
