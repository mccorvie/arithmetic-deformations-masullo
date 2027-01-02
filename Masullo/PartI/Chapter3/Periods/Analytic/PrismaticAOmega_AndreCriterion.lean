module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.ConstantRank
import Mathlib.RingTheory.Finiteness.Prod

/-!
# From scaled approximations to integral perfectoidness

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the reconstruction
in Direct §7 and Diagonal §4. The approximation over positive constant rank
algebras is an explicit input. Padding takes place on the generic fibre.
After division by the scalar, two approximations give surjectivity in the
relative Frobenius criterion of BMS, Lemma 3.10(ii).
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Ideal TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors

variable {p : ℕ} {A R B : Type} [CommRing A] [CommRing R] [CommRing B]

/-- The scaled equation on one algebra. Only the indicated multiple of the
error coefficient needs to be integral. -/
@[expose] def ScaledApproximation (p : ℕ) (ℓ : A) (B : Type) [CommRing B] [Algebra A B] : Prop :=
  ∀ x : B, IsIntegral A x → ∃ w v : B,
    w ^ p - algebraMap A B ℓ ^ p * x = (p : B) * v ∧
    IsIntegral A (algebraMap A B ℓ ^ (p + 1) * v)

/-- The input for fixed base rings and scalar, restricted to nonzero finite
étale algebras of positive constant stalk rank. -/
@[expose] def ConstantRankApproximation (p : ℕ) (R : Type) [CommRing R] [Algebra A R]
    (ℓ : A) : Prop :=
  ∀ [Nontrivial A] [Nontrivial R] (B : Type) [CommRing B] [Nontrivial B]
    [Algebra R B] [Algebra A B] [IsScalarTower A R B] [Module.Finite R B] [Algebra.Etale R B]
    (r : ℕ), 0 < r → Module.rankAtStalk (R := R) B = r → ScaledApproximation p ℓ B

section Padding

variable [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B] {ℓ : A}

private theorem project_approximation [Nontrivial B] (h : ConstantRankApproximation p R ℓ)
    (D : Type) [CommRing D] [Algebra R D] [Module.Finite R (B × D)] [Algebra.Etale R (B × D)]
    {r : ℕ} (hr : Module.rankAtStalk (R := R) (B × D) = r) : ScaledApproximation p ℓ B := by
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  have : Nontrivial R := (algebraMap R B).domain_nontrivial
  have hpos : 0 < r := by
    refine Nat.pos_of_ne_zero fun e => not_subsingleton (B × D) ?_
    apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)).mp
    rw [hr, e, Nat.cast_zero]
  let baseD : Algebra A D := ((algebraMap R D).comp (algebraMap A R)).toAlgebra
  have towerD : IsScalarTower A R D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro x hx
  obtain ⟨w, v, he, hv⟩ := h (B × D) r hpos hr (x, 0) (IsIntegral.pair hx isIntegral_zero)
  refine ⟨w.1, v.1, ?_, ?_⟩
  · simpa only [map_sub, map_mul, map_pow, map_natCast, AlgHom.commutes, AlgHom.fst_apply]
      using congrArg (AlgHom.fst A B D) he
  · simpa only [map_mul, map_pow, AlgHom.commutes, AlgHom.fst_apply]
      using hv.map (AlgHom.fst A B D)

/-- Extend the input to arbitrary finite étale algebras by applying it to
`(x, 0)` on a constant rank product and projecting the two witnesses. -/
theorem ConstantRankApproximation.scaledApproximation (h : ConstantRankApproximation p R ℓ)
    (B : Type) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite R B] [Algebra.Etale R B] : ScaledApproximation p ℓ B := by
  cases subsingleton_or_nontrivial B
  · intro x _
    exact ⟨0, 0, Subsingleton.elim _ _, by rw [mul_zero]; exact isIntegral_zero⟩
  obtain ⟨r, e, _, het, hr⟩ := TauCeti.Algebra.exists_etale_rankAtStalk_prod_pi_quotient_eq R B
  exact project_approximation h (Π i, R ⧸ span {1 - e i}) hr

end Padding

section Roots

variable [hp : Fact p.Prime] [Algebra A B] {ℓ ρ : A}

private theorem tau_sq (hℓ : ℓ ^ (4 * p + 2) = p) : (ℓ ^ (2 * p + 1)) ^ 2 = p := by
  rw [← pow_mul, show (2 * p + 1) * 2 = 4 * p + 2 by omega, hℓ]

/-- Divide the approximate root by `ℓ` in the generic fibre. After cancellation
the error is `τ = ℓ^(2p+1)` times the integral element supplied by the input,
so the new root is itself integral. -/
theorem ScaledApproximation.exists_root_mod_tau (h : ScaledApproximation p ℓ B)
    (hℓ : ℓ ^ (4 * p + 2) = p) (hu : IsUnit (p : B)) {x : B} (hx : IsIntegral A x) :
    ∃ y z : B, IsIntegral A y ∧ IsIntegral A z ∧
      x = y ^ p + algebraMap A B ℓ ^ (2 * p + 1) * z := by
  obtain ⟨w, v, he, hv⟩ := h x hx
  have hℓB : algebraMap A B ℓ ^ (4 * p + 2) = p := by rw [← map_pow, hℓ, map_natCast]
  have hunit : IsUnit (algebraMap A B ℓ) :=
    (isUnit_pow_iff (n := 4 * p + 2) (by omega)).mp (hℓB.symm ▸ hu)
  obtain ⟨y, rfl⟩ := hunit.dvd (a := w)
  have hy : y ^ p = x + algebraMap A B ℓ ^ (2 * p + 1) * (algebraMap A B ℓ ^ (p + 1) * v) := by
    rw [add_comm x, ← sub_eq_iff_eq_add]
    apply (hunit.pow p).mul_right_inj.mp
    rw [mul_sub, ← mul_pow, he, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show p + (2 * p + 1) + (p + 1) = 4 * p + 2 by omega, hℓB]
  refine ⟨y, _, IsIntegral.of_pow hp.out.pos ?_, hv.neg, ?_⟩
  · rw [hy]
    exact hx.add ((isIntegral_algebraMap.pow _).mul hv)
  · rw [hy, mul_neg, add_neg_cancel_right]

private theorem integral_binomial_error {y z : B} (hy : IsIntegral A y) (hz : IsIntegral A z) :
    ∃ u : B, IsIntegral A u ∧ (y + z) ^ p = y ^ p + z ^ p + (p : B) * u := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (⟨y, hy⟩ : integralClosure A B) ⟨z, hz⟩
  refine ⟨y * z * (r : B), (hy.mul hz).mul r.property, ?_⟩
  simpa only [map_add, map_pow, map_mul, map_natCast, Subalgebra.val_apply, mul_assoc]
    using congrArg (integralClosure A B).val hr

/-- Apply the approximation modulo `τ` to the input and to its first error.
Since `ρ^p = τ` and `τ² = p`, the sum of the first root and `ρ` times the second
is a root modulo `p` with integral quotient of the error, also at `p = 2`. -/
theorem ScaledApproximation.exists_root_mod_p (h : ScaledApproximation p ℓ B)
    (hℓ : ℓ ^ (4 * p + 2) = p) (hρ : ρ ^ p = ℓ ^ (2 * p + 1))
    (hu : IsUnit (p : B)) {x : B} (hx : IsIntegral A x) :
    ∃ y z : B, IsIntegral A y ∧ IsIntegral A z ∧ x = y ^ p + (p : B) * z := by
  obtain ⟨y, a, hy, ha, ex⟩ := h.exists_root_mod_tau hℓ hu hx
  obtain ⟨z, b, hz, hb, ea⟩ := h.exists_root_mod_tau hℓ hu ha
  have hρB : algebraMap A B ρ ^ p = algebraMap A B ℓ ^ (2 * p + 1) := by
    rw [← map_pow, hρ, map_pow]
  have ht : (algebraMap A B ℓ ^ (2 * p + 1)) ^ 2 = p := by
    rw [← map_pow, ← map_pow, tau_sq hℓ, map_natCast]
  have hmul : IsIntegral A (algebraMap A B ρ * z) := isIntegral_algebraMap.mul hz
  obtain ⟨u, hint, he⟩ := integral_binomial_error (p := p) hy hmul
  refine ⟨_, _, hy.add hmul, hb.sub hint, ?_⟩
  rw [ex, ea, he, mul_pow, hρB, mul_add, ← mul_assoc _ _ b, ← pow_two, ht,
    ← add_assoc, mul_sub, add_assoc _ ((p : B) * u), add_sub_cancel]

end Roots

section Criterion

variable [hp : Fact p.Prime] {ℓ ρ : A}
  {S : Type} [CommRing S] [Algebra A B] [Algebra A S] [Algebra S B] [IsScalarTower A S B]
  [IsIntegralClosure S A B] [IsLocalization.Away (p : S) B]

/-- Transfer both integral witnesses to the specified model of the integral closure. -/
theorem ScaledApproximation.exists_dvd_sub_pow (h : ScaledApproximation p ℓ B)
    (hℓ : ℓ ^ (4 * p + 2) = p) (hρ : ρ ^ p = ℓ ^ (2 * p + 1)) (x : S) :
    ∃ y : S, (p : S) ∣ x - y ^ p := by
  have hu : IsUnit (p : B) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B) (p : S)
  have hx : IsIntegral A (algebraMap S B x) :=
    (IsIntegralClosure.isIntegral_iff (A := S)).mpr ⟨x, rfl⟩
  obtain ⟨y, z, hy, hz, he⟩ := h.exists_root_mod_p hℓ hρ hu hx
  obtain ⟨u, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp hy
  obtain ⟨v, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp hz
  refine ⟨u, v, IsIntegralClosure.algebraMap_injective S A B ?_⟩
  rw [map_sub, map_pow, map_mul, map_natCast, he, add_sub_cancel_left]

/-- For a single generic algebra with scaled approximations, the complete
integral closure is integral perfectoid. Injectivity uses division by `π = ρ²`
in `B` and integral closedness there. No rank hypothesis enters this step. -/
theorem ScaledApproximation.isIntegralPerfectoid (h : ScaledApproximation p ℓ B)
    [IsAdicComplete (span {(p : S)}) S] (hS : (p : S) ∈ S⁰)
    (hℓ : ℓ ^ (4 * p + 2) = p) (hρ : ρ ^ p = ℓ ^ (2 * p + 1)) :
    IsIntegralPerfectoid p S := by
  let π := algebraMap A S (ρ ^ 2)
  have hπ : π ^ p = p := by
    rw [← map_pow, pow_right_comm, hρ, tau_sq hℓ, map_natCast]
  have hreg : π ∈ S⁰ := (pow_mem_nonZeroDivisors_iff hp.out.ne_zero).mp (hπ.symm ▸ hS)
  have hcomplete : IsAdicComplete (span {π} ^ p) S := by
    rw [span_singleton_pow, hπ]
    infer_instance
  have hπcomplete : IsAdicComplete (span {π}) S := .of_pow hp.out.ne_zero
  have hclosed : IsIntegrallyClosedIn S B := IsIntegrallyClosedIn.of_isIntegralClosure A
  have hunit : IsUnit (algebraMap S B π) := by
    rw [← isUnit_pow_iff hp.out.ne_zero, ← map_pow, hπ]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine IsIntegralPerfectoid.of_bijective_frobeniusModPow (hdvd := hπ.dvd) hreg
    ⟨TauCeti.frobeniusModPow_injective hπ.dvd hunit,
      (frobeniusModPow_surjective_iff hπ.dvd).mpr ?_⟩
  rw [hπ]
  exact h.exists_dvd_sub_pow hℓ hρ

end Criterion

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Conditional permanence for the
complete integral closure in any finite étale algebra over `R = A[1/p]`.
The hypotheses on the perfectoid base and its generic fibre specify the
setting for the constant rank input. The reduction itself uses only the
input, the two scalar identities and the hypotheses on the closure. -/
theorem ConstantRankApproximation.isIntegralPerfectoid
    [Fact p.Prime] [IsIntegralPerfectoid p A] [Algebra A R] [IsLocalization.Away (p : A) R]
    [IsIntegrallyClosedIn A R] {ℓ ρ : A} (h : ConstantRankApproximation p R ℓ)
    (_hA : (p : A) ∈ A⁰) (_hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (hℓ : ℓ ^ (4 * p + 2) = p) (hρ : ρ ^ p = ℓ ^ (2 * p + 1))
    (B S : Type) [CommRing B] [CommRing S] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite R B] [Algebra.Etale R B] [Algebra A S] [Algebra S B] [IsScalarTower A S B]
    [IsIntegralClosure S A B] [IsLocalization.Away (p : S) B]
    [IsAdicComplete (span {(p : S)}) S] (hS : (p : S) ∈ S⁰) : IsIntegralPerfectoid p S :=
  (h.scaledApproximation B).isIntegralPerfectoid hS hℓ hρ

end Masullo.Foundations.PrismaticSite.AOmega.Andre
