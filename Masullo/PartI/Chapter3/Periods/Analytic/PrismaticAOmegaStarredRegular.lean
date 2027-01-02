module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Witt
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Perfectoid.IsAlgClosed
import TauCeti.RingTheory.Perfectoid.Integral.Map
import TauCeti.RingTheory.WittVector.Complete

/-!
# Regularity of Taylor denominators on Witt tests

Paper: Complete, I.3.5.3.1, p. 102.
Every integral polynomial nonzero at q = 1 acts regularly. The Witt
test can have zero divisors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open TauCeti TauCeti.Perfectoid EtaleKummerTower Masullo.ADII
open scoped nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "S" => Polynomial ℤ

private theorem lifted_regular {M T : Type} [CommRing M] [CommRing T]
    (θ : M →+* T) (x : M) (hk : RingHom.ker θ = Ideal.span {x}) (hx : x ∈ M⁰)
    (I : Ideal M) [IsHausdorff I M] (hi : x ∈ I) (y : M) (hr : θ y ∈ T⁰) :
    IsRegular y := by
  rw [isRegular_iff_mem_nonZeroDivisors]
  apply mem_nonZeroDivisors_iff_left.mpr
  intro z hz
  have hd : ∀ n : ℕ, ∀ a : M, y * a = 0 → a ∈ I ^ n := by
    intro n
    induction n with
    | zero => intro a _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n hn =>
      intro a ha
      have he : θ a = 0 := by
        apply (isRegular_iff_mem_nonZeroDivisors.mpr hr).left
        change θ y * θ a = θ y * 0
        rw [← map_mul, ha, map_zero, mul_zero]
      have hm := RingHom.mem_ker.mpr he
      rw [hk, Ideal.mem_span_singleton] at hm
      obtain ⟨b, rfl⟩ := hm
      rw [mul_left_comm] at ha
      have hb := (isRegular_iff_mem_nonZeroDivisors.mpr hx).left (ha.trans (mul_zero _).symm)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hi (hn b hb)
  apply IsHausdorff.haus' (I := I)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact hd n _ (by simpa only [mul_comm] using hz)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {T : Type} [CommRing T] [Fact ¬IsUnit (p.val : T)] [IsIntegralPerfectoid p.val T]

local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector l (PreTilt T l)
local notation "θ" => WittVector.fontaineTheta T l
local notation "B" => QBase.period c

private theorem valuation_regular (a : O →+* T) (hp : (l : T) ∈ T⁰) (v : O) (hv : v ≠ 0) :
    a v ∈ T⁰ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ (l : O)^n ∣ v := by
    by_contra! h
    exact hv (IsHausdorff.eq_zero_of_forall_pow_dvd (l : O) h)
  obtain ⟨w, hw⟩ := map_dvd a ((ValuationRing.dvd_total _ _).resolve_right hn)
  rw [map_pow, map_natCast] at hw
  have h := pow_mem hp n
  rw [hw] at h
  exact (mul_mem_nonZeroDivisors.mp h).1

variable (a : 𝒪[Cyclo.C c] →+* T)


theorem kernel : RingHom.ker θ = Ideal.span {periodMap p.val a c.ξ} := by
  have : IsIntegralPerfectoid l O := by
    have : IsPerfectoidTateRing l c.C := by
      apply isPerfectoidTateRing_of_isAlgClosed
      rw [← map_natCast (algebraMap ℚ_[l] c.C), norm_algebraMap', Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
    exact (Huber.isRingOfIntegralElements_integer c.C).isIntegralPerfectoid
  rw [periodMap_eq_map]
  exact WittVector.ker_fontaineTheta_eq_span_map a (PeriodPair.kernel (c := c))

/-- The ordinary joint ideal of the actual Witt target. -/
def joint : Ideal W := Ideal.span {(l : W), periodMap p.val a c.ξ}

theorem complete_joint : IsAdicComplete (joint c a) W := by
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero (kernel c a)
  exact WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := (periodMap p.val a c.ξ).coeff 0)
    (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) (dvd_refl _)

theorem joint_prime : (l : W) ∈ joint c a := Ideal.subset_span (Set.mem_insert _ _)

theorem joint_theta : RingHom.ker θ ≤ joint c a := by
  rw [kernel c a, Ideal.span_singleton_le_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

variable (sc : Polynomial ℤ →+* WittVector p.val (PreTilt T p.val))

theorem reduce_scalar (hq : sc Polynomial.X = periodMap p.val a (B).q) (s : S) : θ (sc s) = a (s.eval 1 : ℤ) := by
  have he : (θ).comp sc = a.comp ((Int.castRingHom O).comp (Polynomial.evalRingHom 1)) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change θ (sc Polynomial.X) = a ((Polynomial.eval 1 (Polynomial.X : S) : ℤ) : O)
    rw [hq, Polynomial.eval_X, Int.cast_one]
    exact (periodMap_theta a (B).q).trans (congrArg a (QBase.reduce_q B))
  exact RingHom.congr_fun he s

theorem joint_h (hq : sc Polynomial.X = periodMap p.val a (B).q) : sc h ∈ joint c a := by
  apply joint_theta c a
  rw [RingHom.mem_ker, reduce_scalar c a sc hq]
  simp [h]

theorem regular (hq : sc Polynomial.X = periodMap p.val a (B).q) (hp : (l : T) ∈ T⁰) (s : S) (hs : s.eval 1 ≠ 0) :
    IsRegular (sc s) := by
  have := complete_joint c a
  have hx := IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span (kernel c a)
  refine lifted_regular θ (periodMap p.val a c.ξ) (kernel c a) hx (joint c a)
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _ ?_
  rw [reduce_scalar c a sc hq]
  have : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  exact valuation_regular c a hp _ (by exact_mod_cast hs)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
