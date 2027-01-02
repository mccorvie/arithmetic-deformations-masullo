module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# The square of the root difference divides p

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. Starting at level two, a single
extra quotient modulo p suffices to cancel the difference of a primitive root from one.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open CategoryTheory Opposite Ideal KummerTorus TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

local notation "ζ" n:max =>
  Units.val (Subtype.val (root (Cyclo.ε c) (And.left (Cyclo.roots c)) n))

theorem zeta_step (n : ℕ) : ζ (n+1) ^ q = ζ n := by
  rw [root_val, root_val]
  exact PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow c.ε n

theorem zeta_dvd (n : ℕ) : ζ (n+1) - 1 ∣ (q : O) := by
  induction n with
  | zero =>
    rw [show ζ (0+1) =
        PreTilt.untilt ((frobeniusEquiv (PreTilt O q) q).symm c.ε) from root_val _ _ _]
    exact (rootSystem c).isPrimitiveRoot_untilt_frobeniusEquiv_symm.sub_one_dvd_natCast
      hp.out.one_lt
  | succ n ih =>
    exact (sub_one_dvd_pow_sub_one (ζ (n+2)) q).trans (by rwa [zeta_step c (n+1)])

theorem zeta_sq_dvd (n : ℕ) : (ζ (n+2) - 1)^2 ∣ (q : O) := by
  let x := ζ (n+2)
  have hx : x - 1 ∣ (q : O) := zeta_dvd c (n+1)
  have hd : x - 1 ∣ ∑ j ∈ Finset.range q, (x^j - 1) :=
    Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one x i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hd
  have h : x - 1 ∣ ∑ j ∈ Finset.range q, x^j := by
    simpa only [sub_add_cancel] using dvd_add hd hx
  have h' := mul_dvd_mul h (dvd_refl (x-1))
  rw [geom_sum_mul, ← pow_two] at h'
  exact h'.trans (by rw [show x ^ q = ζ (n+1) from zeta_step c (n+1)]; exact zeta_dvd c n)

theorem cancel_sq {R : Type} [CommRing R] {p a x : R} (hp : IsRegular p)
    (h : a^2 ∣ p) (hx : p ∣ a*x) : p ∣ x^2 := by
  have hy := pow_dvd_pow_of_dvd hx 2
  rw [mul_pow] at hy
  have hz := hy.trans (mul_dvd_mul h (dvd_refl (x^2)))
  rw [pow_two p] at hz
  obtain ⟨z,hz⟩ := hz
  exact ⟨z, hp.left (hz.trans (mul_assoc _ _ _))⟩

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
