module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Roots
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Character

/-!
# Cancelling a Kummer multiplier in the tilt

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. A vanished coordinate of a
multiple controls a lower coordinate of the original element. The two-level loss handles p = 2
as well.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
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
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p.val : R)] (a : 𝒪[c.C] →+* R)
local notation "π" => Ideal.Quotient.mk (Ideal.span {(q : R)})

theorem coeff_shift (x : PreTilt R p.val) (i j : ℕ) :
    (PreTilt.coeff (j+i) x) ^ q ^ i = PreTilt.coeff j x := by
  induction i with
  | zero => rw [pow_zero, pow_one, Nat.add_zero]
  | succ i ih =>
    rw [pow_succ', pow_mul, ← Nat.add_assoc, PreTilt.coeff_pow_p]
    exact ih

theorem coeff_zeta (n : ℕ) : PreTilt.coeff n (PreTilt.map q a c.ε) = π (a (ζ n)) := by
  rw [PreTilt.coeff_map, PreTilt.coeff_eq_mk_untilt_iterate, ModP.map_mk, root_val]

theorem modp_cancel (hp' : IsRegular (q : R)) (n : ℕ) {y : ModP R q}
    (hy : (π (a (ζ (n+2))) - 1) * y = 0) : y ^ q = 0 := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hd := map_dvd a (zeta_sq_dvd c n)
  rw [map_pow, map_natCast, map_sub, map_one] at hd
  rw [← map_one π, ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hy
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact (cancel_sq hp' hd hy).trans (pow_dvd_pow x hp.out.two_le)

theorem tilt_cancel (hp' : IsRegular (q : R)) (i j : ℕ) {x : PreTilt R q}
    (h : PreTilt.coeff (j+2+i) ((PreTilt.map q a c.ε) ^ q ^ i * x) =
      PreTilt.coeff (j+2+i) x) : PreTilt.coeff j x = 0 := by
  rw [map_mul, map_pow, coeff_shift, coeff_zeta] at h
  have e : (π (a (ζ (j+2))) - 1) * PreTilt.coeff (j+2+i) x = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  have h₀ := modp_cancel c a hp' j e
  rw [show j+2+i = j+(i+1)+1 by omega, PreTilt.coeff_pow_p] at h₀
  rw [← coeff_shift x (i+1) j, h₀, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
