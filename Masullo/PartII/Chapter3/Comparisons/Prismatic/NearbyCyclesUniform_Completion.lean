module

public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Precision on a nonseparated plus ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open AdicCompletion

variable (p : ℕ) (A : Type*) [CommRing A]
local notation "J" => Ideal.span {(p : A)}
local notation "V" => AdicCompletion (J) A

/-- Approximation of plus-ring coefficients modulo a prescribed power.
The source is allowed to be nonseparated. -/
theorem completion_dense (n : ℕ) (x : V) :
    ∃ a : A, (p : V)^n ∣ x - algebraMap A (V) a := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (J) A n x)
  have fg : (J).FG := Submodule.fg_span_singleton _
  have hk : x - of (J) A a ∈ (J)^n • (⊤ : Submodule A (V)) := by
    erw [pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub, eval_of, ← ha]
    exact sub_self _
  erw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hk
  obtain ⟨y, _, hy⟩ := hk
  rw [Algebra.smul_def, map_pow, map_natCast] at hy
  exact ⟨a, y, hy.symm⟩

/-- Completion reflects every finite divisibility test. -/
theorem completion_reflects (n : ℕ) (a : A)
    (ha : (p : V)^n ∣ algebraMap A (V) a) : (p : A)^n ∣ a := by
  have h := map_dvd (evalₐ (J) n) ha
  have h₀ : Ideal.Quotient.mk ((J)^n) ((p : A)^n) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rw [← map_natCast (algebraMap A (V)) p, ← map_pow] at h
  change evalₐ (J) n (of (J) A ((p : A)^n)) ∣ evalₐ (J) n (of (J) A a) at h
  rw [evalₐ_of, evalₐ_of, h₀, zero_dvd_iff,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  exact h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
