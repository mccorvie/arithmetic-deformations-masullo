module

public import StacksFrontier.RingTheory.Henselian.Pair.Criteria.Characterizations
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Henselian idempotents in the integral closure
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open Polynomial
universe u
variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
variable (p : ℕ)
local notation "cl" T:max W:max => integralClosure T W

theorem integral_of_defect {x : E} (h : IsIntegral A (x * x - x)) :
    IsIntegral A x := by
  nontriviality A
  refine IsIntegral.of_aeval_monic (p := (X ^ 2 - X : A[X])) ?_ ?_ ?_
  · exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Nat.one_lt_two)
  · rw [natDegree_X_pow_sub_X Nat.one_lt_two]
    exact NeZero.ne _
  · rw [map_sub, map_pow, aeval_X, sq]
    exact h

theorem integral_idempotent (A : Type u) [CommRing A] [Algebra A E]
    {x : E} (h : IsIdempotentElem x) : IsIntegral A x :=
  integral_of_defect (by rw [h.eq, sub_self]; exact isIntegral_zero)

theorem closure_idem (h : HenselianPair A (Ideal.span {(p : A)})) (E : Type u)
    [CommRing E] [Algebra A E] :
    InducesBijectionOnIdempotents (Ideal.span {(p : cl A E)}) := by
  have lift : ∀ (D : Type u) [CommRing D] [Algebra A D] [Algebra.IsIntegral A D],
      InducesBijectionOnIdempotents ((Ideal.span {(p : A)}).map (algebraMap A D)) :=
    ((henselianPair_tfae.{u,0} A _).out 1 4).mp h
  have q := lift (cl A E)
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at q
  exact q

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
