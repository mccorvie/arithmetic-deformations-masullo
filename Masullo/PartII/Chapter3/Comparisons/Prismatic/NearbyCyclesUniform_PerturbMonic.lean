module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CloseRoot
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ClosePresentation
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Stability of integral monogenic models of a finite étale algebra
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial AdjoinRoot

variable {V : Type u} [CommRing V] (p : ℕ) {P Q : V[X]} {k : ℕ}

/-- A Bézout identity over the original coefficient ring supplies the
derivative bound in its monic quotient. -/
theorem derivative_bound {L M : V[X]} (h : L * P + M * P.derivative = C ((p : V)^k)) :
    aeval (root P) P.derivative ∣ (p : AdjoinRoot P)^k := by
  have hh := congrArg (aeval (root P)) h
  rw [map_add, map_mul, map_mul, aeval_eq P, mk_self, mul_zero, zero_add,
    aeval_C, map_pow, map_natCast] at hh
  rw [← hh]
  exact dvd_mul_left _ _

/-- Changing coefficients to precision 2k+1 preserves the *integral*
monogenic algebra. The isomorphism carries the new generator to a root
congruent to the old one modulo p. All corrections are made in the free
quotient, so the integral closure and its conductor never enter. -/
theorem perturb_monic [IsAdicComplete (Ideal.span {(p : V)}) V]
    (hP : P.Monic) (hQ : Q.Monic) (hn : Q.natDegree = P.natDegree)
    (hd : aeval (root P) P.derivative ∣ (p : AdjoinRoot P)^k)
    (he : C ((p : V)^(2*k+1)) ∣ Q - P) :
    ∃ e : AdjoinRoot Q ≃ₐ[V] AdjoinRoot P,
      (p : AdjoinRoot P) ∣ e (root Q) - root P := by
  have : Module.Finite V (AdjoinRoot P) := hP.finite_adjoinRoot
  have : Module.Free V (AdjoinRoot P) := hP.free_adjoinRoot
  have hc : IsAdicComplete
      ((Ideal.span {(p : V)}).map (algebraMap V (AdjoinRoot P))) (AdjoinRoot P) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (IsAdicComplete.of_finite_projective _ (AdjoinRoot P))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  obtain ⟨b, hb, hb'⟩ := close_root p he (root P) (by rw [aeval_eq, mk_self]) hd
  have hj : (p : V) ∈ Ring.jacobson V :=
    HenselianRing.jac (I := Ideal.span {(p : V)}) (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨e, he'⟩ := close_presentation p hj hP hQ hn b hb hb'
  exact ⟨e, he'.symm ▸ hb'⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
