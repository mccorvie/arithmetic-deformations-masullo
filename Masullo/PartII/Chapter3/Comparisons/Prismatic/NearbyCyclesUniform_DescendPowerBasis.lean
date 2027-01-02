module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_DescendMonic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_GenericDerivative
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_MonicGenericSquare
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_IntegralRelation
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicEtalePolynomial

/-!
# Actual finite étale descent over a power-basis chart
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct
open Polynomial AdjoinRoot

universe u
variable {A V U : Type u} [CommRing A] [CommRing V] [CommRing U]
variable [Algebra A V] [Algebra V U] [Algebra A U] [IsScalarTower A V U]
variable (p : ℕ) [IsAdicComplete (Ideal.span {(p : V)}) V] [IsLocalization.Away (p : V) U]

/-- At any chart where the completed generic algebra has a power basis,
there is a monic equation over A giving a finite étale algebra over R
and an isomorphism to the given algebra after base change to U. The
equation is chosen before R and works for any compatible choice of R. -/
theorem descend_power_basis (hA : HenselianPair A (Ideal.span {(p : A)}))
    (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    {E : Type u} [CommRing E] [Algebra U E] [Algebra.Etale U E] (b : PowerBasis U E) :
    ∃ Q : A[X], Q.Monic ∧ ∀ (R : Type u) [CommRing R] [Algebra A R] [Algebra R U]
      [IsScalarTower A R U], IsUnit (p : R) →
        Module.Finite R (AdjoinRoot (Q.map (algebraMap A R))) ∧
        Algebra.Etale R (AdjoinRoot (Q.map (algebraMap A R))) ∧
        Nonempty (U ⊗[R] AdjoinRoot (Q.map (algebraMap A R)) ≃ₐ[U] E) := by
  obtain ⟨P, hP, _, e, _⟩ := integral_relation (Submonoid.powers (p : V)) b
  have : Algebra.Etale U (AdjoinRoot (P.map (algebraMap V U))) :=
    Algebra.Etale.of_equiv e.symm
  obtain ⟨k, hb⟩ := generic_derivative p U P
  obtain ⟨Q, hQ, _, _, ⟨L, M, hm⟩, ⟨f, _⟩⟩ := descend_monic p hA hd hr hP hb
  refine ⟨Q, hQ, fun R _ _ _ _ hu => ?_⟩
  obtain ⟨hf, ht⟩ := AdicConstants.finiteEtale_adjoinRoot_of_bezout (algebraMap A R)
    hQ hm (by rw [map_pow, map_natCast]; exact hu.pow k)
  obtain ⟨g⟩ := generic_square R U f
  exact ⟨hf, ht, ⟨g.trans e⟩⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
