module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Idempotents
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Unimodular
public import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Finite étale sections across completion of the plus ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]
variable {R U : Type u} [CommRing R] [CommRing U]
variable [Algebra A R] [Algebra V U] [Algebra R U] [Algebra A U]
variable [IsScalarTower A R U] [IsScalarTower A V U]
variable (p : ℕ)
variable [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]


open TensorProduct

/-- A section of a finite étale algebra over the completed generic
algebra comes from a unique section over the original generic algebra.
This statement concerns the indicated scalar map even when it has a
nontrivial kernel. -/
theorem sections (hA : HenselianPair A (Ideal.span {(p : A)}))
    (hV : HenselianPair V (Ideal.span {(p : V)})) (hv : IsRegular (p : V))
    (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a)
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B] :
    Function.Bijective (fun s : B →ₐ[R] R => (Algebra.ofId R U).comp s) := by
  have : Module.FinitePresentation R B := .of_finite_of_finitePresentation R B
  have : Module.Projective R B := Module.Flat.projective_of_finitePresentation
  exact section_bijective (reflectsUnitRow p hA hv hd hr)
    (liftsIdem p hA hV hv hd hr B)
    (reflectsIdem p hA hv hr (B ⊗[R] B))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
