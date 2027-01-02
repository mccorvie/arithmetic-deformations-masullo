module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ScaledModel
public import Mathlib.RingTheory.Localization.Integral

/-!
# A primitive element with a monic relation over the integral ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct
open Polynomial AdjoinRoot

universe u
variable {V U E : Type u} [CommRing V] [CommRing U] [CommRing E] [Algebra V U] [Algebra U E]

/-- Clear a common denominator in the power basis relation. Multiplying
the generator by that denominator still gives a presentation after
localization, without a domain or characteristic hypothesis. -/
theorem integral_relation (M : Submonoid V) [IsLocalization M U] (b : PowerBasis U E) :
    ∃ P : V[X], P.Monic ∧ ∃ (m : M) (e : AdjoinRoot (P.map (algebraMap V U)) ≃ₐ[U] E),
      e (root _) = algebraMap U E (algebraMap V U m) * b.gen := by
  cases subsingleton_or_nontrivial U with
  | inl ht =>
    let F := (1 : V[X]).map (algebraMap V U)
    have := (algebraMap U E).codomain_trivial
    have := (algebraMap U (AdjoinRoot F)).codomain_trivial
    let f := liftAlgHom F (Algebra.ofId U E) 0 (Subsingleton.elim _ _)
    have hf : Function.Bijective f :=
      ⟨Function.injective_of_subsingleton f, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    exact ⟨1, monic_one, 1, AlgEquiv.ofBijective f hf, Subsingleton.elim _ _⟩
  | inr hn =>
    let m := IsLocalization.commonDenom M b.minpolyGen.support b.minpolyGen.coeff
    have hl := IsLocalization.scaleRoots_commonDenom_mem_lifts M b.minpolyGen
      (by rw [b.minpolyGen_monic.leadingCoeff]; exact one_mem _)
    obtain ⟨P, he, _, hP⟩ := lifts_and_natDegree_eq_and_monic hl
      (by rw [monic_scaleRoots_iff]; exact b.minpolyGen_monic)
    refine ⟨P, hP, m, ?_⟩
    rw [he]
    exact scaled_model b (IsLocalization.map_units U m)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
