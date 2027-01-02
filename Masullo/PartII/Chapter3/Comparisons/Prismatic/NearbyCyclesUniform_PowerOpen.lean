module

public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PowerFibre
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_SpanOpen
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_RankOpen
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A monogenic presentation on a principal open of a finite étale algebra
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (B : Type u) [CommRing B] [Algebra R B]
variable [Algebra.Etale R B] [Module.Finite R B]

private theorem span_at (q : PrimeSpectrum R) (a : ℕ → R)
    (ha : Function.Injective fun i => algebraMap R q.asIdeal.ResidueField (a i)) :
    ∃ b : B, Submodule.span q.asIdeal.ResidueField
      (Set.range fun i : Fin (Module.finrank q.asIdeal.ResidueField
        (q.asIdeal.ResidueField ⊗[R] B)) =>
        (1 : q.asIdeal.ResidueField) ⊗ₜ[R] (b ^ i.val)) = ⊤ := by
  let K := q.asIdeal.ResidueField
  let Ω := AlgebraicClosure K
  have hi : Function.Injective (fun i => algebraMap R Ω (a i)) :=
    fun i j h => ha ((algebraMap K Ω).injective (by
      simpa only [IsScalarTower.algebraMap_apply R K Ω] using h))
  exact span_fibre B K ((Set.infinite_range_of_injective hi).mono
    (by rintro _ ⟨i, rfl⟩; exact ⟨a i, rfl⟩))

/-- At a prime with infinite scalar image, one element of the original
algebra gives a power basis universally over a principal neighbourhood.
The rank is computed at the specified prime and may be zero. -/
theorem power_basis_on_open (q : PrimeSpectrum R) (a : ℕ → R)
    (ha : Function.Injective fun i => algebraMap R q.asIdeal.ResidueField (a i)) :
    ∃ (b : B) (s : R), s ∉ q.asIdeal ∧ ∀ (D : Type u) [CommRing D] [Algebra R D],
      IsUnit (algebraMap R D s) → ∃ e : PowerBasis D (D ⊗[R] B),
      e.gen = (1 : D) ⊗ₜ[R] b ∧ e.dim = Module.rankAtStalk B q := by
  have : Module.FinitePresentation R B :=
    Module.FinitePresentation.of_finite_of_finitePresentation R B
  let n := Module.finrank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[R] B)
  obtain ⟨b, hb⟩ := span_at B q a ha
  obtain ⟨s, hs, hs'⟩ := span_on_open.{u} (fun i : Fin n => b ^ i.val) q hb
  obtain ⟨t, ht, ht'⟩ := rank_on_open.{u} B q
  refine ⟨b, s * t, q.isPrime.mul_notMem hs ht, fun D _ _ hu => ?_⟩
  rw [map_mul, (Commute.all _ _).isUnit_mul_iff] at hu
  obtain ⟨e, he⟩ := basis_of_rank (fun i : Fin n => (1 : D) ⊗ₜ[R] (b ^ i.val))
    (hs' D hu.1) (ht' D hu.2)
  refine ⟨⟨(1 : D) ⊗ₜ[R] b, n, e, ?_⟩, rfl, (Module.rankAtStalk_eq q).symm⟩
  intro i
  rw [he, Algebra.TensorProduct.tmul_pow, one_pow]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
