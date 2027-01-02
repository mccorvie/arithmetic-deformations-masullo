module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PowerOpen
public import TauCeti.RingTheory.Huber.Basic
import TauCeti.RingTheory.Huber.ResidueField

/-!
# Local power bases for finite étale algebras over a complete Tate ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct

open TauCeti.Huber

universe u
variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
variable [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]

/-- A monogenic presentation valid over every further algebra inverting
one scalar outside q, in particular the generic algebra of a smaller chart.
The point q can be the support of a valuation of any rank. -/
theorem power_basis_tate (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B]
    [Module.Finite R B] (q : PrimeSpectrum R) :
    ∃ (b : B) (s : R), s ∉ q.asIdeal ∧ ∀ (D : Type u) [CommRing D] [Algebra R D],
      IsUnit (algebraMap R D s) → ∃ e : PowerBasis D (D ⊗[R] B),
      e.gen = (1 : D) ⊗ₜ[R] b ∧ e.dim = Module.rankAtStalk B q := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  exact power_basis_on_open B q (fun i => π ^ i)
    (TauCeti.Huber.IsPseudoUniformizer.injective_map_pow hπ
      (algebraMap R q.asIdeal.ResidueField))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
