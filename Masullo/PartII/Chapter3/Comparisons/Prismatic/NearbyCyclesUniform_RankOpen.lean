module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Turning a spanning family into a basis after arbitrary base change
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open scoped TensorProduct

universe u
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [Module.Finite R M] [Module.Flat R M]

/-- A principal neighbourhood that keeps the fibre rank after all base changes. -/
theorem rank_on_open (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Flat R M] [Module.FinitePresentation R M]
    (q : PrimeSpectrum R) :
    ∃ t : R, t ∉ q.asIdeal ∧ ∀ (D : Type u) [CommRing D] [Algebra R D],
      IsUnit (algebraMap R D t) → ∀ p : PrimeSpectrum D,
      Module.rankAtStalk (D ⊗[R] M) p =
        Module.finrank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[R] M) := by
  have hc : IsLocallyConstant (Module.rankAtStalk (R := R) M) :=
    Module.isLocallyConstant_rankAtStalk
  have ho := IsLocallyConstant.iff_isOpen_fiber.mp hc (Module.rankAtStalk M q)
  obtain ⟨_, ⟨t, rfl⟩, ht, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ho q rfl
  refine ⟨t, ht, fun D _ _ hu p => ?_⟩
  rw [Module.rankAtStalk_baseChange]
  exact (show Module.rankAtStalk M (p.comap (algebraMap R D)) = Module.rankAtStalk M q
    from hsub (show p.comap (algebraMap R D) ∈ PrimeSpectrum.basicOpen t from
      p.asIdeal.notMem_of_isUnit hu)).trans (Module.rankAtStalk_eq q)

/-- A spanning family of the right cardinality everywhere is a basis. -/
theorem basis_of_rank {n : ℕ} (v : Fin n → M) (hv : Submodule.span R (Set.range v) = ⊤)
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    ∃ e : Module.Basis (Fin n) R M, ∀ i, e i = v i := by
  have hs : Function.Surjective (Finsupp.linearCombination R v) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hv]
  have hb := Module.bijective_of_surjective_of_rankAtStalk_eq hs (by
    intro m hm
    have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun h =>
      hm.ne_top (Subsingleton.elim _ _)
    rw [hr, Module.rankAtStalk_eq_finrank_of_free]
    simp)
  let e := LinearEquiv.ofBijective _ hb
  refine ⟨Module.Basis.ofRepr e.symm, fun i => ?_⟩
  rw [Module.Basis.coe_ofRepr]
  change Finsupp.linearCombination R v (Finsupp.single i 1) = v i
  rw [Finsupp.linearCombination_single, one_smul]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
