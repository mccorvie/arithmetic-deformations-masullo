module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsLimit
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Canonical

/-!
# Limits of algebras from resolutions of underlying complexes

Paper: Complete I.2.1.2.1, pp. 55–56. The comparison with normalized cochains is
coherent on every simplex of the indexing category, including cone simplices.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraTotalization

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial


open SSet TauCeti MonoidalClosed Opposite Simplicial
open CAlgEndpoint SectionLimit Holim DiscreteResolution Limits

attribute [local instance] uliftCategory
variable {R : CommRingCat.{0}} {S : Type 1} [Category.{0} S]
  {F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R}
  (T : TotalFamily F) (N : NormalizationFamily F)
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)

include N

/-- The underlying algebra-valued functor identifies with the entire functor of
normalized complexes after localization. -/
theorem TotalFamily.underlying_alike :
    Alike (T.functor ≫ TotalLoc.underlying R)
      (nerveMap (F ⋙ totalization R) ≫ toSingleton R) := by
  have := TotalLoc.quasicategory_singleton R
  have hT : join.inr _ _ ≫ T.cone ≫ (ihom (nerve S)).map (TotalLoc.underlying R) =
      families (levels F) (discreteUnderlying R) := over_map T.over _
  obtain ⟨E, hE, -⟩ := exists_apexFunctor_equivalence hT N.over T.isLimitCone_underlying
    (isLimitCone_of_evalAt N.isLimit)
  rw [TotalFamily.functor, ← apexFunctor_map]
  exact (alike_iff_exists.mpr ⟨E, hE⟩).trans (alike_iff_exists.mpr ⟨N.point, N.point_equiv⟩)

variable {K : SSet.{1}}

/-- A strict complex diagram computing normalized cochains also detects the
limits of the algebra-valued functor. -/
theorem TotalFamily.limit_of_complex (G : S ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (a : G ⟶ F ⋙ totalization R) (ha : ∀ i, QuasiIso (a.app i))
    (c : join Δ[0] K ⟶ nerve S) (h : IsLimitCone (c ≫ nerveMap G ≫ replaced R)) :
    IsLimitCone (c ≫ T.functor) := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨g, hg, e, he⟩ := (replaced_isLocalization (R := R)).exists_isCategoricalEquivalence
    (toSingleton_localizes R (TotalLoc.endpoint R).2)
  have hη : Alike (replaced R ≫ g) (toSingleton R) := alike_iff_exists.mpr ⟨e, he⟩
  have hal : Alike ((nerveMap G ≫ replaced R) ≫ g) (T.functor ≫ TotalLoc.underlying R) := by
    refine ((alike_quasiIso a ha).post g).trans ?_
    rw [Category.assoc]
    exact (hη.pre _).trans (T.underlying_alike N).symm
  apply TotalLoc.isLimitCone_of_underlying
  rw [Category.assoc]
  apply (hal.pre c).related.isLimitCone_iff.mp
  rw [← Category.assoc]
  exact (isLimitCone_comp_iff_of_isCategoricalEquivalence hg _).2 h

end Masullo.Complete.EInfinity.AlgebraTotalization
