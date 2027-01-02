module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilyPoint
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilyTransport

/-!
# Normalized cochains as a limit in families

Paper: Complete I.1.6.4.3, p. 46. For an arbitrary family of cosimplicial commutative
algebras, the coherent limit of the levels has the normalized cochains as its
entire cone point functor in the specified localization.
-/

public section

open CategoryTheory SSet Opposite Simplicial TauCeti MonoidalClosed

namespace Masullo.Complete.EInfinity.AlgebraTotalization

open CAlgEndpoint SectionLimit Holim DiscreteResolution
open Masullo.Foundations.ChartSite

attribute [local instance] uliftCategory

variable (R : CommRingCat.{0}) {C : Type 1} [Category.{0} C]
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)

/-- Paper: Complete I.1.6.4.3, p. 46. The entire family of normalized complexes realizes
the derived limit of the levels, coherently in every parameter morphism. -/
theorem normalizationFamily_of_cosimplicial (A : C ⥤ SimplexCategory ⥤ CommAlgCat.{0} R) :
    Nonempty (NormalizationFamily A) := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨h, hh, a, ha⟩ := (replaced_isLocalization (R := R)).exists_isCategoricalEquivalence
    (toSingleton_localizes R (TotalLoc.endpoint R).2)
  have hη : Alike (replaced R ≫ h) (toSingleton R) := alike_iff_exists.mpr ⟨a, ha⟩
  obtain ⟨_, hθ, -⟩ := exists_underlying_comparison R
  let c := Indexed.projectionCone (A ⋙ underlyingComplex R) ≫ (ihom (nerve C)).map h
  have hl (s : C) : IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) One) := by
    dsimp only [c]
    erw [Category.assoc, CAlgEndpoint.evalAt_natural (K := nerve C) (nerveEquiv.symm s) h,
      ← Category.assoc]
    exact (isLimitCone_comp_iff_of_isCategoricalEquivalence hh _).2
      (Indexed.projectionCone_isLimit _ s)
  have hb : Alike (join.inr _ _ ≫ c) (families (levels A) (discreteUnderlying R)) := by
    dsimp only [c]
    rw [← Category.assoc, Indexed.projectionCone_over, families_comp, Category.assoc]
    exact ((hη.pre _).trans hθ.alike).families (levels A)
  have hp : Alike (apexFunctor c) (nerveMap (A ⋙ totalization R) ≫ toSingleton R) := by
    dsimp only [c]
    rw [apexFunctor_map]
    refine ((projectionCone_point A).post h).trans ?_
    rw [Category.assoc]
    exact hη.pre _
  obtain ⟨e, he, hle, heq⟩ := transport_family hl hb
  obtain ⟨p, hpe⟩ := alike_iff_exists.mp (heq.symm.trans hp)
  exact ⟨⟨e, he, hle, p, hpe⟩⟩

end Masullo.Complete.EInfinity.AlgebraTotalization
