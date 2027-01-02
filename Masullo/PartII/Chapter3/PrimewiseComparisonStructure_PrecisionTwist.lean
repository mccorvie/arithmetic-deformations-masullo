module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionSite
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartsBase

/-!
# Scalar extension of the site comparison

Complete, Theorem II.3.7.1.2, p. 202. The unit for the derived extension
of scalars is compatible with étale restrictions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard

universe u

section Scalars

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

local notation "Â" => AdicCompletion G.I A

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The map from the cohomology of the site to
its derived extension of scalars along `A → Â`, after the universe lift. -/
@[expose] def scalarUnit : (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ⟶
    (restrictAdicRaised G).obj ((raise Â).obj ((derivedBaseChange (algebraMap A Â)).obj
      (DerivedCategory.Plus.ι.obj (siteCohomology f N k)))) :=
  (raise A).map ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (algebraMap A Â)).adjunction.unit.app _) ≫ (restrictRaise (algebraMap A Â)).hom.app _

/-- Extension of scalars commutes with étale restriction. -/
theorem scalarUnit_restrict : scalarUnit f N k ≫ (restrictAdicRaised G).map ((raise Â).map
      ((derivedBaseChange (algebraMap A Â)).map
        (DerivedCategory.Plus.ι.map (siteRestriction π f N k)))) =
    (raise A).map (DerivedCategory.Plus.ι.map (siteRestriction π f N k)) ≫
      scalarUnit (π ≫ f) N k := by
  let w := DerivedCategory.Plus.ι.map (siteRestriction π f N k)
  let ad := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction
  let w' := (derivedBaseChange (algebraMap A Â)).map w
  have h₁ := (restrictRaise (algebraMap A Â)).hom.naturality w'
  have h₂ := congrArg (raise A).map (ad.unit.naturality w)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  exact ((raise A).map_comp _ _).symm.trans (h₂.symm.trans ((raise A).map_comp _ _))

end Scalars

end Masullo.ADIV.PrimewiseComparisonUncompleted
