module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Cochains

/-!
# Roos comparison for a change of marked prism tests

Paper: Complete Theorem II.3.8.2.1, p. 208. Both comparison maps are quasi-isomorphisms on the stated complexes.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos ChaoticNerve
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.SectionModels Masullo.Roos SiteSquare

universe u

open TauCeti
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {X Y Z : PadicFormalTarget P}


open HomologicalComplex HodgeTateChart
local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℕ)
local notation "lower" => low P.obj.carrier

variable {K : SimplexCategory ⥤ (Site P X)ᵒᵖ} {L : SimplexCategory ⥤ (Site P Y)ᵒᵖ}
  (f : Y ⟶ X) (τ : K ⟶ L ⋙ (siteMap f).op)

/-- Enrich the strings of tests by choices of root arrows. -/
@[expose] def withRoots (x : (Site P X)ᵒᵖ) : sectionObjC P X ⟶ rootedRows x :=
  (mc (lower)).map (rootRoos (deltaPre P X) x)

/-- Evaluate a simplex on the roots of a string. -/
@[expose] def byRoots (hK : IsNerve K) :
    (mc (lower)).obj (cochainsUp X K) ⟶ rootedRows (K.obj ⦋0⦌) :=
  (mc (lower)).map (nerveRoos hK (deltaPre P X))

theorem withRoots_quasiIso (hK : IsNerve K) : QuasiIso (withRoots (K.obj ⦋0⦌)) := by
  have := rootRoos_quasiIso (deltaPre P X) hK.weak
  exact quasiIso_map_of_preservesHomology _ _

theorem byRoots_quasiIso (hK : IsNerve K) : QuasiIso (byRoots hK) := by
  exact quasiIso_map_of_preservesHomology _ _ (hφ := nerveRoos_quasiIso (deltaPre P X) hK)

theorem withRoots_pull :
    withRoots (K.obj ⦋0⦌) ≫ rootedPull f (τ.app ⦋0⦌) =
      sectionMapC P f ≫ withRoots (L.obj ⦋0⦌) := by
  let U := mc (lower)
  exact (U.map_comp _ _).symm.trans ((congrArg U.map
    (rootRoos_change (siteMap f).op (restrictCoefficient f) (τ.app ⦋0⦌))).trans (U.map_comp _ _))

theorem byRoots_pull (hK : IsNerve K) (hL : IsNerve L) :
    byRoots hK ≫ rootedPull f (τ.app ⦋0⦌) =
      nerveRestriction f τ ≫ byRoots hL := by
  let U := mc (lower)
  exact (U.map_comp _ _).symm.trans ((congrArg U.map
    (nerveRoos_change (siteMap f).op τ (restrictCoefficient f) hK hL)).trans (U.map_comp _ _))

end Masullo.ADIV.PrimeComparison.MarkedDescent
