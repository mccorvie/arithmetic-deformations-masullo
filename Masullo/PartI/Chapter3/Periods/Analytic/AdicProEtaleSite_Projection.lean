module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite

/-!
# The analytic pro-étale projection

Paper: Complete, I.3.5.3.1–2, pp. 102–104. The site uses the generated
topology of BMS §5.2. The unbounded derived functor uses the standard
localizations of the two categories of complexes of abelian sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits TauCeti AnalyticSite

universe u

variable (X : AdicSpace.{u})

/-- Paper: Complete, I.3.5.3.1, p. 102. The full subcategory of the pro-category
of the small analytic étale site presented by finite étale surjections. -/
@[expose] def AnalyticProEtale (hX : X.IsLocallyNoetherianAnalytic) := (objects (analyticData X hX)).FullSubcategory

instance analyticProCategory (hX : X.IsLocallyNoetherianAnalytic) : Category (AnalyticProEtale X hX) :=
  inferInstanceAs (Category (objects (analyticData X hX)).FullSubcategory)

/-- Paper: Complete, I.3.5.3.1, p. 102. The analytic pro-étale topology. -/
@[expose] def analyticTopology (hX : X.IsLocallyNoetherianAnalytic) : GrothendieckTopology (AnalyticProEtale X hX) :=
  ProEtaleSite (analyticData X hX)

/-- Paper: Complete, I.3.5.3.1, p. 102. The site functor for the projection. -/
@[expose] def ν_X (hX : X.IsLocallyNoetherianAnalytic) : AnalyticEtale X ⥤ AnalyticProEtale X hX := ν (analyticData X hX)

instance analyticProjectionLex (hX : X.IsLocallyNoetherianAnalytic) : PreservesFiniteLimits (ν_X X hX) :=
  νLex (analyticData X hX)

instance analyticProjectionContinuous (hX : X.IsLocallyNoetherianAnalytic) :
    (ν_X X hX).IsContinuous (AnalyticEtale.topology X) (analyticTopology X hX) := by
  rw [← analyticEtaleSite_eq X hX]
  have := AnalyticEtale.finiteLimits hX
  exact νContinuous (analyticData X hX)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete, I.3.5.3.1, p. 102. The unbounded derived direct image.
The target topology equals the analytic étale topology by `analyticEtaleSite_eq`. -/
@[expose] def Rν_X (hX : X.IsLocallyNoetherianAnalytic) :
    DerivedCategory (Sheaf (ProEtaleSite (analyticData X hX)) AddCommGrpCat.{u+1}) ⥤
      DerivedCategory (Sheaf (EtaleSite (analyticData X hX)) AddCommGrpCat.{u+1}) :=
  letI := AnalyticEtale.finiteLimits hX
  Rν (analyticData X hX)

end Masullo.Foundations.PrismaticSite.ProEtale
