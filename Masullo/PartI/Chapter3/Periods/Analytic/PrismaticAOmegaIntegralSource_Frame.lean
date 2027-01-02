module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Jackson
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly

/-!
# Integral comparison on a fixed frame

The q-crystalline site and décalage of the continuous cochains of the
Kummer tower are compared before any localization at μ. Compatibility
with enlargement to larger unit families is a separate assertion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource

open CategoryTheory Masullo.ADI.Scholze EnlargedKummer GlobalComparison
open FixedAssembly JacksonLog
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Passing through the
framed integral Taylor object, identify the q-crystalline source with
the décalage of continuous cochains on the fixed frame. -/
def source : (qSections (.period c)).obj E ≅ frameDecalage c E F :=
  (taylorQ c).symm.app E ≪≫ taylorJacksonIso c F ≪≫
    (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.mapIso
      (DerivedCategory.Q.mapIso
        ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso (completionComparison c F)) ≪≫
          qOmegaTowerIso c F)
/-- The actual composite underlying the source comparison. -/
theorem source_hom :
    (source c E F).hom =
      (taylorQ c).inv.app E ≫ (taylorJacksonIso c F).hom ≫
        (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.map
          (DerivedCategory.Q.map ((ComplexShape.embeddingUpNat.extendFunctor _).map
            (completionComparison c F).hom) ≫ (qOmegaTowerIso c F).hom) := by
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource
