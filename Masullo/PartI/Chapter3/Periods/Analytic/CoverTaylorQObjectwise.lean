module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Ready
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Objectwise
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent

/-!
# The Taylor comparison for a finite affine cover

Paper: Complete Theorems I.3.5.3.1–2, pp. 102–104. This comparison
precedes the construction of the smooth proper étale leg.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory
open Masullo.Complete.BettiLattices

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16.
Objectwise cover-level comparison identifying finite descent `periodCover c Y U` with the
unbounded derived limit of the coherent q-crystalline diagram `qDiagram (.period c) Y U`. -/
def coverTaylorQObjectwiseIso {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) :
    periodCover c Y U ≅
      (coverDerivedLimit U.intersections (Ainf c)).obj (qDiagram (.period c) Y U) :=
  periodCover_iso_rlim_periodDiagramCoherent c Y U ≪≫
    (coverDerivedLimit U.intersections (Ainf c)).mapIso
      (coherentHabiroToTaylorIso_taylorDiagram c Y U ≪≫ taylorToQDiagramIso c Y U)

/-- Defining formula of `coverTaylorQObjectwiseIso`. -/
theorem coverTaylorQObjectwiseIso_hom {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) :
    (coverTaylorQObjectwiseIso c Y U).hom =
      (periodCover_iso_rlim_periodDiagramCoherent c Y U).hom ≫
        (coverDerivedLimit U.intersections (Ainf c)).map
          ((coherentHabiroToTaylorIso_taylorDiagram c Y U).hom ≫
            (taylorToQDiagramIso c Y U).hom) := by
  rfl

end Masullo.Foundations.PrismaticSite.AOmega
