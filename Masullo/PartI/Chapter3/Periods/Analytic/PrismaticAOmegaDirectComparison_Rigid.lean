module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison_Canonical

/-!
# First comparison on the fixed Kummer tower

The change of site is an equivalence. Only the analytic tilted-acyclicity
claim remains in the first leg of the fixed-frame comparison.
-/

public section
noncomputable section
open CategoryTheory Limits DerivedCategory Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard

namespace Masullo.Foundations.PrismaticSite.AOmega

open EnlargedKummer GlobalComparison Masullo.ADI.Scholze
open Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
variable [PeriodPair c] (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

namespace DirectComparison

/-- The completed Witt complex is carried isomorphically to the smooth
model, also after derived reduction modulo p. -/
theorem rigid_reduced :
    IsIso ((derivedReduction (p : ℕ)).map (FixedCech.rigidPeriodTransport c E)) := by
  have := FixedCech.rigidPeriodTransport_isIso c E
  exact Functor.map_isIso _ _

/-- Paper: Complete I.3.5.3.1, p. 102. The actual Čech comparison after
décalage is invertible under tilted acyclicity. -/
theorem first_leg
    (ha : AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E)) :
    IsIso ((largeModuleLEta (Ainf c) (ULift.down (periodMu c))).map
      (canonicalFixedFrameCechArrow c E F)) :=
  leg_one_of_acyclicity c E F ha (rigid_reduced c E)

/-- Both analytic legs from tilted acyclicity and the comparison with
formal sections, on the named canonical morphism. -/
theorem two_legs
    (ha : AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E))
    (hs : IsIso (proEtaleToFormalSections c (smoothModel c E))) :
    IsIso (canonicalFixedFrameToFormal c E F) :=
  FixedCech.canonicalFixedFrameToFormal_of_acyclicity c E F ha (rigid_reduced c E) hs

end DirectComparison
end Masullo.Foundations.PrismaticSite.AOmega
