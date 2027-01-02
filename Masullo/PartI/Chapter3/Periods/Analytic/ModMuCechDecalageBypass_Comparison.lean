module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Model
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Site

/-!
# Fixed-frame comparison on the ordinary Čech augmentation

We can remove both scalar extension and completion from the remaining
reduced comparison while keeping the actual canonical arrow throughout.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open Masullo.ADIV.PrimeComparison.FiniteFixed
open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open DerivedCategory HomologicalComplex ComplexShape Masullo.ADI.Scholze
open ModMuBypass TauCeti TauCeti.AdicSpace KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 2000] frameSheafify frameGrothendieck

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

local notation "q" => (p : ℕ)
local notation "D" => smoothModel c E
local notation "R" => LargeRing (Ainf c)
local notation "V" => continuousCochains c (coeff c F) (frameUnits c F)

local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "M" => analyticPeriodModule c (affineGenericScalars c E) hn
local notation "Z" => frameCechToSections c E F R M
local notation "α" => fun n => largeUp (Ainf c)
  (fractionalCharacter c n - (1 : WittVector q (PreTilt 𝒪[Cyclo.C c] q)))

/-- The reduction of the ordinary Čech augmentation suffices if Witt
evaluation and rigid transport induce equivalences. -/
theorem integralFrameArrow_almost_of_cech (h : PreservesConstants c E F)
    (hw : IsIso (toFrameWittCech c E F h))
    (hr : IsIso ((derivedReduction q).map (rigidPeriodTransport c E)))
    (ht : Coefficient.Almost q α Z) :
    Coefficient.Almost q α (integralFrameArrow c E F h) := by
  have he : IsIso (extendMap (toFrameWittCech c E F h) embeddingUpNat) :=
    @Functor.map_isIso _ _ _ _ _ _ (embeddingUpNat.extendFunctor _) _ hw
  let W := (Q (C := ModuleCat.{1} R)).map (extendMap (toFrameWittCech c E F h) embeddingUpNat)
  have hw' : IsIso W := by unfold W; infer_instance
  exact Coefficient.almost_pre q α W _ (Functor.map_isIso _ _)
    (Coefficient.almost_post q α Z (completeToModel c E) ht (completeToModel_modP c E hr))

/-- Paper: Complete I.3.5.3.1, p. 102. The first leg of the framed
comparison, conditional only on the three stated local inputs. -/
theorem frameToProEtale_of_cech (h : PreservesConstants c E F)
    (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E))
    (hr : IsIso ((derivedReduction q).map (rigidPeriodTransport c E)))
    (ht : Coefficient.Almost q α Z) :
    IsIso (frameToProEtale c E F (fixedFrameCechArrowOfConstants c E F h)) :=
  frameToProEtale_of_almost c E F h
    (integralFrameArrow_almost_of_cech c E F h
      (toFrameWittCech_isIso_of_acyclicity c E F h ha) hr ht)

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
