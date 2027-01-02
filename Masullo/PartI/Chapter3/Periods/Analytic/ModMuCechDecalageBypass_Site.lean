module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap
import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Complete
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Décalage for the actual integral Witt arrow

Use the lifted continuous cochains as source. The target lives in the
universe of the pro-étale site, with no size restriction on its cohomology.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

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

private def raiseExtended (B : Type) [CommRing B] (X : CochainComplex (ModuleCat.{0} B) ℕ) :
    (Q (C := ModuleCat.{1} (LargeRing B))).obj
        ((((largeMod B).mapHomologicalComplex (.up ℕ)).obj X).extend embeddingUpNat) ≅
      Q.obj (((largeMod B).mapHomologicalComplex (.up ℤ)).obj (X.extend embeddingUpNat)) :=
  Q.mapIso (mapHomologicalComplexExtendIso (largeMod B) X embeddingUpNat)

/-- Paper: Complete I.3.5.3.1, p. 102. An almost comparison modulo p for
the actual Čech map suffices for the décalage step. -/
theorem integralFrameArrow_decalage (h : PreservesConstants c E F)
    (ha : Coefficient.Almost q (fun n => largeUp (Ainf c) (fractionalCharacter c n - (1 : WittVector q (PreTilt 𝒪[Cyclo.C c] q))))
      (integralFrameArrow c E F h)) :
    IsIso ((moduleLEta (periodMu c)).map (integralFrameArrow c E F h)) := by
  let K := (V).extend embeddingUpNat
  let e := raiseExtended (Ainf c) V
  refine Coefficient.isIso_of_smallSource K e q (fun n => fractionalCharacter c n - (1 : WittVector q (PreTilt 𝒪[Cyclo.C c] q)))
    (periodMu c).down (fraction_rec c) ?_ (integralFrameArrow c E F h)
    (frameModMu c F).1 (frameModMu c F).2 (formalPeriodSections_complete c (smoothModel c E)) ha
  exact ⟨_, (dividedXi_mul c 0).symm.trans (mul_comm _ _)⟩

/-- The comparison after the décalage of the first leg, on the specified
map over the original coefficient ring. -/
theorem frameToProEtale_of_almost (h : PreservesConstants c E F)
    (ha : Coefficient.Almost q (fun n => largeUp (Ainf c) (fractionalCharacter c n - (1 : WittVector q (PreTilt 𝒪[Cyclo.C c] q))))
      (integralFrameArrow c E F h)) :
    IsIso (frameToProEtale c E F (fixedFrameCechArrowOfConstants c E F h)) :=
  (isIso_comp_left_iff (GlobalComparison.frameDecalageIso c E F).hom _).mpr
    (fixedFrameCechArrow_of_integral c E F h (integralFrameArrow_decalage c E F h ha))

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
