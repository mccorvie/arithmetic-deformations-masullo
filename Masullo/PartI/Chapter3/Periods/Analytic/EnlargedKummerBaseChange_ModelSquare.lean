module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_RigidWitt
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_FormalWitt
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittSquare

/-!
# Comparison of the two routes through rigidification

Paper: Complete I.3.5.3.1, p. 102. The smooth-model square commutes after completion for every arrow of smooth algebras.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback PullbackFinal
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] frameSheafify frameGrothendieck
attribute [local instance] towerLimitAdditive completeTowerInjectives

open ProEtale TauCeti GlobalComparison
open AnalyticSite Analytification AnalyticEtale
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Masullo.ADI.Scholze
open PullbackClosure

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')

local notation "X" => affineGeneric c E
local notation "Y" => affineGeneric c E'
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hY" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "hD" => rigid_analytic D
local notation "hD'" => rigid_analytic D'
local notation "R" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology X hX
local notation "K" => ProEtale.analyticTopology Y hY
local notation "L" => ProEtale.analyticTopology (ModelCover.rigid D) hD
local notation "L'" => ProEtale.analyticTopology (ModelCover.rigid D') hD'
local notation "a" => affineGenericScalars c E
local notation "a'" => affineGenericScalars c E'
local notation "b" => Specialization.scalars D
local notation "b'" => Specialization.scalars D'
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "m'" => Iso.hom (smoothModelRigidIso c E')
local notation "n" => smoothFormalMap c f
local notation "r" => affineGenericMap c f
local notation "hn" => formalMap_scalars c D' D (smoothModelMap c f) (smoothModelMap_over c f)
local notation "u" => proChange r hX hY
local notation "v" => proChange n hD hD'

theorem smooth_completion_witt :
    completedWittMap c m hX hD a b (smoothModelRigidIso_scalars c E) ≫
      completedWittMap c n hD hD' b b' hn =
    completedWittMap c r hX hY a a' (affineGenericScalars_natural c f) ≫
      completedWittMap c m' hY hD' a' b' (smoothModelRigidIso_scalars c E') :=
  completedWittMap_square c m n hX hD hD' a b b' r m' hY a'
    (smoothModelRigidIso_natural c f) (smoothModelRigidIso_scalars c E) hn
    (affineGenericScalars_natural c f) (smoothModelRigidIso_scalars c E')

@[expose] def modelPeriodChange :
    (RΓ L R).obj (formalPeriodComplex c D) ⟶ (RΓ L' R).obj (formalPeriodComplex c D') :=
  sectionsMap L L' R v
    (formalPeriodComplex_pullback c D' D (smoothModelMap c f) (smoothModelMap_over c f))

theorem modelPeriodChange_completed :
    modelPeriodChange c f ≫ (RΓ L' R).map (eqToHom (formalPeriodComplex_completion c D')) =
      (RΓ L R).map (eqToHom (formalPeriodComplex_completion c D)) ≫
        completedWittMap c n hD hD' b b' hn :=
  formal_completed_witt c D' D (smoothModelMap c f) (smoothModelMap_over c f)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
