module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Square
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ModelSquare

/-!
# The formal coefficient map after rigidification

Paper: Complete I.3.5.3.1, pp. 102–103. The pullback for the smooth model uses the same completed Witt morphism as the fixed chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


open FixedCech ConstantsArrow CoverRows PullbackClosure ProperPullback FormalLeg
open TauCeti.AdicSpace ProEtale TauCeti GlobalComparison AnalyticSite Analytification AnalyticEtale
open DirectComparison.Refinement
open scoped NormedField Valued
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck towerLimitAdditive
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Stacks.DerivedFunctor PullbackFinal PrincipalOpens ConstantsAssembly
variable {I : Type} [SmallCategory I]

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
local notation "R₀" => (ULift (Ainf c) : Type 1)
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


theorem smooth_completionAcross :
    formalPeriodComplex_pullback c D' D (smoothModelMap c f) (smoothModelMap_over c f) =
      completionAcross v (wittModuleChange c n hD hD' b b' hn) p.val := by
  rw [formalPeriodComplex_pullback_eq, formal_witt_module]
  rfl

theorem smooth_periodAcross (z : I ⥤ (AnalyticProEtale (ModelCover.rigid D) hD)ᵒᵖ)
    (z' : I ⥤ (AnalyticProEtale (ModelCover.rigid D') hD')ᵒᵖ)
    (s : z ⋙ (v).op ⟶ z') :
    periodAcross c n hD hD' b b' hn z z' s =
      PointwiseEta.sectionsAcross L L' v z z' s
        (formalPeriodComplex_pullback c D' D (smoothModelMap c f) (smoothModelMap_over c f)) := by
  rw [smooth_completionAcross]
  rfl

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
