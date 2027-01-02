module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Inversion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Sections
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Periods
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Push
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Site

/-!
# Transporting the small diagram through the rigid model

Paper: Complete I.3.5.3.1, pp. 102–103. The completed coefficient arrow and the comparison on a family of corresponding opens are isomorphisms.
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


variable (E) in
theorem smoothCompletion_isIso :
    IsIso (completionAcross (proChange m hX hD)
      (wittModuleChange c m hX hD a b (smoothModelRigidIso_scalars c E)) p.val) := by
  have := completeTowerInjectives J R₀
  have := completeTowerInjectives L R₀
  have := FixedCech.Rigid.proPushEquivalence m hX hD (ModuleCat.{1} R₀)
  have := PrincipalOpens.wittModuleChange_isIso c E
  have hi := FixedCech.Rigid.koszulCompletionPush_isIso J L R₀ (proChange m hX hD) p.val
    (wittModuleChange c m hX hD a b (smoothModelRigidIso_scalars c E))
  unfold completionAcross
  refine IsIso.comp_isIso' (by infer_instance) ?_
  refine IsIso.comp_isIso' hi ?_
  exact ((derivedPush J L R₀ (proChange m hX hD)).mapIso
    (eqToIso (completeDerived_eq L R₀ p.val (analyticPeriodModule c b hD)).symm)).isIso_hom

variable (E) in
theorem smoothTransport_isIso
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ)
    (z : I ⥤ (AnalyticProEtale (ModelCover.rigid D) hD)ᵒᵖ)
    (s : x ⋙ (proChange m hX hD).op ⟶ z) [IsIso s] :
    IsIso (periodAcross c m hX hD a b (smoothModelRigidIso_scalars c E) x z s) := by
  exact @sectionsAcross_isIso _ _ _ _ J L R₀ _ (proChange m hX hD) _ _ I _ x z s _ _ _
    (smoothCompletion_isIso c E) (by infer_instance)

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
