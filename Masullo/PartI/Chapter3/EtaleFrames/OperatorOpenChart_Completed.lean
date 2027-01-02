module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenPeriod_Extension
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenCompletion
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFormalPost

/-!
# The coefficient comparison on an analytic open immersion

Paper: Complete I.3.5.3.1, pp. 102–103. For an open immersion, invertibility of the ordinary inverse image comparison for Witt sheaves implies invertibility after completion and inverse image.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open FixedCech ConstantsArrow CoverRows PullbackClosure ProperPullback FormalLeg
open TauCeti.AdicSpace ProEtale TauCeti GlobalComparison AnalyticSite Analytification AnalyticEtale
open DirectComparison.Refinement
open scoped NormedField Valued
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck towerLimitAdditive
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open Stacks.DerivedFunctor PullbackFinal PrincipalOpens ConstantsAssembly
open PointwiseEta

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y : AdicSpace.{0}} {I : Type} [SmallCategory I]

local notation "J" t:max H:max => ProEtale.analyticTopology t H
local notation "R" => (ULift (Ainf c) : Type 1)
local notation "val" t:max => adicPlus.obj (op t)

variable (j : Y ⟶ X) [PreAdicSpace.IsOpenImmersion j.hom]

/-- The ordinary module statement needed on the open. -/
@[expose] def WittOnOpen (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* val X) (b : 𝒪[c.C] →+* val Y) (e : (adicPlus.map j.op).hom.comp a = b) : Prop :=
  IsIso ((((proChange j hX hY).sheafAdjunctionContinuous (ModuleCat.{1} R) (J X hX) (J Y hY)).homEquiv _ _).symm
    (wittModuleChange c j hX hY a b e))

theorem post_supported (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    Supported (analyticProPostAdj j hX hY) :=
  fun {_ _} k => analyticProPost_counit_iso j hX hY k

theorem completedOnOpen (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* val X) (b : 𝒪[c.C] →+* val Y) (e : (adicPlus.map j.op).hom.comp a = b)
    (h : WittOnOpen c j hX hY a b e) :
    IsIso ((derivedPull (J X hX) (J Y hY) R (proChange j hX hY)).map
      (completionAcross (proChange j hX hY) (wittModuleChange c j hX hY a b e) l.val)) := by
  have hh : Supported (analyticProPostAdj j hX hY) := post_supported j hX hY
  have := extensionExact (J Y hY) (J X hX) R (analyticProPostAdj j hX hY) hh
  let i := pushFullyFaithful (J X hX) (J Y hY) R (analyticProPostAdj j hX hY)
  have := i.full
  have := i.faithful
  exact CoverRows.derivedPull_map_completionAcross_isIso (J X hX) (J Y hY) R (proChange j hX hY)
    (leftAdjoint (J X hX) (J Y hY) R (analyticProPostAdj j hX hY)) l.val _ h

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
