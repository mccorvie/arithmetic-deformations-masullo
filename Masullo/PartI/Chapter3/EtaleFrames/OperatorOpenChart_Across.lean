module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenChart_Completed

/-!
# Comparing the period sections with those on a local chart

Paper: Complete I.3.5.3.1, pp. 102–103. When the analytic objects are contained in the chart and their restrictions agree with the local diagram, the actual period arrow is invertible there.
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

theorem periodAcross_open (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* val X) (b : 𝒪[c.C] →+* val Y) (e : (adicPlus.map j.op).hom.comp a = b)
    (h : WittOnOpen c j hX hY a b e)
    (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ)
    (hx : ∀ i, ∃ W, Nonempty ((x.obj i).unop ⟶ (analyticProPost j hX hY).obj W))
    (y : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ) (s : x ⋙ (proChange j hX hY).op ⟶ y) [IsIso s] :
    IsIso (periodAcross c j hX hY a b e x y s) :=
  sectionsAcross_open (J X hX) (J Y hY) (analyticProPostAdj j hX hY) (post_supported j hX hY) x hx y s _
    (completedOnOpen c j hX hY a b e h)

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
