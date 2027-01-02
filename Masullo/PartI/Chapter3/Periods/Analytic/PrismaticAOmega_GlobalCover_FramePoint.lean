module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_PointPull
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePairPoint

/-!
# Evaluation at a live terminal chart

Paper: Complete I.3.5.3.2, pp. 103–104. Identify the component of the comparison at a
terminal framed chart with the integral frame map after the prescribed formal pullback.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {I J : Type} [SmallCategory I] [SmallCategory J]
  {s : I ⥤ Factor} {t : J ⥤ Factor}
  (A : Charts Y (s ⋙ Factor.rings)) (D : QIntegralModel c Y)
  (B : Charts X (t ⋙ Factor.rings)) (E : QIntegralModel c X)

local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "μ" => periodMu c
local notation "x" => Charts.opens A D
local notation "N" => ν_formal (QIntegralModel.atlas D)

open CoverRows DerivedCech FixedCech AtlasOpens
local notation "t" => (x ⋙ Functor.op N)
attribute [local instance] uliftCategory
local notation "a" => bases A D

variable (i : I)
local notation "L" => Factor.rings.obj (Functor.obj s i)
local notation "Fr" => Factor.frames (Functor.obj s i)

local notation "h₀" => Marked.coverCriterion c

open Masullo.ADI.Scholze
local notation "Z" => formalZariski (QIntegralModel.a D)
local notation "O" => AΩ_formal c (QIntegralModel.atlas D)

open BEDecalage CechLimit.Restriction GlobalComparison
local notation "ψ" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "N₀" => (ModuleCat (Ainf c) : Type 2)
local notation "j₀" => Functor.obj (CategoryTheory.evaluation I N₀) i
local notation "Lower" => (ModuleCat.restrictScalars (largeUp (Ainf c)) : (ModuleCat (LargeRing (Ainf c)) : Type 2) ⥤ N₀)
local notation "low" => Functor.mapDerivedCategory Lower
local notation "φ" => Functor.mapDerivedCategoryFactors Lower
local notation "K" => (s ⋙ kummerOnFactors c)
local notation "τ" => largeModuleLEtaIso (Ainf c) μ

attribute [local instance] Marked.good modelNonunit SplitEnvelope.frameEnvelopes

local notation "J₁" => Chart.model (Charts.chart A i) D
local notation "hj" => Chart.model_over (Charts.chart A i) D
local notation "pull" => formalSections_pullback c (smoothModel c L) (QIntegralModel.atlas D) J₁ hj
local notation "P₁" => proEtaleToFormalSections c (smoothModel c L)
local notation "ev₀" => Functor.mapDerivedCategory j₀
local notation "conv" => largeModuleLEta (Ainf c) (ULift.down μ)
local notation "m₀" => Functor.obj s i
variable [hX : Nontrivial ((qTarget (.period c)).obj (Factor.rings.obj (s.obj i)))]
local notation "live" => liveMark c m₀ hX
local notation "cont" => Functor.obj (Marked.edgePlain c) live

theorem chart_component (hs : IsTerminal ((x).obj i).unop) (ht : IsTerminal ((t).obj i).unop) :
    (collectQEval K i).inv ≫ (ev₀).map (factorComparison A D).hom ≫
      (scalarAt ψ i).hom.app (atRows A D) ≫ (low).map ((atTop Z R₀ x i hs).hom.app O) ≫ pull =
    (livePairs c m₀).hom ≫ (IntegralLift.raisePair (BEPeriods.parameter c) cont).hom ≫
      (conv).map (periodCechToModel c (Marked.frame live) (Marked.units live)) ≫ P₁ := by
  have heq := congrArg (· ≫ pull) (lower_point A D i hs ht)
  erw [Category.assoc, Category.assoc ((ev₀).map _), Category.assoc ((scalarAt ψ i).hom.app _),
    Category.assoc (Q.map _), Category.assoc ((φ).inv.app _), pull_point A D i hs ht,
    integral_point A D i ht] at heq
  refine heq.trans ?_
  have h := congrArg (· ≫ (τ).inv.app (Marked.proSections c live) ≫ P₁)
    (live_geometric c m₀ h₀)
  erw [Category.assoc, Category.assoc ((φ).inv.app _),
    Category.assoc (livePairs c m₀).hom, Category.assoc (IntegralLift.raisePair _ _).hom,
    Category.assoc ((conv).map _), Iso.hom_inv_id_app_assoc] at h
  exact h

theorem frame_point (hs : IsTerminal ((x).obj i).unop) :
    (pointKummer c).hom.app m₀ ≫ (collectQEval K i).inv ≫
      (ev₀).map (factorComparison A D).hom ≫ (scalarAt ψ i).hom.app (atRows A D) ≫
      (low).map ((atTop Z R₀ x i hs).hom.app O) ≫ pull =
    (qLowerComplexIso (.period c)).hom.app L ≫ IntegralLift.chartMap c Fr := by
  erw [chart_component A D i hs (analytic_terminal D hs),
    ← Category.assoc ((pointKummer c).hom.app m₀), pointKummer_live c m₀,
    IntegralLift.chartMap_eq c Fr ⊥, Category.assoc, Category.assoc (IntegralLift.toNormalized c Fr)]
  erw [IntegralLift.toFormal, IntegralLift.toContinuousEta,
    Category.assoc (IntegralLift.toNormalized c Fr),
    Category.assoc _ (IntegralLift.raisePair (BEPeriods.parameter c) cont).hom]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
