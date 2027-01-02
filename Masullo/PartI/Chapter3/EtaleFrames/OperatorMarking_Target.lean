module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Class
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaAffineIntegral_Family

/-!
# Reading the divided Witt target on formal sections

Paper: Complete I.3.5.3.1, pp. 102–103. First use the comparison to décalage of continuous cochains. The second map uses the Čech augmentation followed by the geometric map from the pro-étale model to formal sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c

namespace Marked

open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory AlgebraRoof.Family
open scoped Simplicial

attribute [local instance] good modelNonunit SplitEnvelope.frameEnvelopes
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "μ" => BEPeriods.parameter c
local notation "ok" => allowed («R» := RW) μ

open AlgebraRoof OperatorSingleton
open Masullo.ADI.Scholze BEDecalage.Residue
open CategoryTheory.MonoidalClosed
open NormalizedLimit

local notation "Rf" => OperatorSingleton.realize (CommRingCat.of (Ainf c))
local notation "Ug" => AlgebraRoof.forget (CommRingCat.of (Ainf c))
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Base" => (forgetLists c ⋙ Unmarked.baseFunctor c)
local notation "Q₀" => DerivedCategory.Q

open GlobalComparison DirectComparison
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))
local notation "edges" X:max => continuousCochains c (EnlargedKummer.coeff c (Marked.frame X))
  (periodUnits c (Marked.frame X) (Marked.units X))

/-- The prescribed underlying identification before applying the Čech augmentation. -/
@[expose] def toContinuous (X : Marked c) :
    (targetModules c).obj X ≅ (η).obj ((liftComplex (Ainf c)).obj (edges X)) :=
  (L).mapIso (Levels.targetMark c X.frame X.units) ≪≫
    IntegralLift.raisePair μ ((edges X).extend ComplexShape.embeddingUpNat)

/-- The map to the geometric endpoint, constructed directly on the Witt side. -/
@[expose] def toSections (X : Marked c) :
    (targetModules c).obj X ⟶ formalSections c (smoothModel c X.base) :=
  (toContinuous c X).hom ≫ (η).map (periodCechToModel c X.frame X.units) ≫
    proEtaleToFormalSections c (smoothModel c X.base)

theorem toContinuous_hom (X : Marked c) :
    (toContinuous c X).hom = (L).map (Levels.targetMark c X.frame X.units).hom ≫
      (IntegralLift.raisePair μ ((edges X).extend ComplexShape.embeddingUpNat)).hom := rfl

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
