module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Change
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Target
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Kummer

/-!
# The marked algebra arrow induces the prescribed chart map

Paper: Complete I.3.5.3.1, pp. 102–103. The two markings are given independently by the site restriction and the Witt comparison. This proves their equation integrally, before inverting the period parameter and without analytic hypotheses.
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

private theorem post {D : Type*} [Category* D] {A B X Y Z : D}
    {u : X ⟶ A} {v : A ⟶ B} {w : B ⟶ Y} {g : X ⟶ Y}
    (h : u ≫ v ≫ w = g) (f : Y ⟶ Z) :
    u ≫ v ≫ w ≫ f = g ≫ f := by
  rw [← h, Category.assoc, Category.assoc]

theorem marked_continuous (X : Marked c) :
    (sourceIso c X).hom ≫ (integralModules c).app X ≫ (toContinuous c X).hom =
      IntegralLift.toContinuousEta c X.frame X.units := by
  erw [toContinuous_hom]
  have h := post (marked_kummer c X)
    (IntegralLift.raisePair μ ((edges X).extend ComplexShape.embeddingUpNat)).hom
  exact h.trans (Category.assoc _ _ _)

theorem marked_sections (X : Marked c) :
    (sourceIso c X).hom ≫ (integralModules c).app X ≫ toSections c X =
      IntegralLift.chartMap c X.frame := by
  refine Eq.trans ?_ (IntegralLift.chartMap_envelopes c X.frame X.units).symm
  exact post (marked_continuous c X)
    ((η).map (periodCechToModel c X.frame X.units) ≫ proEtaleToFormalSections c
      (smoothModel c X.base))

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
