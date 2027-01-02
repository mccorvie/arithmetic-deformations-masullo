module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Diagram
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Algebras

/-!
# The derived transformation underlying the coherent integral edge

Paper: Complete I.3.5.3.1, pp. 102–103. The transformation in the homotopy category of algebras comes with its component formula. Applying the singleton functor and lifting modules gives a natural transformation in the universe of the q-crystalline site.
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

/-- The entire natural transformation of derived algebras, on marked charts. -/
@[expose] def integralClass : envelopes c ⋙ (Rf) ⟶ dividedPowers c ⋙ (Rf) :=
  readEdge (integral c)

theorem integralClass_app (X : Marked c) :
    (integralClass c).app X = homMk (Levels.periodEdge c X.frame X.units) :=
  readEdge_app (integral c) X _ (integral_at c X)

/-- The forgetful functor followed by the change of universe. -/
@[expose] def readModules :
    (TotalLoc.derivedAlgebras RW).obj.HomotopyCategory ⥤
      DerivedCategory (ModuleCat.{1} (Ainf c)) := (Ug) ⋙ (L)

@[expose] def sourceModules := (envelopes c ⋙ (Rf)) ⋙ readModules c
@[expose] def targetModules := (dividedPowers c ⋙ (Rf)) ⋙ readModules c

@[expose] def integralModules : sourceModules c ⟶ targetModules c :=
  Functor.whiskerRight (integralClass c) (readModules c)

theorem integralModules_app (X : Marked c) :
    (integralModules c).app X =
      (L).map ((Ug).map (homMk (Levels.periodEdge c X.frame X.units))) := by
  rw [integralModules, Functor.whiskerRight_app, integralClass_app]
  rfl

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
