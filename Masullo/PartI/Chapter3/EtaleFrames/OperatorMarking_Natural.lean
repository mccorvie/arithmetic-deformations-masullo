module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Target
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPeriod_Horizontal

/-!
# Naturality of the continuous target

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison of the divided algebra with the continuous complex carries the actual changes of completed units, including enlargement, to the maps on derived décalage.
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

private theorem transport {C : Type*} [Category* C]
    {X Y X' Y' X'' Y'' : C}
    {a : X ⟶ Y} {b : X' ⟶ Y'} {d : X'' ⟶ Y''}
    {u : X ⟶ X'} {v : Y ⟶ Y'} {i : X' ⟶ X''} {j : Y' ⟶ Y''}
    (h : a ≫ v = u ≫ b) (g : b ≫ j = i ≫ d) :
    a ≫ v ≫ j = (u ≫ i) ≫ d := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, g]

theorem continuous_natural {X Y : Marked c} (f : X ⟶ Y) :
    (targetModules c).map f ≫ (toContinuous c Y).hom =
      (toContinuous c X).hom ≫ (η).map ((liftComplex (Ainf c)).map
        (chartCochains c f.ring X.frame Y.frame X.units Y.units f.completed)) := by
  have sq := targetMark_natural c f.ring X.frame Y.frame X.units Y.units f.completed
  let a := HomologicalComplex.extendMap
    (chartCochains c f.ring X.frame Y.frame X.units Y.units f.completed) ComplexShape.embeddingUpNat
  erw [toContinuous_hom, toContinuous_hom]
  exact transport ((L).map_commSq (CommSq.mk sq)).w (IntegralLift.raisePair_natural μ a)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
