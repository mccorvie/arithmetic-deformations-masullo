module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Source
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Period

/-!
# Reading the Kummer map in the coefficient universe of the site

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison of the entire marked family, expressed in the universe of q-crystalline sections, gives the prescribed restriction followed by the integral Kummer arrow.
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

private theorem lift_path {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D)
    {A B M N : C} {Z : D} (z : Z ⟶ T.obj A) (i : A ⟶ B) (f : B ⟶ M) (j : M ⟶ N)
    (g : A ⟶ N) (h : i ≫ f ≫ j = g) :
    (z ≫ T.map i) ≫ T.map f ≫ T.map j = z ≫ T.map g := by
  rw [Category.assoc, ← T.map_comp, ← T.map_comp, h]

theorem marked_kummer (X : Marked c) :
    (sourceIso c X).hom ≫ (integralModules c).app X ≫
        (L).map (Levels.targetMark c X.frame X.units).hom =
      IntegralLift.toNormalized c X.frame ≫
        (L).map ((Q₀).map (IntegralLift.kummer c X.frame X.units)) := by
  erw [sourceIso_hom, integralModules_app]
  exact lift_path (L) _ _ _ _ _ (Levels.periodEdge_kummer c X.frame X.units)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
