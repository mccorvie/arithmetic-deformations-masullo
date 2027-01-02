module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_OnLimits

/-!
# Evaluation of the simultaneous comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the map after evaluation at one
index with the actual restriction and comparison of resolutions.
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


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

namespace Frames

open DerivedCategory PointResolution Masullo.ADII ToricNerve

variable {I : Type} [SmallCategory I] (P : Frames I)
local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b)
  (op (CategoryTheory.Functor.obj (Frames.rings P) i))
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)


open AlgebraicTopology ChartSite.NormalizedLimit
open Masullo.Foundations.PrismaticSite.CoherentLimit

local notation "Mw" => (ModuleCat W : Type 2)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

attribute [local instance] limAllAdditive limTestAdditive

theorem restrictAll_eval (i : I) :
    (((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ).map (P.restrictAll c) =
      (((P.restrictMap c).app i).hom ≫ (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((CategoryTheory.evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom)) ≫ (limEvalIso (P.injectiveAll c).obj i).inv := by
  have h₀ : (((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ).map (P.limRestricted c).inv =
      (limEvalIso (P.restrictedAll c).obj i).inv := by
    ext n : 1
    rfl
  have h₁ := limEvalIso_natural (P.resolveAll c).hom i
  have h₂ : (limEvalIso (P.restrictedAll c).obj i).inv ≫
      (((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ).map
        ((lim.mapHomologicalComplex upZ).map (P.resolveAll c).hom) =
      (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((CategoryTheory.evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom) ≫ (limEvalIso (P.injectiveAll c).obj i).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₁
  let E := ((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ
  dsimp only [restrictAll]
  rw [E.map_comp, E.map_comp, h₀]
  erw [h₂]
  exact (Category.assoc _ _ _).symm


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
