module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Sections
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Formula

/-!
# The comparison on the category of marked charts

Paper: Complete I.3.5.3.1, pp. 102–103. The underlying natural transformation equals the integral map to formal sections with its named geometric pullbacks. The proof of this identity has no acyclicity or invertibility premise.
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

/-- The prescribed marked diagram of ordinary integral comparisons. -/
@[expose] def chartComparison :
    (Base) ⋙ qSections Qb ⟶ (Base) ⋙ IntegralLift.formalFunctor c :=
  IntegralLift.family c (Base) (fun X => X.frame)

theorem chartComparison_eq :
    (sourceComparison c).hom ≫ integralModules c ≫ targetComparison c = chartComparison c := by
  apply NatTrans.ext
  exact funext (marked_sections c)

theorem modules_isIso (he : (integral c).IsEquivalence) :
    IsIso (integralModules c) := by
  have : IsIso (integralClass c) := readEdge_isIso (integral c) he
  exact (Functor.isoWhiskerRight (asIso (integralClass c)) (readModules c)).isIso_hom

theorem target_isIso_iff (he : (integral c).IsEquivalence) :
    IsIso (targetComparison c) ↔ IsIso (chartComparison c) := by
  have hs : IsIso (sourceComparison c).hom := (sourceComparison c).isIso_hom
  have := modules_isIso c he
  rw [← chartComparison_eq]
  exact ((isIso_comp_left_iff (sourceComparison c).hom _).trans
    (isIso_comp_left_iff (integralModules c) (targetComparison c))).symm

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
