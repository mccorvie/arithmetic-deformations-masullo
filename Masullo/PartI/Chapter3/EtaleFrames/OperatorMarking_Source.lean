module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Class
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Derived

/-!
# Identification of the marked source with q-crystalline sections

Paper: Complete I.3.5.3.1, pp. 102–103. The identification is given by restriction to the actual small envelope, normalization of the nerve and the singleton comparison for commutative derived algebras.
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

/-- The specified q-crystalline identification of the underlying source. -/
@[expose] def sourceIso (X : Marked c) :
    (qSections Qb).obj X.base ≅ (sourceModules c).obj X :=
  @asIso _ _ _ _ (IntegralLift.toNormalized c X.frame)
    (IntegralLift.toNormalized_isIso c X.frame) ≪≫ (L).mapIso (Levels.sourceMark c X.frame)

theorem sourceIso_hom (X : Marked c) :
    (sourceIso c X).hom =
      IntegralLift.toNormalized c X.frame ≫ (L).map (Levels.sourceMark c X.frame).hom :=
  rfl

theorem slot_normalized {X Y : Marked c} (f : X ⟶ Y) :
    (qSections Qb).map f.ring ≫ IntegralLift.toNormalized c Y.frame =
      IntegralLift.toNormalized c X.frame ≫
        liftNormalizedMap (slotMap c f.ring X.frame Y.frame f.integral) := by
  unfold IntegralLift.toNormalized
  erw [← Category.assoc, smallRes_slotMap c f.ring X.frame Y.frame f.integral,
    Category.assoc, Category.assoc]
  congr 1
  apply (cancel_epi (normalizationLimit
    (smallNerve Qb X.base (framePolynomial Qb X.frame))).hom).mp
  erw [← Category.assoc, ← normalizationLimit_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
