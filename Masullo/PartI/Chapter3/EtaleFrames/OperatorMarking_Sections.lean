module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Natural

/-!
# Naturality at the formal endpoint

Paper: Complete I.3.5.3.1, pp. 102–103. Use the comparison for the map of Čech complexes and the geometric pro-étale to formal map. This argument does not use invertibility of the comparison.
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

private theorem paste {D : Type*} [Category* D] {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : D}
    {v₁ : A₁ ⟶ B₁} {v₂ : B₁ ⟶ C₁} {v₃ : C₁ ⟶ D₁}
    {w₁ : A₂ ⟶ B₂} {w₂ : B₂ ⟶ C₂} {w₃ : C₂ ⟶ D₂}
    {a : A₁ ⟶ A₂} {b : B₁ ⟶ B₂} {g : C₁ ⟶ C₂} {d : D₁ ⟶ D₂}
    (ha : a ≫ w₁ = v₁ ≫ b) (hb : b ≫ w₂ = v₂ ≫ g) (hc : g ≫ w₃ = v₃ ≫ d) :
    a ≫ w₁ ≫ w₂ ≫ w₃ = (v₁ ≫ v₂ ≫ v₃) ≫ d := by
  rw [← Category.assoc, ha, Category.assoc, ← Category.assoc b, hb,
    Category.assoc, hc, Category.assoc, Category.assoc]

open PullbackClosure FormalLeg.PushComposition

theorem target_natural {X Y : Marked c} (f : X ⟶ Y) :
    (targetModules c).map f ≫ toSections c Y =
      toSections c X ≫ (IntegralLift.formalFunctor c).map f.ring := by
  have h := periodCechToModel_change c f.ring X.frame Y.frame X.units Y.units f.completed
  exact paste (continuous_natural c f) ((η).map_commSq (CommSq.mk h)).w
    (FrameMap.formal_change c f.ring)

/-- The target has its own marking by formal sections over the whole marked category. -/
@[expose] def targetComparison : targetModules c ⟶ (Base) ⋙ IntegralLift.formalFunctor c where
  app := toSections c
  naturality _ _ f := target_natural c f

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
