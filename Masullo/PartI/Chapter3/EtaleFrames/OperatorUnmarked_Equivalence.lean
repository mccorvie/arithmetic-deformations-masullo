module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Geometry
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Algebra

/-!
# E∞ comparison on nonempty very small rings

Paper: Complete I.3.5.3.1, pp. 102–103. All arrows of the smooth base rings are allowed. The
equivalence is one edge of the functor quasicategory and its underlying
ordinary comparison is the integral map under both prescribed markings.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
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

open OperatorDescent
local notation "pr" => forgetLists c
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)


theorem unmarked_algebra_comparison (h : ∀ X, CoverCriterion c X)
    (g : ∀ X, formalCriterion c X) :
    ∃ (A B : nerve (Unmarked c) ⟶ (D₀).obj) (z : Edge pt(A) pt(B)),
      z.IsEquivalence ∧
      Equivalent _ (Strings.arrows (F := markedSource c) (G := markedTarget c) (integral c))
        (nerveMap (pr) ≫ Strings.arrows z) ∧
      ∃ (i : Arrow.mk (integralModules c) ≅ Arrow.mk (Functor.whiskerLeft (pr) (comparison c z)))
      (l : Unmarked.baseFunctor c ⋙ qSections Qb ≅ modules c A)
      (m : modules c B ≅ Unmarked.baseFunctor c ⋙ IntegralLift.formalFunctor c),
      l.hom ≫ comparison c z ≫ m.hom = unmarkedComparison c ∧
      Functor.whiskerLeft (pr) l.hom = (sourceComparison c).hom ≫ i.hom.left ∧
      Functor.whiskerLeft (pr) m.hom = i.inv.right ≫ targetComparison c := by
  obtain ⟨A, B, z, hz, he⟩ := descend_of_covers c h
  exact ⟨A, B, z, hz, he, comparison_transfer c z he (target_isIso c h g)⟩

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
