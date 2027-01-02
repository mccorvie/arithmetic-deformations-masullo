module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Underlying

/-!
# Identification on the underlying smooth rings

Paper: Complete I.3.5.3.1, pp. 102–103. The isomorphisms are prescribed, after restriction, by the
source and target markings already constructed. They carry the underlying
comparison to the integral q-crystalline comparison before localization.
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

open OperatorDescent
local notation "pr" => forgetLists c
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {A B : nerve (Unmarked c) ⟶ (TotalLoc.derivedAlgebras (CommRingCat.of (Ainf c))).obj}

/-- Frame independence on rings which admit very small frames. -/
@[expose] def unmarkedComparison :
    Unmarked.baseFunctor c ⋙ qSections Qb ⟶ Unmarked.baseFunctor c ⋙ IntegralLift.formalFunctor c :=
  IntegralLift.family c (Unmarked.baseFunctor c) (fun X => X.frames.some)

theorem unmarked_restrict :
    Functor.whiskerLeft (pr) (unmarkedComparison c) = chartComparison c :=
  IntegralLift.family_reindex c (Unmarked.baseFunctor c) (pr) (fun X => X.frames.some) (fun X => X.frame)

theorem comparison_transfer (z : Edge pt(A) pt(B))
    (h : Equivalent _ (Strings.arrows (F := markedSource c) (G := markedTarget c) (integral c))
      (nerveMap (pr) ≫ Strings.arrows z)) (ht : IsIso (targetComparison c)) :
    ∃ (i : Arrow.mk (integralModules c) ≅ Arrow.mk (Functor.whiskerLeft (pr) (comparison c z)))
      (l : Unmarked.baseFunctor c ⋙ qSections Qb ≅ modules c A)
      (m : modules c B ≅ Unmarked.baseFunctor c ⋙ IntegralLift.formalFunctor c),
      l.hom ≫ comparison c z ≫ m.hom = unmarkedComparison c ∧
      Functor.whiskerLeft (pr) l.hom = (sourceComparison c).hom ≫ i.hom.left ∧
      Functor.whiskerLeft (pr) m.hom = i.inv.right ≫ targetComparison c := by
  obtain ⟨i⟩ := comparison_square c z h
  exact ⟨i, OperatorDescent.Union.transfer (pr) (reachable c) (unionOperation c)
    (unmarkedComparison c) (comparison c z) (integralModules c)
    (sourceComparison c) (@asIso _ _ _ _ (targetComparison c) ht)
    ((chartComparison_eq c).trans (unmarked_restrict c).symm) i⟩

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
