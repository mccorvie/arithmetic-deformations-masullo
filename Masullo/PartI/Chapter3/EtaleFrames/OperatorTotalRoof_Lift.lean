module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Base

/-!
# The algebra comparison lying above the determined arrow

Paper: Complete I.3.5.3.1, pp. 102–103. The identification of the descended map is forced on the category of all covers by the marks of the two Čech totalizations.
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


open Masullo.Complete.EInfinity

namespace Principal.Tuple

open Masullo.ADII.Higher SSet AlgebraRoof.Family
open scoped Simplicial

local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
open CechLimit OperatorDescent



local notation "μ" => BEPeriods.parameter c
local notation "U" => Factor.evaluations c
local notation "Ind" => Atlas × SimplexCategory
local notation "δ" => Rows.derived RW Atlas SimplexCategory

local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Big" => DerivedCategory (ModuleCat (Ainf c) : Type 2)
local notation "Sm" => ULiftHom smoothZ.FullSubcategory
local notation "P" => Atlas.projection
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)

local notation "Q₀" => qSections (QBase.period c)
local notation "F₀" => IntegralLift.formalFunctor c

local notation "readM" => Marked.readModules c

theorem lift_total (t : Rows.Realization Atlas.projection (toEnvelope c) (toWitt c))
    (a : Atlas.underlying ⋙ Q₀ ≅ sourceTotal c) (b : targetTotal c ≅ Atlas.underlying ⋙ F₀)
    (e : Q₀ ≅ F₀) (he : Functor.whiskerLeft Atlas.underlying e.hom =
      a.hom ≫ strictComparison c ≫ b.hom) :
    ∃ (i : Arrow.mk (strictComparison c) ≅ Arrow.mk
        (Functor.whiskerLeft Atlas.projection (smoothComparison c t)))
      (s : ULiftHom.down ⋙ Q₀ ≅ OperatorSingleton.read t.descent.source ⋙ (readM))
      (u : OperatorSingleton.read t.descent.target ⋙ (readM) ≅ ULiftHom.down ⋙ F₀),
      s.hom ≫ smoothComparison c t ≫ u.hom = Functor.whiskerLeft ULiftHom.down e.hom ∧
      Functor.whiskerLeft Atlas.projection s.hom = a.hom ≫ i.hom.left ∧
      Functor.whiskerLeft Atlas.projection u.hom = i.inv.right ≫ b.hom := by
  obtain ⟨i⟩ := smooth_square c t
  exact ⟨i, Union.transfer Atlas.projection Atlas.reachable Atlas.addition
    (Functor.whiskerLeft ULiftHom.down e.hom) (smoothComparison c t) (strictComparison c)
    a b he.symm i⟩

theorem lift_over_covers (h : ∀ X, Marked.CoverCriterion c X)
    (a : Atlas.underlying ⋙ Q₀ ≅ sourceTotal c) (b : targetTotal c ≅ Atlas.underlying ⋙ F₀) :
    ∃ (t : Rows.Realization Atlas.projection (toEnvelope c) (toWitt c))
      (e : Q₀ ≅ F₀) (s : ULiftHom.down ⋙ Q₀ ≅ OperatorSingleton.read t.descent.source ⋙ (readM))
      (u : OperatorSingleton.read t.descent.target ⋙ (readM) ≅ ULiftHom.down ⋙ F₀),
      Functor.whiskerLeft Atlas.underlying e.hom = a.hom ≫ strictComparison c ≫ b.hom ∧
      s.hom ≫ smoothComparison c t ≫ u.hom = Functor.whiskerLeft ULiftHom.down e.hom ∧
      t.descent.arrow.IsEquivalence := by
  obtain ⟨t⟩ := period_realization c h
  obtain ⟨e,he⟩ := total_iso c h a b
  obtain ⟨i,s,u,hs,-⟩ := lift_total c t a b e he
  exact ⟨t,e,s,u,he,hs,t.descent.invertible⟩

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
