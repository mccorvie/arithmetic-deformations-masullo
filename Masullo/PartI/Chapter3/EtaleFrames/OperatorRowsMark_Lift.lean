module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Atlas

/-!
# Lifting the comparison with the q-site marking fixed

Paper: Complete I.3.5.3.1, pp. 102–103. The source marking is obtained solely from the q-site, the framed envelopes and principal descent. The statement still takes a target marking and the perfectoid Čech hypothesis.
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


/-- Mark the source without a Čech comparison hypothesis on the analytic side. -/
@[expose] def qMarking : Atlas.underlying ⋙ Q₀ ≅ sourceTotal c :=
  sourceMarking c (coverTaylorQData c)

theorem lift_from_source (h : ∀ X, Marked.CoverCriterion c X)
    (b : targetTotal c ≅ Atlas.underlying ⋙ F₀) :
    ∃ (t : Rows.Realization Atlas.projection (toEnvelope c) (toWitt c))
      (e : Q₀ ≅ F₀) (s : ULiftHom.down ⋙ Q₀ ≅ OperatorSingleton.read t.descent.source ⋙ (readM))
      (u : OperatorSingleton.read t.descent.target ⋙ (readM) ≅ ULiftHom.down ⋙ F₀),
      Functor.whiskerLeft Atlas.underlying e.hom = (qMarking c).hom ≫ strictComparison c ≫ b.hom ∧
      s.hom ≫ smoothComparison c t ≫ u.hom = Functor.whiskerLeft ULiftHom.down e.hom ∧
      t.descent.arrow.IsEquivalence :=
  lift_over_covers c h (qMarking c) b

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
