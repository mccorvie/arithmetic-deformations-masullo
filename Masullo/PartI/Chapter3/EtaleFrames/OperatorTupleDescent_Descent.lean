module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Augmentation

/-!
# Augmented descent on every framed principal cover

Paper: Complete I.3.5.3.1, pp. 102–103. All cover changes over the identity preserve the unbounded q-site totalization.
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


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal


namespace Tuple

open CechLimit CechLimit.Labelled DerivedCategory Holim

variable {S : Type} [SmallCategory S] (s : S ⥤ Atlas)

local notation "Δ" => SimplexCategory
local notation "W" => Ainf c
local notation "N" => (ModuleCat (Ainf c) : Type 2)
variable (i : S)
open Masullo.ADII.Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
local notation "A₀" => Atlas.base (Functor.obj s i)
local notation "K₀" => qLowerComplex (QBase.period c)

local notation "X₀" => Functor.obj s i
local notation "ι₀" => Cover.ι (Atlas.cover (Functor.obj s i))
variable {n m : SimplexCategory}

open scoped CategoryTheory.Prod

local notation "P₀" => TupleSupport.labels ι₀
local notation "V₀" => Atlas.affineCover X₀
local notation "Sp₀" => Functor.obj smoothSpec (op A₀)
local notation "T₀" => TupleSupport.support ι₀
local notation "D₁" => rings Sp₀ V₀

local notation "FibreD" => Functor.obj (Functor.obj CategoryTheory.Functor.curry (qTerms c s)) i
local notation "Y₀" => supports s i ⋙ D₁ ⋙ K₀

theorem single_inv (e : CoverTaylorQData c) :
    IsIso ((compute c).map (single c s i)) := by
  obtain ⟨d⟩ := contraction s i
  exact Restriction.test_family c A₀ Δ V₀ P₀ (supports s i) e
    SimplexCategory.isTerminalZero (fun n => labels_finite s (i, n)) d
    (singlePresentation c s i) (single c s i) (single_projection c s i)

theorem computes (e : CoverTaylorQData c) : ComputesBase c s :=
  fun j => computes_of_single c s j (single_inv c s j e)

theorem descent (e : CoverTaylorQData c) : PrincipalDescent c :=
  fun _ _ f _ => computes c (ComposableArrows.mk₁ f) e

theorem independent (e : CoverTaylorQData c) : RefinementTest c :=
  refinement_of_descent c (descent c e)

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
