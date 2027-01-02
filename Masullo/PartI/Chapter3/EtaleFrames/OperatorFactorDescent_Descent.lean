module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Augment

/-!
# Reduction to the single-cover augmentation

Paper: Complete I.3.5.3.1, pp. 102–103. If each of the two covers computes
the base by the stated augmentation, the transition over the identity is invertible.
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
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor W : M ⥤ N)
local notation "Z" => ComplexShape.up ℤ
local notation "RW" => CommRingCat.of W
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of W)
local notation "Src" => Factor.charts c ⋙ Marked.Boundary.source c

open OperatorDescent

/-- Principal descent tested on the two actual maps out of each base.
All small indexing families are allowed. -/
@[expose] def ComputesBase : Prop :=
  ∀ (i : S), IsIso ((compute c).map ((CategoryTheory.Functor.curry.map (augment c s)).app i))

theorem base_iso {i j : S} (f : i ⟶ j) (hf : OverId Atlas.projection (s.map f)) :
    IsIso ((CategoryTheory.Functor.curry.obj (baseTerms c s)).map f) := by
  obtain ⟨e, he⟩ := hf
  have h : IsIso (Atlas.projection.map (s.map f)) := he.symm ▸ inferInstanceAs (IsIso (eqToHom e))
  let W₀ := (ULiftHom.down : ULiftHom.{1} smoothZ.FullSubcategory ⥤ smoothZ.FullSubcategory)
  have : IsIso ((qLowerComplex Qb).map (Atlas.underlying.map (s.map f))) :=
    inferInstanceAs (IsIso ((W₀ ⋙ qLowerComplex Qb).map (Atlas.projection.map (s.map f))))
  have h' : ∀ n, IsIso (((CategoryTheory.Functor.curry.obj (baseTerms c s)).map f).app n) := by
    intro n
    change IsIso ((qLowerComplex Qb).map (Atlas.underlying.map (s.map f)))
    exact this
  exact NatIso.isIso_of_isIso_app _

theorem pass_of_descent (h : ComputesBase c s) {i j : S} (f : i ⟶ j)
    (hf : OverId Atlas.projection (s.map f)) : Pass (familyTerms c s) f := by
  apply (pass_site c s f).mpr
  have := base_iso c s f hf
  exact (Detection.move_test (compute c)
    ((CategoryTheory.Functor.curry.map (augment c s)).naturality f)
    (h i) (h j)).mp (inferInstanceAs
      (IsIso ((compute c).map ((CategoryTheory.Functor.curry.obj (baseTerms c s)).map f))))

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
