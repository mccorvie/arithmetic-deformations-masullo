module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Factors

/-!
# Constant source in one simplicial direction

Paper: Complete I.3.5.3.1, pp. 102–103. At a chosen member of the parameter family the curried augmented diagram starts at the original ring.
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

/-- The complex of the base algebra repeated at every ordinal. -/
@[expose] def sourceDiagram : Δ ⥤ CochainComplex N ℤ :=
  (Functor.const Δ).obj ((K₀).obj A₀)

/-- Evaluation of the constant base in the chosen parameter. -/
@[expose] def sourceIso :
    sourceDiagram c s i ≅ (CategoryTheory.Functor.curry.obj (baseTerms c s)).obj i :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n m f
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (K₀).map (Atlas.underlying.map (s.map (𝟙 i)))
    rw [s.map_id, Atlas.underlying.map_id, (K₀).map_id])

/-- The actual map out of the base diagram at one parameter. -/
@[expose] def single :
    sourceDiagram c s i ⟶ (CategoryTheory.Functor.curry.obj (qTerms c s)).obj i :=
  (sourceIso c s i).hom ≫ (CategoryTheory.Functor.curry.map (augment c s)).app i

theorem single_app (n : Δ) :
    (single c s i).app n = start c s (i, n) := Category.id_comp _

theorem computes_of_single (h : IsIso ((compute c).map (single c s i))) :
    IsIso ((compute c).map ((CategoryTheory.Functor.curry.map (augment c s)).app i)) := by
  rw [single, (compute c).map_comp, isIso_comp_left_iff] at h
  exact h

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
