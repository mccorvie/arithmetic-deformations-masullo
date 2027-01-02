module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittRows_Rows

/-!
# Reading the target on the full category of covers

Paper: Complete I.3.5.3.1, pp. 102–103. Compute first on the small category of models. The resulting natural isomorphism extends uniquely to all covers.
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
local notation "Tgt" => Factor.charts c ⋙ Marked.Boundary.target c
open OperatorEmpty.Boundary
local notation "OnLabels" => incidence s ⋙ Factor.charts c
local notation "Shift" => CategoryTheory.Functor.mapHomologicalComplex (U) (ComplexShape.up ℤ)

local notation "Cury" => CategoryTheory.Functor.curry
local notation "ReadRows" => Holim.totalFunctor W SimplexCategory ⋙
  Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U)


/-- Derived limit of the product rows with the continuous Kummer coefficients. -/
@[expose] def pairedLimit : S ⥤ DerivedCategory N :=
  readLabelled c s (pairPieces c s ⋙ Shift)

/-- The divided Witt target identified solely from the Kummer data. -/
@[expose] def markKummer : (s ⋙ targetTotal c) ≅ pairedLimit c s :=
  targetOn c s (V := pairPieces c s ⋙ Shift) (Iso.refl _)

attribute [local instance] Atlas.essentiallySmall
local notation "global" => Atlas.underlying ⋙ IntegralLift.formalFunctor c

/-- It suffices to compare the specified derived Kummer rows on the small model
to the formal sections of the underlying affine. -/
@[expose] def markByKummer
    (e : pairedLimit c Atlas.models ≅ Atlas.models ⋙ (global)) :
    targetTotal c ≅ (global) :=
  Atlas.extendIso (markKummer c Atlas.models ≪≫ e)

theorem markByKummer_restrict
    (e : pairedLimit c Atlas.models ≅ Atlas.models ⋙ (global)) :
    Functor.whiskerLeft Atlas.models (markByKummer c e).hom =
      (markKummer c Atlas.models).hom ≫ e.hom :=
  Atlas.restrict_extendIso _

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
