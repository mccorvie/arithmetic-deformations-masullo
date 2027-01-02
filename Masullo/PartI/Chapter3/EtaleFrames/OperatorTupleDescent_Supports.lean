module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Source
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleSupport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipalSpectrum

/-!
# The spectrum and the support of a tuple

Paper: Complete I.3.5.3.1, pp. 102–103. Sections on the support identify with the framed principal localization over the base.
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

/-- Support recorded in the intersection poset of the actual affine cover. -/
@[expose] def supports : (P₀).Elementsᵒᵖ ⥤ (V₀).intersections := T₀

theorem contraction : Nonempty (Restriction.Retraction (supports s i)) := by
  obtain ⟨σ, e, M, a, b, ha, hb⟩ := TupleSupport.retraction ι₀
  exact ⟨σ, e, M, a, b, ha, hb⟩

/-- Isomorphism of smooth algebras at a tuple. -/
@[expose] def sectionIso (x : Label (X₀, n)) :
    (D₁).obj ((supports s i).obj (node P₀ n x)) ≅ (openPiece (D := (X₀, n)) x).ring :=
  ((X₀).piece_exists ((supports s i).obj (node P₀ n x)) (n := n) x rfl).choose

theorem sectionIso_base (x : Label (X₀, n)) :
    periodRestriction A₀ V₀ ((supports s i).obj (node P₀ n x)) ≫
      (sectionIso s i x).hom = (openPiece (D := (X₀, n)) x).base :=
  ((X₀).piece_exists ((supports s i).obj (node P₀ n x)) (n := n) x rfl).choose_spec

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
