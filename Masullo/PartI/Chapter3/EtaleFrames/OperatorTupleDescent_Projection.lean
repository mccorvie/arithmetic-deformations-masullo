module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Transitions

/-!
# Projections of the q-site product diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Transport the tuple projections to sections on the corresponding intersections.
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

/-- The chosen product projection with its target identified geometrically. -/
@[expose] def readProjection (n : Δ) (x : (P₀).obj (op n)) :
    (FibreD).obj n ⟶ (Y₀).obj (node P₀ n x) :=
  proj (labels s) (qPieces c s) (i, n) x ≫ (readSection c s i (n := n) x).hom

theorem readProjection_comm (f : n ⟶ m) (y : (P₀).obj (op m)) :
    (FibreD).map f ≫ readProjection c s i m y =
    readProjection c s i n ((P₀).map f.op y) ≫ (Y₀).map (Labelled.edge P₀ f rfl) := by
  unfold readProjection
  erw [← Category.assoc, single_changes c s i f y, Category.assoc,
    readSection_square c s i f y, ← Category.assoc]

/-- Presentation of the diagram at a fixed parameter by products of restrictions. -/
@[expose] def singlePresentation : Presentation P₀ Y₀ FibreD where
  π := readProjection c s i
  limit n := by
    let D := CochainComplex (ModuleCat.{1} (Ainf c)) ℤ
    let F : (P₀).obj (op n) → D := fun x => (qPieces c s).obj (node (labels s) (i, n) x)
    let G : (P₀).obj (op n) → D := fun x => (Y₀).obj (node P₀ n x)
    let e : ∀ x, F x ≅ G x := fun x => readSection c s i (n := n) x
    let l := replaceProjections (D := CochainComplex (ModuleCat.{1} (Ainf c)) ℤ) F G e
    exact l
  comm f y := readProjection_comm c s i f y

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
