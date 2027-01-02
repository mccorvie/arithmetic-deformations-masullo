module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Projection

/-!
# The augmentation is the restriction to the actual intersection

Paper: Complete I.3.5.3.1, pp. 102–103. Read the projected Čech map on the base complex. Both arrows come from restriction of smooth rings.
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

theorem piece_base (x : Label (X₀, n)) :
    (openPiece (D := (X₀, n)) x).base ≫ (sectionIso s i x).inv =
    periodRestriction A₀ V₀ ((supports s i).obj (node P₀ n x)) :=
  (sectionIso s i x).comp_inv_eq.mpr (sectionIso_base s i x).symm

theorem projected_entry (x : Label (X₀, n)) :
    entry c s (i, n) x ≫ (readSection c s i x).hom =
    (K₀).map (periodRestriction A₀ V₀ ((supports s i).obj (node P₀ n x))) := by
  let f := (openPiece (D := (X₀, n)) x).base
  let g := (sectionIso s i x).inv
  exact ((K₀).map_comp f g).symm.trans (congrArg (K₀).map (piece_base s i x))

theorem single_projection (n : Δ) (x : (P₀).obj (op n)) :
    (single c s i).app n ≫ (singlePresentation c s i).π n x =
    (K₀).map (periodRestriction A₀ V₀ ((supports s i).obj (node P₀ n x))) := by
  change (single c s i).app n ≫ readProjection c s i n x = _
  erw [single_app, readProjection, ← Category.assoc, start_proj c s (i, n) x]
  exact projected_entry c s i (n := n) x

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
