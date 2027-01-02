module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Squares
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Supports

/-!
# The transition on the sections of each tuple

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison squares for all faces and degeneracies commute by restriction from the base ring.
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

/-- The inclusion of the tuple supports. -/
@[expose] def supportEdge (f : n ⟶ m) (y : Label (X₀, m)) :
    (supports s i).obj (node P₀ n (y ∘ f.toOrderHom)) ⟶ (supports s i).obj (node P₀ m y) :=
  (supports s i).map (Labelled.edge P₀ f (y := y) rfl)

theorem sectionIso_square (f : n ⟶ m) (y : Label (X₀, m)) :
    ringFixed s i f y ≫ (sectionIso s i y).inv =
    (sectionIso s i (n := n) (y ∘ f.toOrderHom)).inv ≫
      (D₁).map (supportEdge s i f y) :=
  determine_square _ _ _ _ (ringFixed s i f y) ((D₁).map (supportEdge s i f y))
    (sectionIso s i (n := n) (y ∘ f.toOrderHom)) (sectionIso s i y)
    ((X₀).restriction_epi _) (sectionIso_base s i (n := n) (y ∘ f.toOrderHom))
    (sectionIso_base s i y) (Restriction.underMap A₀ V₀ (supportEdge s i f y))
    (base_fixed s i f y)

/-- The map used to read the product of q-site complexes on the support. -/
@[expose] def readSection (x : Label (X₀, n)) :=
  (K₀).mapIso (sectionIso s i x).symm

theorem readSection_square (f : n ⟶ m) (y : Label (X₀, m)) :
    (K₀).map (ringFixed s i f y) ≫ (readSection c s i y).hom =
    (readSection c s i (n := n) (y ∘ f.toOrderHom)).hom ≫
      (K₀).map ((D₁).map (supportEdge s i f y)) :=
  ((K₀).map_comp _ _).symm.trans ((congrArg (K₀).map (sectionIso_square s i f y)).trans
    ((K₀).map_comp _ _))

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
