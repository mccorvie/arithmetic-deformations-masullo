module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Source

/-!
# Changing one ordinal at a time

Paper: Complete I.3.5.3.1, pp. 102–103. For the fixed parameter, pullback along any simplicial operator acts by precomposition.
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

theorem labels_fixed (f : n ⟶ m) (y : Label (X₀, m)) :
    (labels s).map (𝟙 i ×ₘ f).op y = (y ∘ f.toOrderHom : Label (X₀, n)) := by
  change pull (D := (X₀, n)) (E := (X₀, m)) ((s.map (𝟙 i)) ×ₘ f) y = _
  rw [s.map_id]
  rfl

/-- Change of factor when the parameter is held fixed. -/
@[expose] def changeFixed (f : n ⟶ m) (y : Label (X₀, m)) :
    (⟨(X₀, n), y ∘ f.toOrderHom⟩ : Factor) ⟶ ⟨(X₀, m), y⟩ :=
  (incidence s).map (Labelled.edge (labels s) (i := (i, n)) (j := (i, m))
    (x := y ∘ f.toOrderHom) (y := y) (𝟙 i ×ₘ f) (labels_fixed s i f y))

/-- The ring map of this restriction, with explicit affine endpoints. -/
@[expose] def ringFixed (f : n ⟶ m) (y : Label (X₀, m)) :
    (openPiece (D := (X₀, n)) (y ∘ f.toOrderHom)).ring ⟶ (openPiece (D := (X₀, m)) y).ring :=
  let k := Factor.rings.map (changeFixed s i f y)
  k

theorem base_fixed (f : n ⟶ m) (y : Label (X₀, m)) :
    (openPiece (D := (X₀, n)) (y ∘ f.toOrderHom)).base ≫
      ringFixed s i f y = (openPiece (D := (X₀, m)) y).base := by
  have e := Factor.baseMap.naturality (changeFixed s i f y)
  have h : Factor.bases.map (changeFixed s i f y) = 𝟙 A₀ := by
    change Atlas.underlying.map (s.map (𝟙 i)) = _
    rw [s.map_id, Atlas.underlying.map_id]
    rfl
  erw [h, Category.id_comp] at e
  exact e.symm

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
