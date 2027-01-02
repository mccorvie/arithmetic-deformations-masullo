module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Faces

/-!
# Transporting a refinement over the identity

Paper: Complete I.3.5.3.1, pp. 102–103. Agreement over the original ring determines the transition on a principal intersection.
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

theorem determine_square {D : Type*} [Category* D] {A B X Y M : D} (r : A ⟶ X)
    (t : A ⟶ Y) (f : A ⟶ B) (g : A ⟶ M) (u : B ⟶ M) (v : X ⟶ Y)
    (e : X ≅ B) (d : Y ≅ M) (hr : Epi r) (he : r ≫ e.hom = f)
    (hd : t ≫ d.hom = g) (hv : r ≫ v = t) (hu : f ≫ u = g) :
    u ≫ d.inv = e.inv ≫ v := by
  apply e.eq_inv_comp.mpr
  apply (cancel_epi r).mp
  rw [← Category.assoc, he, ← Category.assoc, hu, ← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id, hv]

theorem single_changes (f : n ⟶ m) (y : Label (X₀, m)) :
    ((CategoryTheory.Functor.curry.obj (qTerms c s)).obj i).map f ≫
      proj (labels s) (qPieces c s) (i, m) y =
    proj (labels s) (qPieces c s) (i, n) (y ∘ f.toOrderHom) ≫
      (K₀).map (ringFixed s i f y) :=
  along_proj (labels s) (qPieces c s) (i := (i, n)) (j := (i, m))
    (𝟙 i ×ₘ f) (y ∘ f.toOrderHom) y (labels_fixed s i f y)

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
