module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Compare
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Lift
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmallCovers_Transport

/-!
# Changing the parameter before totalizing

Paper: Complete I.3.5.3.1, pp. 102–103. The restriction of the curried diagram and the curried restriction agree by the identity transformation on all the individual terms.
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

local notation "Cury" => CategoryTheory.Functor.curry
local notation "ReadRows" => Holim.totalFunctor W SimplexCategory ⋙
  Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U)

local notation "A" => Atlas.underlying ⋙ qLowerComplex Qb
local notation "Const" => (CategoryTheory.Functor.const Δ :
  CochainComplex N ℤ ⥤ Δ ⥤ CochainComplex N ℤ)

open scoped CategoryTheory.Prod

/-- Transport the strict rows along any functor of parameters. -/
@[expose] def selectRows {B : Type*} [Category* B] (X : Atlas × Δ ⥤ B) :
    (Cury).obj (indices s ⋙ X) ≅ s ⋙ (Cury).obj X :=
  NatIso.ofComponents (fun i => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n m f
    change X.map (s.map (𝟙 i) ×ₘ f) ≫ 𝟙 _ = 𝟙 _ ≫ X.map (𝟙 (s.obj i) ×ₘ f)
    rw [s.map_id, Category.comp_id, Category.id_comp])) (by
    intro i j f
    ext1 n
    change X.map (s.map f ×ₘ 𝟙 n) ≫ 𝟙 _ = 𝟙 _ ≫ X.map (s.map f ×ₘ 𝟙 n)
    rw [Category.comp_id, Category.id_comp])

/-- The marked source on any chosen family of atlases. -/
@[expose] def sourceOn (e : CoverTaylorQData c) :
    (s ⋙ Atlas.underlying ⋙ qSections Qb : S ⥤ DerivedCategory N) ≅ (s ⋙ sourceTotal c) :=
  markSource c s e ≪≫
    Functor.isoWhiskerRight (selectRows s (envelopes c ⋙ (Ev))) (ReadRows)

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
