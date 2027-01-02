module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittRows_Labels

/-!
# The simultaneous marking by continuous cochains

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison on all tuples is inverted before using the cochain bound for the derived limit. Thus no lower bound is imposed on a realization bar.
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


/-- The divided Witt complexes of the integral roof are marked by the Kummer complexes.
All changes of principal cover are included. -/
@[expose] def markDivided :
    ((Cury).obj (dividedTerms c s) ⋙ ReadRows) ≅
      ((Cury).obj (products (labels s) (pairPieces c s)) ⋙ ReadRows) := by
  let P := labels s
  have hd := products_quasi P (dividedLeg c s) (fun x =>
    Marked.allToBar_quasi c ((OnLabels).obj x))
  have hp := products_quasi P (pairLeg c s) (fun x =>
    Marked.allPairs_quasi c ((OnLabels).obj x))
  exact stable (realizeDivided c s).iso.hom (fun _ => inferInstance) ≪≫
    stable (productMap P (dividedLeg c s)) hd ≪≫ (stable (productMap P (pairLeg c s)) hp).symm

/-- The product over tuples and the derived limit over ordinals applied to a diagram
on the category of labelled tuples. -/
@[expose] def readLabelled (V : (labels s).Elementsᵒᵖ ⥤ CochainComplex N ℤ) :
    S ⥤ DerivedCategory N :=
  (Cury).obj (products (labels s) V) ⋙ compute c

/-- Transport the target along a coherent comparison of diagrams of complexes. -/
@[expose] def targetOn {V : (labels s).Elementsᵒᵖ ⥤ CochainComplex N ℤ}
    (a : Q.obj (collectQ.obj (pairPieces c s ⋙ Shift)) ≅ Q.obj (collectQ.obj V)) :
    (s ⋙ targetTotal c) ≅ readLabelled c s V :=
  (Functor.isoWhiskerRight (selectRows s (dividedWitt c ⋙ (Ev))) (ReadRows)).symm ≪≫
    markDivided c s ≪≫
    markProducts (labels s) (T := pairPieces c s) (V := V) (labels_finite s)
      (fun x => Marked.allPairs_bound c ((OnLabels).obj x)) a

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
