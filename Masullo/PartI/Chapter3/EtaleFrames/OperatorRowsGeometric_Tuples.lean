module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Degrees

/-!
# Geometric cochains on all labels

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the Čech evaluation before taking the derived category and use it to apply the formal comparison.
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


open PointwiseEta BEDecalage
local notation "μ" => BEPeriods.parameter c
local notation "ν" => largeUp W (BEPeriods.parameter c)
local notation "L" => (ModuleCat (LargeRing (Ainf c)) : Type 2)
local notation "Lower" => (ModuleCat.restrictScalars (largeUp W) : L ⥤ N)
local notation "D" F:max => CategoryTheory.Functor.mapDerivedCategory F
local notation "downRows" C:max => CategoryTheory.Functor.obj
  (CategoryTheory.Functor.whiskeringRight C L N) (Lower)
local notation "low" => CategoryTheory.Functor.mapHomologicalComplex (Lower) (ComplexShape.up ℤ)

/-- Geometric cochains of the enlarged Kummer nerves on the indicated intersections. -/
@[expose] def geometricPieces (h : ∀ X, Marked.CoverCriterion c X) :
    (labels s).Elementsᵒᵖ ⥤ CochainComplex L ℤ :=
  (OnLabels) ⋙ padded (Marked.edgeGeometricZ c h)

/-- The comparison using the prescribed Witt evaluation at every label. -/
@[expose] def largeToGeometric (h : ∀ X, Marked.CoverCriterion c X) :
    largePieces c s ≅ geometricPieces c s h :=
  Functor.isoWhiskerLeft (OnLabels) (Marked.allEvaluationZ c h)

/-- The diagram of Witt sections on the geometric nerves, before décalage. -/
@[expose] def geometricDiagram (h : ∀ X, Marked.CoverCriterion c X) :
    DerivedCategory ((labels s).Elementsᵒᵖ ⥤ L) :=
  Q.obj (collectQ.obj (geometricPieces c s h))

/-- Transfer the pair model to the actual geometric cochains in one derived diagram. -/
@[expose] def geometricPairs (h : ∀ X, Marked.CoverCriterion c X) :
    Q.obj (collectQ.obj (pairPieces c s ⋙ Shift)) ≅
      (D (downRows (labels s).Elementsᵒᵖ)).obj
        ((derived ν (labels s).Elementsᵒᵖ).obj (geometricDiagram c s h)) :=
  pairsLifted c s ≪≫ (D (downRows (labels s).Elementsᵒᵖ)).mapIso
    ((derived ν (labels s).Elementsᵒᵖ).mapIso
      (Q.mapIso (collectQ.mapIso (largeToGeometric c s h))))

/-- Use the geometric comparison to mark the target by a formal diagram. -/
@[expose] def targetFromGeometric (h : ∀ X, Marked.CoverCriterion c X)
    (V : (labels s).Elementsᵒᵖ ⥤ CochainComplex L ℤ)
    {P : DerivedCategory ((labels s).Elementsᵒᵖ ⥤ L)}
    (f : geometricDiagram c s h ⟶ P)
    (g : (derived ν (labels s).Elementsᵒᵖ).obj P ⟶ Q.obj (collectQ.obj V))
    (hi : ∀ i, IsIso (row ν f g i)) :
    (s ⋙ targetTotal c) ≅ readLabelled c s (V ⋙ low) :=
  targetOn c s (V := V ⋙ low) (geometricPairs c s h ≪≫
    (D (downRows (labels s).Elementsᵒᵖ)).mapIso (detected ν f g hi) ≪≫
    (downRows (labels s).Elementsᵒᵖ).mapDerivedCategoryFactors.app (collectQ.obj V))

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
