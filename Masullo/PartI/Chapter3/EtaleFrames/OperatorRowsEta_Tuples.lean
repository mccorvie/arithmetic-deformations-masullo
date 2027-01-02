module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Lift
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Detection

/-!
# Before décalage on the Kummer tuples

Paper: Complete I.3.5.3.1, pp. 102–103. Use the raised continuous cochains before forming pairs, with the zero complex on an empty intersection. A single comparison of diagrams, invertible on each row after the two geometric operations, suffices to mark the target.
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

/-- Kummer cochains in integer degrees on all labels, including the empty charts. -/
@[expose] def plainPieces : (labels s).Elementsᵒᵖ ⥤ CochainComplex M ℤ :=
  (OnLabels) ⋙ padded (Marked.edgePlain c)

/-- Kummer cochains with coefficients in the same universe as the period sheaf. -/
@[expose] def largePieces : (labels s).Elementsᵒᵖ ⥤ CochainComplex L ℤ :=
  plainPieces c s ⋙ enlarge W

/-- The diagram before décalage. -/
@[expose] def largeDiagram : DerivedCategory ((labels s).Elementsᵒᵖ ⥤ L) :=
  Q.obj (collectQ.obj (largePieces c s))

/-- The shift to the universe of formal sections, retaining the pair model. -/
@[expose] def pairsLifted :
    Q.obj (collectQ.obj (pairPieces c s ⋙ Shift)) ≅
      (D (downRows (labels s).Elementsᵒᵖ)).obj
        ((derived ν (labels s).Elementsᵒᵖ).obj (largeDiagram c s)) :=
  Q.mapIso (collectQ.mapIso
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (OnLabels)
      (padPairs μ (Marked.edgePlain c))) (Shift))) ≪≫ lifted μ (plainPieces c s)

/-- Use a comparison over the raised period ring to mark the target by a formal diagram. -/
@[expose] def targetFromDiagram (V : (labels s).Elementsᵒᵖ ⥤ CochainComplex L ℤ)
    {P : DerivedCategory ((labels s).Elementsᵒᵖ ⥤ L)}
    (f : largeDiagram c s ⟶ P)
    (g : (derived ν (labels s).Elementsᵒᵖ).obj P ⟶ Q.obj (collectQ.obj V))
    (h : ∀ i, IsIso (row ν f g i)) :
    (s ⋙ targetTotal c) ≅ readLabelled c s (V ⋙ low) :=
  targetOn c s (V := V ⋙ low) (pairsLifted c s ≪≫
    (D (downRows (labels s).Elementsᵒᵖ)).mapIso (detected ν f g h) ≪≫
    (downRows (labels s).Elementsᵒᵖ).mapDerivedCategoryFactors.app (collectQ.obj V))

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
