module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Tuples
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittCech

/-!
# The geometric Witt complexes on marked intersections

Paper: Complete I.3.5.3.1, pp. 102–103. Use the actual morphisms of analytic nerves, including a change of frame and a change of the measuring units. Their action on evaluation from the continuous complex is unconditional.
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

namespace Marked

attribute [local instance] good modelNonunit

open BEDecalage.Residue HomologicalComplex Masullo.ADI.Scholze BEPeriods
open DirectComparison DirectComparison.Refinement OperatorEmpty.Boundary
open Limits WithTerminal

local notation "W" => Ainf c
local notation "RW" => CommRingCat.of W
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "μ" => BEPeriods.parameter c
local notation "e" => ComplexShape.embeddingUpNat
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of W)
local notation "η₀" => etaComplex («R» := Ainf c) (BEPeriods.parameter c)
local notation "CC" X:max => continuousCochains c (EnlargedKummer.coeff c (Marked.frame X))
  (periodUnits c (Marked.frame X) (Marked.units X))

open GlobalComparison DerivedCategory
local notation "L" => (ModuleCat (LargeRing (Ainf c)) : Type 2)
local notation "Lg" => largeMod (Ainf c)
local notation "LR" => Functor.mapHomologicalComplex (Lg) (ComplexShape.up ℕ)
local notation "CW" X:max => PeriodCech.wittCech c (Marked.frame X) (Marked.units X)

/-- The constants of the comparison are the ones fixed by the integral evaluation. -/
theorem wittConstants (X : Marked c) :
    PeriodCech.PreservesConstants c X.frame X.units :=
  PeriodCech.preservesConstants_of_integral c X.frame X.units (periodNormalization c X.frame X.units)

/-- The comparison before extension to integer degrees. -/
@[expose] def wittEvaluationAt (X : Marked c) :
    (LR).obj ((edgeCochains c).obj X) ⟶ CW X :=
  PeriodCech.toWittCech c X.frame X.units (wittConstants c X)

theorem wittEvaluationAt_isIso (X : Marked c) (h : CoverCriterion c X) :
    IsIso (wittEvaluationAt c X) :=
  PeriodCech.enlarged_iso c X.frame X.units (DirectComparison.FrameMap.tilted c h)
    (wittConstants c X)

/-- Geometric change on every power of the enlarged Kummer cover. -/
@[expose] def wittChangeAt {X Y : Marked c} (f : X ⟶ Y) :
    CW X ⟶ CW Y :=
  wittCechChange c f.ring X.frame Y.frame X.units Y.units f.completed

theorem wittEvaluationAt_change {X Y : Marked c} (f : X ⟶ Y) :
    (LR).map ((edgeCochains c).map f) ≫ wittEvaluationAt c Y =
      wittEvaluationAt c X ≫ wittChangeAt c f :=
  toWittCech_change c f.ring X.frame Y.frame X.units Y.units f.completed
    (wittConstants c X) (wittConstants c Y)

private theorem id_of_square {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (X : C) {U : D} (a : F.obj X ⟶ U) (b : U ⟶ U)
    (ha : IsIso a) (h : F.map (𝟙 X) ≫ a = a ≫ b) : b = 𝟙 U := by
  rw [← cancel_epi a, ← h, F.map_id, Category.id_comp, Category.comp_id]

private theorem comp_of_square {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U V W' : D} (a : F.obj X ⟶ U) (b : F.obj Y ⟶ V) (d : F.obj Z ⟶ W')
    (i : U ⟶ V) (j : V ⟶ W') (k : U ⟶ W') (ha : IsIso a)
    (hi : F.map f ≫ b = a ≫ i) (hj : F.map g ≫ d = b ≫ j)
    (hk : F.map (f ≫ g) ≫ d = a ≫ k) : k = i ≫ j := by
  rw [← cancel_epi a, ← hk, ← Category.assoc, ← hi, Category.assoc, ← hj,
    F.map_comp, Category.assoc]

theorem wittChangeAt_id (X : Marked c) (h : CoverCriterion c X) :
    wittChangeAt c (𝟙 X) = 𝟙 _ :=
  id_of_square (edgeCochains c ⋙ LR) X (wittEvaluationAt c X) (wittChangeAt c (𝟙 X))
    (wittEvaluationAt_isIso c X h) (wittEvaluationAt_change c (𝟙 X))

theorem wittChangeAt_comp {X Y Z : Marked c} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : CoverCriterion c X) :
    wittChangeAt c (f ≫ g) = wittChangeAt c f ≫ wittChangeAt c g :=
  comp_of_square (edgeCochains c ⋙ LR) f g (wittEvaluationAt c X) (wittEvaluationAt c Y)
    (wittEvaluationAt c Z) (wittChangeAt c f) (wittChangeAt c g) (wittChangeAt c (f ≫ g))
    (wittEvaluationAt_isIso c X h) (wittEvaluationAt_change c f) (wittEvaluationAt_change c g)
    (wittEvaluationAt_change c (f ≫ g))

/-- Witt cochains of the pro-étale covers with their geometric transition maps. -/
@[expose] def edgeGeometric (h : ∀ X, CoverCriterion c X) :
    Marked c ⥤ CochainComplex L ℕ where
  obj X := CW X
  map f := wittChangeAt c f
  map_id X := wittChangeAt_id c X (h X)
  map_comp {X _ _} f g := wittChangeAt_comp c f g (h X)

/-- Evaluation is a strict isomorphism of the entire diagrams of cochains. -/
@[expose] def edgeEvaluation (h : ∀ X, CoverCriterion c X) :
    edgeCochains c ⋙ LR ≅ edgeGeometric c h :=
  NatIso.ofComponents (fun X =>
    have he : IsIso (wittEvaluationAt c X) := wittEvaluationAt_isIso c X (h X)
    @asIso _ _ _ _ (wittEvaluationAt c X) he) (fun f => wittEvaluationAt_change c f)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
