module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Comparison

/-!
# Change of degree range in the Witt comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Use the cochain isomorphism for extension by zero from nonnegative degrees to integer degrees. The component is the one that occurs in the geometric augmentation.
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

open BEDecalage

/-- The Witt complexes of all intersections in integer degrees. -/
@[expose] def edgeGeometricZ (h : ∀ X, CoverCriterion c X) :
    Marked c ⥤ CochainComplex L ℤ :=
  edgeGeometric c h ⋙ ComplexShape.embeddingUpNat.extendFunctor L

/-- First extend, then change coefficient universes. -/
@[expose] def enlargeEdge : (edgePlain c ⋙ enlarge W) ≅
    ((edgeCochains c ⋙ LR) ⋙ ComplexShape.embeddingUpNat.extendFunctor L) :=
  NatIso.ofComponents
    (fun X => (mapHomologicalComplexExtendIso (Lg) ((edgeCochains c).obj X) e).symm)
    (fun {X _} f => mapHomologicalComplexExtendIso_inv_naturality
      (Lg) ((edgeCochains c).obj X) ((edgeCochains c).map f) e)

/-- The full comparison on all marked charts, in the period coefficient category. -/
@[expose] def edgeEvaluationZ (h : ∀ X, CoverCriterion c X) :
    edgePlain c ⋙ enlarge W ≅ edgeGeometricZ c h :=
  enlargeEdge c ≪≫ Functor.isoWhiskerRight (edgeEvaluation c h)
    (ComplexShape.embeddingUpNat.extendFunctor L)

theorem edgeEvaluationZ_apply (h : ∀ X, CoverCriterion c X) (X : Marked c) :
    (edgeEvaluationZ c h).hom.app X =
      (mapHomologicalComplexExtendIso (Lg) ((edgeCochains c).obj X) e).inv ≫
        extendMap (wittEvaluationAt c X) e := rfl

/-- Extend the comparison over the empty chart without any additional Witt hypothesis. -/
@[expose] def allEvaluationZ (h : ∀ X, CoverCriterion c X) :
    padded (edgePlain c) ⋙ enlarge W ≅ padded (edgeGeometricZ c h) := by
  have hz := padded_zero (edgeGeometricZ c h)
  have hq : IsZero ((padded (edgePlain c) ⋙ enlarge W).obj .star) :=
    ((largeMod W).mapHomologicalComplex (ComplexShape.up ℤ)).map_isZero (padded_zero (edgePlain c))
  let a : incl ⋙ padded (edgePlain c) ⋙ enlarge W ≅ incl ⋙ padded (edgeGeometricZ c h) :=
    edgeEvaluationZ c h
  have hi := fill_isIso hz hq a.hom
  exact asIso (fill hz a.hom)

theorem allEvaluationZ_of (h : ∀ X, CoverCriterion c X) (X : Marked c) :
    (allEvaluationZ c h).hom.app (.of X) = (edgeEvaluationZ c h).hom.app X := rfl

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
