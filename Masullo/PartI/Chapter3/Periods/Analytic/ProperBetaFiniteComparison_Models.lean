module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Stage
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Geometry

/-!
# The finite comparison for the proper BMS leg

At each precision we read the cohomology of the derived evaluation by section
cocycles. We then transport it to the generic cover by the proper generic
fibre isomorphism. Both operations respect reduction and pullback.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage
open scoped NormedField Valued TensorProduct

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "Tₚ" => Localization.Away d.μ
local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Models
variable {Y Z : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {b : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (D : ModelCover a) (E : ModelCover b)

local notation "S(" D ")" => ProEtale.analyticData (ModelCover.rigid D) (rigid_analytic D)
local notation "I(" D ")" => InjectiveResolution.of (constantTower S(D) p.val)
local notation "group(" D "," k "," n ")" =>
  (Functor.obj (siteH (EtaleSite S(D)) n) (coefficients p k) : (AddCommGrpCat : Type 3))

/-- Presentation of the rigid site by the topology used for the tower. -/
@[expose] def rigidChart : Chart D.rigid :=
  letI := finiteLimits (rigid_analytic D)
  ⟨rigid_analytic D, EtaleSite S(D), chartTopology (rigid_analytic D), _, terminalIsTerminal⟩

/-- Presentation of the generic site by its base object. -/
@[expose] def genericChart : Chart D.genericCover.space :=
  ⟨locallyNoetherian D.genericCover, topology D.genericCover.space, rfl, _,
    baseIsTerminal (locallyNoetherian D.genericCover)⟩

/-- The comparison on the rigid site before transport to the generic cover. -/
@[expose] def rigidLevel (k n : ℕ) : stage d D n k ≃+ group(D,k,n) :=
  letI := finiteLimits (rigid_analytic D)
  towerEquiv S(D) p.val I(D) k n

private theorem rigidLevel_reduce (k n : ℕ) (x : stage d D n (k+1)) :
    (siteH (EtaleSite S(D)) n).map (IntegralEtale.reduce p k) (rigidLevel d D (k+1) n x) =
      rigidLevel d D k n (stageReduce d D n k x) := by
  let := finiteLimits (rigid_analytic D)
  exact towerEquiv_reduce S(D) p.val I(D) k n x

local notation "m" f:max hf:max => (D.map E Side.formal f hf : D.rigid ⟶ E.rigid)
local notation "u" f:max hf:max => baseChange (X := E.rigid) (Y := D.rigid) (m f hf)
  (rigid_analytic D)

private theorem rigidLevel_pull [IsProper b] (f : Y ⟶ Z) (hf : f ≫ b = a) (k n : ℕ)
    (x : stage d E n k) :
    rigidLevel d D k n (stagePull d D E f hf n k x) =
      ((rigidChart d E).pull (rigidChart d D) (m f hf) n).app (coefficients p k)
        (rigidLevel d E k n x) := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have := chartContinuous (X := E.rigid) (Y := D.rigid) (m f hf) (rigid_analytic E) (rigid_analytic D)
  have := baseChange_preservesFiniteLimits (X := E.rigid) (Y := D.rigid) (m f hf)
    (rigid_analytic E) (rigid_analytic D)
  have := flat_of_preservesFiniteLimits (u f hf)
  exact towerEquiv_pull S(E) S(D) p.val I(E) I(D) (u f hf) (terminalMap (cyclo d) D E f hf) k n x

variable [IsProper a]
local notation "G(" D "," n ")" =>
  siteH (topology (SchemeCover.space (ModelCover.genericCover D))) n
local notation "e(" D "," n ")" =>
  Chart.transport (rigidChart d D) (genericChart d D) (ModelCover.properGenericIso D) n

private def modelLevel (k n : ℕ) :
    stage d D n k ≃+ ((G(D,n)).obj (coefficients p k) : (AddCommGrpCat : Type 3)) :=
  (rigidLevel d D k n).trans ((e(D,n)).app (coefficients p k)).addCommGroupIsoToAddEquiv

private theorem modelLevel_reduce (k n : ℕ) (x : stage d D n (k+1)) :
    (G(D,n)).map (IntegralEtale.reduce p k) (modelLevel d D (k+1) n x) =
      modelLevel d D k n (stageReduce d D n k x) := by
  exact (ConcreteCategory.congr_hom ((e(D,n)).hom.naturality (IntegralEtale.reduce p k)).symm
    (rigidLevel d D (k+1) n x)).trans
    (congrArg ((e(D,n)).hom.app (coefficients p k)) (rigidLevel_reduce d D k n x))

variable [IsProper b] (f : Y ⟶ Z)
local notation "gen" hf:max => D.genericCover.map E.genericCover
  (ModelCover.fibreMap f hf) (ModelCover.fibreMap_snd f hf)

private theorem transport_square (hf : f ≫ b = a) (n : ℕ) :
    (rigidChart d E).pull (rigidChart d D) (m f hf) n ≫ (e(D,n)).hom =
      (e(E,n)).hom ≫ (genericChart d E).pull (genericChart d D) (gen hf) n := by
  have h : D.properGenericIso.inv ≫ (m f hf) = gen hf ≫ E.properGenericIso.inv := by
    erw [← cancel_mono E.properGenericIso.hom, Category.assoc, D.properGenericIso_natural E f hf,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold Chart.transport
  dsimp only
  erw [Chart.comp, Chart.comp, h]

private theorem modelLevel_pull (hf : f ≫ b = a) (k n : ℕ) (x : stage d E n k) :
    modelLevel d D k n (stagePull d D E f hf n k x) =
      (analyticPullback D.genericCover E.genericCover (ModelCover.fibreMap f hf)
        (ModelCover.fibreMap_snd f hf) n).app (coefficients p k) (modelLevel d E k n x) := by
  rw [analyticPullback_def]
  exact (congrArg ((e(D,n)).hom.app (coefficients p k)) (rigidLevel_pull d D E f hf k n x)).trans
    (ConcreteCategory.congr_hom (congr_app (transport_square d D E f hf n) (coefficients p k))
      (rigidLevel d E k n x))

end Models

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The finite comparison from derived
evaluation to abelian étale cohomology on the proper generic cover. -/
def finiteComparison : FiniteComparison d where
  atLevel g s h :=
    have := properStructure d g h
    modelLevel d (model d g s)
  reduction g s h :=
    have := properStructure d g h
    modelLevel_reduce d (model d g s)
  natural {X Y} u v hX hY f :=
    have := properStructure d X.hom hX
    have := properStructure d Y.hom hY
    modelLevel_pull d (model d X.hom u) (model d Y.hom v) (modelMap d f) (modelMap_over d f)

/-- The value at a finite level, with the transport on the generic fibre displayed. -/
theorem finiteComparison_apply {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (k n : ℕ) (x : stage d (model d g s) n k) :
    letI := properStructure d g h
    let D := model d g s
    (finiteComparison d).atLevel g s h k n x =
      ((rigidChart d D).pull (genericChart d D) D.properGenericIso.inv n).app
        (coefficients p k) (rigidLevel d D k n x) := by
  rfl

end Masullo.Complete.BettiLattices.ProperBetaBMS57
