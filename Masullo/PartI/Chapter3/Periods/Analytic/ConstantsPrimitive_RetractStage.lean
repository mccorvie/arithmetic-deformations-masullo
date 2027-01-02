module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Models

/-!
# Finite analytic cohomology of a retract

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A section of a proper model gives a splitting on each term of the
analytic tower, in the actual chosen chart presentations.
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

variable {Y Z : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {b : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (D : ModelCover a) (E : ModelCover b)

local notation "S(" D ")" => ProEtale.analyticData (ModelCover.rigid D) (rigid_analytic D)
local notation "I(" D ")" => InjectiveResolution.of (constantTower S(D) p.val)
local notation "m" f:max hf:max => (D.map E Side.formal f hf : D.rigid ⟶ E.rigid)
local notation "u" f:max hf:max => baseChange (X := E.rigid) (Y := D.rigid) (m f hf)
  (rigid_analytic D)

/-- The pullback on the analytic tower is chart pullback on finite cohomology. -/
theorem rigidLevel_pullback [IsProper b] (f : Y ⟶ Z) (hf : f ≫ b = a) (k n : ℕ)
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

variable [IsProper a] [IsProper b] (f : Y ⟶ Z) (r : Z ⟶ Y)

/-- Under a retraction of proper models, pullback of the two finite-level
classes in succession is the identity. -/
theorem stagePull_section (hf : f ≫ b = a) (hr : r ≫ a = b) (hfr : f ≫ r = 𝟙 Y)
    (k n : ℕ) (x : stage d D n k) :
    stagePull d D E f hf n k (stagePull d E D r hr n k x) = x := by
  have he : (D.map E Side.formal f hf : D.rigid ⟶ E.rigid) ≫
      E.map D Side.formal r hr = 𝟙 D.rigid := by
    rw [ModelCover.map_comp]
    have hs : ∀ (w : Y ⟶ Y) (hw : w ≫ a = a), w = 𝟙 _ →
        D.map D Side.formal w hw = 𝟙 D.rigid := by
      rintro w hw rfl
      exact D.map_id Side.formal
    exact hs _ _ hfr
  apply (rigidLevel d D k n).injective
  rw [rigidLevel_pullback, rigidLevel_pullback]
  have eq :
      (rigidChart d D).pull (rigidChart d E) (E.map D Side.formal r hr) n ≫
      (rigidChart d E).pull (rigidChart d D) (D.map E Side.formal f hf) n = 𝟙 _ := by
    erw [Chart.comp, he, Chart.identity]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app eq (coefficients p k))
    (rigidLevel d D k n x)

/-- Finiteness of the actual analytic stages descends to retracts. -/
theorem stage_finite_of_section (hf : f ≫ b = a) (hr : r ≫ a = b) (hfr : f ≫ r = 𝟙 Y)
    (hst : ∀ k n : ℕ, Finite (stage d E n k)) (k n : ℕ) : Finite (stage d D n k) :=
  have := hst k n
  Finite.of_surjective (stagePull d D E f hf n k)
    fun x => ⟨_, stagePull_section d D E f r hf hr hfr k n x⟩

end Masullo.Complete.BettiLattices.ProperBetaBMS57
