module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_RetractLimit
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PointModel
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Proper

/-!
# Primitive comparison on the specified point

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the identity scheme over the arithmetic base. The model used for
the Gaussian split point is a retract of its standard integral model,
with both maps over the valuation scheme.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper specZIsTerminal)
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

local notation "Cₚ" => Spec (CommRingCat.of 𝒪[ℂ_[p.val]])


/-- Paper: Complete I.3.5.3.2, pp. 103–104, BMS Theorem 5.7, p. 47. The
integral Witt comparison on the point, with any valuation-ring model
cover, follows from finite, Artin and coherent comparisons. -/
theorem wittAnnihilation_on_point
    (D : ModelCover (K := ℂ_[p.val]) (𝟙 (Spec (CommRingCat.of 𝒪[ℂ_[p.val]]))))
    (hcmp : ∀ k n : ℕ,
      IsIso (algToAnEtale (model d (𝟙 Base(N)) inferInstance).genericCover k n))
    (art : EtaleComparison.ArtinFiniteComparison p)
    (q : CoherentPrismaticAOmegaComparisonData (cyclo d)) :
    WittAnnihilation (cyclo d) D := by
  let g := 𝟙 Base(N)
  have s : Smooth g := by unfold g; infer_instance
  have h : IsProper g := by unfold g; infer_instance
  let r := structureMap d g
  let f := pullback.lift (base d) (𝟙 Cₚ)
    (show base d ≫ g = 𝟙 Cₚ ≫ base d by unfold g; rw [Category.id_comp, Category.comp_id])
  have hf : f ≫ r = 𝟙 _ := pullback.lift_snd _ _ _
  have hr : r ≫ 𝟙 _ = structureMap d g := Category.comp_id _
  have ip : IsProper (𝟙 Cₚ) := inferInstance
  have ip' : IsProper (structureMap d g) := modelProper d g
  exact wittAnnihilation_of_finite_primitive (cyclo d) D
    (@primitive_source_finite_of_section N p _ d _ _ _ _ D (model d g s) ip ip' f r hf hr hf
      (stage_finite_of_comparisons d g s h hcmp art)
      (primitive_source_finite d g s h hcmp art))
    (primitive_on_point_of_coherent d D q)

end Masullo.Complete.BettiLattices.ProperBetaBMS57
