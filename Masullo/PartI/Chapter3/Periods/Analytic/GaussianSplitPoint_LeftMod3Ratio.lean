module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Model
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftPointWitt
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Imports

/-!
# Gaussian c5: from split-point ratios to the descent obstruction

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BS Theorem 17.2; BMS Theorem 5.7.

For prismatic-AΩ comparison data `a` (BS Theorem 17.2), the affine degree-0 classes
`affineFormalClassOfData d a x` of `x = 1, z` on the Gaussian integral model are pulled back
along the two split points `±integralRoot e`. This file proves:

* `splitEvalMod3_ratio_of_splitPull_ratio`: a ratio `splitPull u = I • splitPull v` with
  `I² = -1` gives the mod-3 ratio of every split evaluation `splitEvalMod3`.
* `pointSplitEvalPlus_affine_ratio_of_data`, `pointSplitEvalMinus_affine_ratio_of_data`: the
  canonical mod-3 evaluations of the affine classes satisfy the ratio equations, given the
  split-pull ratios at `±integralRoot e`.
* `no_gaussian_descent_of_affine_comparison`: every `T₃`-linear equivalence
  `φ : T₃ ⊗ Q₀ ≃ formalH` that agrees with `affineFormalClassOfData d a` on `1` and `z` admits
  no Betti descent, given the two split-pull ratios.

The split-pull ratios themselves (`splitPull (z) = I • splitPull (1)` with `I² = -1`, from the
Čech-to-global Witt section `s_z` with `s_z² = -1`) are hypotheses here; they are not yet proved.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec IsProper)
open TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite Masullo.Foundations.ChartSite
open Masullo.ADI.Scholze
open ProEtale AnalyticSite Analytification AOmega AOmega.InvertMu AOmega.ConstantsArrow
open AOmega.ConstantsAssembly AOmega.GaussianSplit AOmega.IntegralQPeriod AOmega.PeriodCech
open AOmega.FixedCech AOmega.GlobalComparison
open EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued TensorProduct Simplicial ChangeOfRings
open ProperBeta IntegralEtale FiniteStage EtaleComparison

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "O₃" => 𝒪[ℂ_[3]]
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0

local instance leftMod3RatioMainPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

section LinearRatio

private theorem leftMod3_ratio_of_linear {T N : Type*} [CommRing T] [AddCommGroup N] [Module T N]
    (J : Ideal T) (F : N →ₗ[T] T ⧸ J) (x y : N) (I : T) (h : x = I • y) :
    F x = Ideal.Quotient.mk J I * F y := by
  rw [h, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

end LinearRatio

section SplitPullRatio

variable (d : PeriodData 2 three)

local instance leftMod3RatioMainW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "M₃" => T₃ ⧸ Ideal.span {(3 : T₃)}
local instance leftMod3RatioMainPeriod : Algebra L₂ T₃ := d.toTp.toAlgebra
local instance leftMod3RatioMainPadicT : Algebra ℤ_[3] T₃ := (ProperBeta.padicScalars d).toAlgebra
local notation "St₃" => stage d (pointModel (cyclo d)) 0 1

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BMS Theorem 5.7. A split-point ratio
`splitPull u = I • splitPull v` with `I² = -1` in `T₃` passes to every mod-3 split evaluation:
`splitEvalMod3 lam r hr u = Ī * splitEvalMod3 lam r hr v` with `Ī² = -1` in `T₃ ⧸ (3)`. -/
theorem splitEvalMod3_ratio_of_splitPull_ratio (lam : St₃ →ₗ[ℤ_[3]] M₃) (r : O₃)
    (hr : r ^ 2 + 1 = 0) (u v : formalH d gaussian.hom gs gp 0)
    (h : ∃ I : T₃, I * I = -1 ∧ splitPull d r hr u = I • splitPull d r hr v) :
    ∃ I' : M₃, I' * I' = -1 ∧
      splitEvalMod3 d lam r hr u = I' * splitEvalMod3 d lam r hr v := by
  obtain ⟨I, hI, hratio⟩ := h
  refine ⟨Ideal.Quotient.mk (Ideal.span {(3 : T₃)}) I, ?_, ?_⟩
  · rw [← map_mul, hI, map_neg, map_one]
  · rw [splitEvalMod3_apply_of, splitEvalMod3_apply_of]
    exact leftMod3_ratio_of_linear _
      ((lam ∘ₗ (projection d (pointModel (cyclo d)) 0 1).hom).liftBaseChange T₃ ∘ₗ
        (analyticToFormalOf d (pointModel (cyclo d)) (valuationPointWitt d (pointModel (cyclo d))) 0).inv.hom) _ _ I hratio

variable (e : Embeddings three)

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BMS Theorem 5.7. The canonical mod-3 evaluation at the
first split point inherits a split-pull ratio at `integralRoot e`. -/
theorem pointSplitEvalPlus_ratio_of_splitPull_ratio (u v : formalH d gaussian.hom gs gp 0)
    (h : ∃ I : T₃, I * I = -1 ∧
      splitPull d (integralRoot e) (integralRoot_sq e) u =
        I • splitPull d (integralRoot e) (integralRoot_sq e) v) :
    ∃ I₁ : M₃, I₁ * I₁ = -1 ∧ pointSplitEvalPlus d e u = I₁ * pointSplitEvalPlus d e v := by
  rw [pointSplitEvalPlus_def]
  exact splitEvalMod3_ratio_of_splitPull_ratio d _ _ _ u v h

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BMS Theorem 5.7. The canonical mod-3 evaluation at the
second split point inherits a split-pull ratio at `-integralRoot e`. -/
theorem pointSplitEvalMinus_ratio_of_splitPull_ratio (u v : formalH d gaussian.hom gs gp 0)
    (h : ∃ I : T₃, I * I = -1 ∧
      splitPull d (-integralRoot e) (neg_integralRoot_sq e) u =
        I • splitPull d (-integralRoot e) (neg_integralRoot_sq e) v) :
    ∃ I₂ : M₃, I₂ * I₂ = -1 ∧ pointSplitEvalMinus d e u = I₂ * pointSplitEvalMinus d e v := by
  rw [pointSplitEvalMinus_def]
  exact splitEvalMod3_ratio_of_splitPull_ratio d _ _ _ u v h

variable [PeriodPair (cyclo d)]
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2; BMS Theorem 5.7. Mod-3 ratio of the
first canonical split evaluation on the affine classes `affineFormalClassOfData d a x` of
`x = z, 1`, given the split-pull ratio at `integralRoot e`. -/
theorem pointSplitEvalPlus_affine_ratio_of_splitPull
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : PrismaticAOmegaComparisonData (cyclo d))
    (h : ∃ I : T₃, I * I = -1 ∧
      splitPull d (integralRoot e) (integralRoot_sq e) (affineFormalClassOfData d a gaussZ) =
        I • splitPull d (integralRoot e) (integralRoot_sq e) (affineFormalClassOfData d a 1)) :
    ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      pointSplitEvalPlus d e (affineFormalClassOfData d a gaussZ) =
        I₁ * pointSplitEvalPlus d e (affineFormalClassOfData d a 1) :=
  pointSplitEvalPlus_ratio_of_splitPull_ratio d e _ _ h

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2; BMS Theorem 5.7. Mod-3 ratio of the
second canonical split evaluation on the affine classes, given the split-pull ratio at
`-integralRoot e`. -/
theorem pointSplitEvalMinus_affine_ratio_of_splitPull
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : PrismaticAOmegaComparisonData (cyclo d))
    (h : ∃ I : T₃, I * I = -1 ∧
      splitPull d (-integralRoot e) (neg_integralRoot_sq e) (affineFormalClassOfData d a gaussZ) =
        I • splitPull d (-integralRoot e) (neg_integralRoot_sq e)
          (affineFormalClassOfData d a 1)) :
    ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      pointSplitEvalMinus d e (affineFormalClassOfData d a gaussZ) =
        I₂ * pointSplitEvalMinus d e (affineFormalClassOfData d a 1) :=
  pointSplitEvalMinus_ratio_of_splitPull_ratio d e _ _ h

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2; SGA 4 XVI Thm. 4.1; BMS Theorem 5.7.
Let `a` be prismatic-AΩ comparison data and `φ : T₃ ⊗ Q₀ ≃ formalH` a `T₃`-linear equivalence
agreeing with `affineFormalClassOfData d a` on `1` and `z`. If the affine classes satisfy the
split-pull ratios at both split points `±integralRoot e`, then `φ` admits no `L₂`-linear
Betti descent. -/
theorem no_gaussian_descent_of_affine_comparison
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : PrismaticAOmegaComparisonData (cyclo d))
    (φ : (T₃ ⊗[L₂] Q₀) ≃ₗ[T₃] formalH d gaussian.hom gs gp 0)
    (h1 : φ (1 ⊗ₜ gaussianQOne) = affineFormalClassOfData d a 1)
    (hz : φ (1 ⊗ₜ gaussianZ) = affineFormalClassOfData d a gaussZ)
    (hplus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (integralRoot e) (integralRoot_sq e) (affineFormalClassOfData d a gaussZ) =
        I • splitPull d (integralRoot e) (integralRoot_sq e) (affineFormalClassOfData d a 1))
    (hminus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (-integralRoot e) (neg_integralRoot_sq e) (affineFormalClassOfData d a gaussZ) =
        I • splitPull d (-integralRoot e) (neg_integralRoot_sq e)
          (affineFormalClassOfData d a 1)) :
    ¬ ∃ b : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (b x) = φ (1 ⊗ₜ x) := by
  refine no_gaussian_descent_of_left_mod3_ratios_of_equiv d e φ ?_ ?_
  · rw [h1, hz]
    exact pointSplitEvalPlus_affine_ratio_of_splitPull d e a hplus
  · rw [h1, hz]
    exact pointSplitEvalMinus_affine_ratio_of_splitPull d e a hminus

end SplitPullRatio

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
