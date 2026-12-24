module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Stage2
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightEval_Legs
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine

/-!
# Final assembly of Theorem I.3.5.3.2 (c5): non-descent of the specified period comparisons

Paper: Complete (edition 2026-12-13), Theorem I.3.5.3.2 (c5), pp. 103–104;
BS Remark 16.16 and Theorem 17.2; BMS Theorem 5.7; Scholze 1 Theorem 9.3; SGA 4 XVI Theorem 4.1.

Combines the unconditional left singleton-cover class evaluation
(`gaussian_left_eval_singletonChain`), the unconditional right `taylorQ` evaluation
(`gaussian_right_eval_taylorQ`), and the Stage 2 split-point obstruction
(`no_gaussian_descent_properBetaObjectwise_of_forward_calibrations`) to prove that in general no
system of `L`-linear comparisons induces the specified period comparisons `β_{Y,p}`
(`properBetaObjectwise`).
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory AlgebraicGeometry
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open Masullo.Complete.BettiLattices.EtaleComparison
open scoped TensorProduct

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "B(" N ")" => Localization.Away (((N : ℕ+) : ℕ) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "B₂" => B(2)
local notation "L₂" => L(2)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0

private theorem combine_forward_step {W T : Type*} [CommRing W] [CommRing T] [Algebra W T]
    {A B C : Type*} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
    [AddCommGroup C] [Module T C]
    (f : A →ₗ[T] B) (g : B →ₗ[T] C) (fg : A →ₗ[T] C) (hcomp : ∀ v, fg v = g (f v))
    (w₁ w₂ : W) (a : A) (b : B) (c : C)
    (h₁ : f a = algebraMap W T w₁ • b)
    (h₂ : g b = algebraMap W T w₂ • c) :
    algebraMap W T (w₁ * w₂) • c = fg a := by
  refine ((map_mul (algebraMap W T) w₁ w₂ ▸ mul_smul (algebraMap W T w₁) (algebraMap W T w₂) c)).trans ?_
  refine (congrArg (algebraMap W T w₁ • ·) h₂.symm).trans ?_
  exact (map_smul g (algebraMap W T w₁) b).symm.trans
    ((congrArg g h₁.symm).trans (hcomp a).symm)

section FinalAssembly

local instance gaussianFinalPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three)

local instance gaussianFinalW : CommRing d.W := PeriodData.instCommRingW d
local instance gaussianFinalPeriodPair : PeriodPair (cyclo d) := instPeriodPairCyclo (cyclo d)
local instance gaussianFinalPeriodAlg : Algebra L₂ (Localization.Away d.μ) := d.toTp.toAlgebra

local notation "T₃" => Localization.Away d.μ
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame
local notation "Kg" => completedDW d (siteD gaussian.hom gs)

/-- Paper: Complete Theorem I.3.5.3.2 c5, p. 104; BS Remark 16.16. Unconditional forward degree-0
calibration class equations for `gaussianQOne ↦ 1` and `gaussianZ ↦ z` with one common integral
scalar `w = w₁ * w₂ : d.W`, assembling `gaussian_left_eval_singletonChain` and
`gaussian_right_eval_taylorQ`. -/
theorem gaussian_forward_calibrations
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] :
    ∃ w : d.W,
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
            (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) =
          ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
            (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
            (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
              (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne)))) ∧
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
            (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) =
          ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
            (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
            (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
              (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ)))) := by
  obtain ⟨w₁, h₁, hz⟩ := gaussian_left_eval_singletonChain d
  obtain ⟨w₂, k₁, kz⟩ := gaussian_right_eval_taylorQ d
  let f := ((ProperBetaMaster.localized d 0).map (gaussianSingletonChain d).hom).hom
  let g := ((ProperBetaMaster.localized d 0).map ((taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
  let fg := ((ProperBetaMaster.localized d 0).map
    ((gaussianSingletonChain d).hom ≫ (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
  have hcomp : ∀ v, fg v = g (f v) := fun v =>
    ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp
      (gaussianSingletonChain d).hom ((taylorQ (cyclo d)).hom.app Gaussian.algebra)) v
  refine ⟨w₁ * w₂, ?_, ?_⟩
  · exact combine_forward_step f g fg hcomp w₁ w₂ _ _ _ h₁ k₁
  · exact combine_forward_step f g fg hcomp w₁ w₂ _ _ _ hz kz

/-- Paper: Complete Theorem I.3.5.3.2 c5, pp. 103–104; BS Remark 16.16 and Theorem 17.2;
SGA 4 XVI Theorem 4.1; BMS Theorem 5.7; Scholze 1 Theorem 9.3. For every period datum `d` and
embedding datum `e` at `N = 2`, `p = 3`, there is no `L(2)`-linear isomorphism `a : Q₀ ≃ₗ[L₂] V₀`
inducing the specified period comparison `properBetaObjectwise d e gaussian.hom gs gp 0` on the
Gaussian scheme `Y = Spec(ℤ[1/2][z]/(z² + 1))`. -/
theorem no_gaussian_descent_properBetaObjectwise (e : Embeddings three) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      properBetaObjectwise d e gaussian.hom gs gp 0 (1 ⊗ₜ x) = 1 ⊗ₜ a x := by
  let _ := chosenSmallEnvelopes (cyclo d) P₀
  have _ := bs_16_16 (.period (cyclo d)) (period_V_regular_and_complete (cyclo d)).1
    (period_V_regular_and_complete (cyclo d)).2 Gaussian.algebra P₀
  obtain ⟨w, c₁, cz⟩ := gaussian_forward_calibrations d
  exact no_gaussian_descent_properBetaObjectwise_of_forward_calibrations d e w c₁ cz

end FinalAssembly

/-- Paper: Complete Theorem I.3.5.3.2 c5, pp. 103–104. Over `B = ℤ[1/2]` (`N = 2`), no system of
`L(2)`-linear comparisons `a : QY ≃ₗ[L(2)] VY` induces the specified period comparisons
`properBetaObjectwise d e g s h i` across all primes `p ∤ 2`, period data `d`, embeddings `e`,
smooth proper schemes `Y → Spec(ℤ[1/2])`, and integer degrees `i : ℤ`. -/
theorem no_system_inducing_properBetaObjectwise_at_two :
    ¬ ∃ a : ∀ {Y : Scheme.{0}} (g : Y ⟶ Base(2)) (s : Smooth g), IsProper g → (i : ℤ) →
        QY g s i ≃ₗ[L(2)] VY g i,
      ∀ (p : Nat.Primes) [Fact p.val.Prime] (d : PeriodData 2 p) (e : Embeddings p)
        {Y : Scheme.{0}} (g : Y ⟶ Base(2)) (s : Smooth g) (h : IsProper g) (i : ℤ) (x : QY g s i),
        letI : Algebra L(2) (Localization.Away d.μ) := d.toTp.toAlgebra
        properBetaObjectwise d e g s h i (1 ⊗ₜ x) = 1 ⊗ₜ a g s h i x := by
  rintro ⟨a, ha⟩
  have h32 : ¬ (three : Nat.Primes).val ∣ (2 : ℕ+).val := by decide
  obtain ⟨d, e⟩ := properBetaObjectwise_exists 2 three h32
  exact no_gaussian_descent_properBetaObjectwise d e
    ⟨a gaussian.hom gs gp 0, fun x => ha three d e gaussian.hom gs gp 0 x⟩

/-- Paper: Complete Theorem I.3.5.3.2 c5, pp. 103–104. In general no system of comparisons over
`L(N)` induces the specified period comparisons `β_{Y,p}` (`properBetaObjectwise d e g s h i`). -/
theorem no_system_inducing_properBetaObjectwise :
    ¬ ∃ a : ∀ (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Base(N)) (s : Smooth g), IsProper g → (i : ℤ) →
        QY g s i ≃ₗ[L(N)] VY g i,
      ∀ (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime] (d : PeriodData N p) (e : Embeddings p)
        {Y : Scheme.{0}} (g : Y ⟶ Base(N)) (s : Smooth g) (h : IsProper g) (i : ℤ) (x : QY g s i),
        letI : Algebra L(N) (Localization.Away d.μ) := d.toTp.toAlgebra
        properBetaObjectwise d e g s h i (1 ⊗ₜ x) = 1 ⊗ₜ a N g s h i x := by
  rintro ⟨a, ha⟩
  exact no_system_inducing_properBetaObjectwise_at_two
    ⟨fun {Y} g s h i => a 2 g s h i, fun p _ d e {Y} g s h i x => ha 2 p d e g s h i x⟩

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
