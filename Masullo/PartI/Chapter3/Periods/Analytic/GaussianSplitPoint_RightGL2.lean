module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightGL2_Matrix
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightGL2_Imports

/-!
# The right-hand side of Gaussian `c5` by invertibility modulo `3`

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; SGA 4 XVI Thm. 4.1, Sch1 Thm. 9.3, BMS Thm. 5.7.

The two canonical mod-`3` split-point evaluations `pointSplitEvalPlus` and `pointSplitEvalMinus`
send the image of a pure Betti class `1 ⊗ b` to the reductions of two additive maps
`φ₊ φ₋ : H⁰_B → ℤ/3`, the level-`1` values of the integral étale class of `b` at the two split
points. If both vanish, the attached rigid section of the constant sheaf `ℤ/3` vanishes at both
split points. The two split points cover the rigid generic fibre of the Gaussian model by open
immersions, so the section is zero (`eq_zero_of_splitSectionValue`). The integral étale class
is then zero modulo `3` (Sch1 Thm. 9.3 and the integral étale–Betti comparison), so both values
of `b` are divisible by `3`. Thus `(φ₊, φ₋)` induces an invertible map `(ℤ/3)² → (ℤ/3)²`, and
`no_gaussian_descent_of_betti_matrix` concludes from the two q-side ratio hypotheses alone.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open scoped TensorProduct
open CategoryTheory CategoryTheory.Abelian
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage EtaleComparison
open Masullo.ADI.Scholze (bettiCoh singularCochainComplexInt complexPoints)
open scoped NormedField Valued

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance gl2PrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

section Kernel

/-- A Betti class whose reduction modulo `3` vanishes has both values divisible by `3`. -/
private theorem reduction_ker (b : bettiCoh gaussian.hom 0)
    (h : HomologicalComplex.homologyMap
      (Coefficients.reduction (singularChains gaussian.hom) three 1) 0 b = 0) :
    ∀ p, ((gaussianValues b p : ℤ) : ZMod 3) = 0 := by
  intro p
  let K := singularCochainComplexInt (complexPoints gaussian.hom)
  obtain ⟨c, rfl⟩ := (CochainComplex.isoHomologyπ₀ K).toLinearEquiv.surjective b
  have hc : (CochainComplex.isoHomologyπ₀ K).toLinearEquiv c = (K.homologyπ 0).hom c := rfl
  rw [hc, gaussianValues_cycle]
  have h2 := congrArg (fun f => f.hom c) (HomologicalComplex.homologyπ_naturality
    (Coefficients.reduction (singularChains gaussian.hom) three 1) 0)
  dsimp only at h2
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, h, ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  let L := Coefficients.cochains (singularChains gaussian.hom) (ZMod ((three).val ^ 1))
  have h4 : (HomologicalComplex.cyclesMap
      (Coefficients.reduction (singularChains gaussian.hom) three 1) 0).hom c = 0 := by
    apply (CochainComplex.isoHomologyπ₀ L).toLinearEquiv.injective
    rw [map_zero]
    exact h2.symm
  have h5 := congrArg (fun f => f.hom c) (HomologicalComplex.cyclesMap_i
    (Coefficients.reduction (singularChains gaussian.hom) three 1) 0)
  dsimp only at h5
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, h4, map_zero, ModuleCat.hom_comp,
    LinearMap.comp_apply] at h5
  exact (LinearMap.congr_fun h5 (gaussianVertex p)).symm

end Kernel

variable (d : PeriodData 2 three)

local instance gl2W : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "M₃" => T₃ ⧸ Ideal.span {(3 : T₃)}
local instance gl2Period : Algebra L₂ T₃ := d.toTp.toAlgebra
local instance gl2PadicT : Algebra ℤ_[3] T₃ := (ProperBeta.padicScalars d).toAlgebra
local notation "O₃" => 𝒪[ℂ_[3]]
local notation "P₃" => pointModel (cyclo d)
local notation "M(" g ")" => model d g gs
local notation "βQ(" q ")" => qToFormal d gaussian.hom gs q gp 0
local notation "pt(" i ")" => gaussianPoints (i : Fin 2)

section Values

variable (e : Embeddings three)

/-- A Betti class whose attached level-`1` rigid section is zero has both values divisible
by `3`. -/
private theorem values_of_section_zero (b : bettiCoh gaussian.hom 0)
    (hx : IsBettiSection d e 1 b 0) (i : Fin 2) :
    ((gaussianValues b pt(i) : ℤ) : ZMod 3) = 0 := by
  have : IsProper gaussian.hom := gp
  have := properStructure d gaussian.hom gp
  have h0 : (genericChart d (model d gaussian.hom gs)).readZero (coefficients three 1)
      (finiteMap d gaussian.hom gs 1 0 (actualPi three gaussian.hom 0 1
        ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b)))) = 0 :=
    hx.trans (Chart.pullSection_zero _ _ _ _)
  have h1 := (map_eq_zero_iff _ ((genericChart d (model d gaussian.hom gs)).readZero
    (coefficients three 1)).injective).mp h0
  have hinj : Function.Injective (finiteMap d gaussian.hom gs 1 0) := by
    have hb := ConcreteCategory.bijective_of_isIso
      (ProperBetaBMS57.finiteIso d gaussian.hom gs gp 1 0).hom
    rw [ProperBetaBMS57.finiteIso_hom d gaussian.hom gs gp 1 0] at hb
    exact hb.injective
  have h2 : actualPi three gaussian.hom 0 1
      ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b)) = 0 :=
    hinj (h1.trans (map_zero _).symm)
  rw [actualPi_etaleBetti_symm_unconditional e gs gp 1 0 b] at h2
  erw [AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff] at h2
  exact reduction_ker b h2 pt(i)

/-- The level-`1` value, at the split point with coordinate `r`, of the integral étale class of
a Betti class, as an additive map to `ℤ/3`. -/
private def splitPhi (r : O₃) (hr : r ^ 2 + 1 = 0) : bettiCoh gaussian.hom 0 →+ ZMod 3 :=
  letI := properStructure d gaussian.hom gp
  AddMonoidHom.mk' (fun b => pointStageOneEquiv d (projection d P₃ 0 1
    (analyticMap d P₃ M(gaussian.hom) (splitPoint d r hr) (splitPoint_over d r hr) 0
      (etaleToIntegral d gaussian.hom gs (unconditionalRealization d) gp 0
        ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b))))))
    (by
      intro x y
      simp only [TensorProduct.tmul_add, map_add]
      erw [map_add, map_add]
      exact map_add _ _ _)

private theorem splitPhi_eval (r : O₃) (hr : r ^ 2 + 1 = 0) (b : bettiCoh gaussian.hom 0) :
    splitEvalMod3 d (pointStageOneLinear d) r hr
        (gaussianImage d (unconditionalRealization d) e (1 ⊗ₜ[ℤ] b)) =
      toMod3 d (splitPhi d e r hr b) :=
  (splitEvalMod3_gaussianImage d e (pointStageOneLinear d) r hr b).trans
    (pointStageOneLinear_apply d _)

private theorem splitPhi_section (r : O₃) (hr : r ^ 2 + 1 = 0) (b : bettiCoh gaussian.hom 0)
    (x) (hx : IsBettiSection d e 1 b x) :
    splitPhi d e r hr b = splitSectionValue d (splitPoint d r hr) (splitPoint_over d r hr) x :=
  pointStageOneEquiv_projection_bettiSection d _ _ e b x hx

/-- A Betti class killed by both split-point values has both values divisible by `3`. -/
private theorem splitPhi_ker (b : bettiCoh gaussian.hom 0)
    (h₁ : splitPhi d e _ (integralRoot_sq e) b = 0)
    (h₂ : splitPhi d e _ (neg_integralRoot_sq e) b = 0) (i : Fin 2) :
    ((gaussianValues b pt(i) : ℤ) : ZMod 3) = 0 := by
  obtain ⟨x, hx⟩ := exists_isBettiSection d e 1 b
  have hx₁ := (splitPhi_section d e _ _ b x hx).symm.trans h₁
  have hx₂ := (splitPhi_section d e _ _ b x hx).symm.trans h₂
  have hx0 : x = 0 := eq_zero_of_splitSectionValue d (integralRoot e) (integralRoot_sq e) x
    (fun c => by cases c; exacts [hx₂, hx₁])
  subst hx0
  exact values_of_section_zero d e b hx i

end Values

/-- Paper: Complete I.3.5.3.2 c5, p. 104; SGA 4 XVI Thm. 4.1, Sch1 Thm. 9.3, BMS Thm. 5.7. The
right-hand side of the Gaussian descent obstruction, with no right-hand hypothesis, for an
arbitrary q-side map `qimg : Q₀ → H⁰`. Suppose that each of the two canonical mod-`3` split-point
evaluations `pointSplitEvalPlus` and `pointSplitEvalMinus` sends `qimg z` to a square root of
`-1` times `qimg 1`. Then there is no `L₂`-linear `a : Q₀ ≃ V₀` with `gaussianImage ∘ a = qimg`. -/
theorem no_gaussian_descent_of_left_mod3_ratios_map (e : Embeddings three)
    (qimg : Q₀ → formalH d gaussian.hom gs gp 0)
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      pointSplitEvalPlus d e (qimg gaussianZ) = I₁ * pointSplitEvalPlus d e (qimg gaussianQOne))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      pointSplitEvalMinus d e (qimg gaussianZ) = I₂ * pointSplitEvalMinus d e (qimg gaussianQOne)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) = qimg x := by
  refine no_gaussian_descent_of_betti_matrix_map d (unconditionalRealization d) e qimg
    (pointSplitEvalPlus d e) (pointSplitEvalMinus d e)
    (splitPhi d e _ (integralRoot_sq e)) (splitPhi d e _ (neg_integralRoot_sq e))
    (fun b => ?_) (fun b => ?_) (fun b h₁ h₂ i => splitPhi_ker d e b h₁ h₂ i) hq₁ hq₂
  · rw [pointSplitEvalPlus_def]
    exact splitPhi_eval d e _ _ b
  · rw [pointSplitEvalMinus_def]
    exact splitPhi_eval d e _ _ b

/-- Paper: Complete I.3.5.3.2 c5, p. 104; SGA 4 XVI Thm. 4.1, Sch1 Thm. 9.3, BMS Thm. 5.7. The
right-hand side of the Gaussian descent obstruction, with no right-hand hypothesis. Suppose that
on the q-side each of the two canonical mod-`3` split-point evaluations `pointSplitEvalPlus` and
`pointSplitEvalMinus` sends `z` to a square root of `-1` times `1`. Then the q-map admits no
`L₂`-linear descent through the Betti leg. -/
theorem no_gaussian_descent_of_left_mod3_ratios (e : Embeddings three) (q : LocalizedQ d)
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      pointSplitEvalPlus d e (βQ(q) (1 ⊗ₜ gaussianZ)) =
        I₁ * pointSplitEvalPlus d e (βQ(q) (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      pointSplitEvalMinus d e (βQ(q) (1 ⊗ₜ gaussianZ)) =
        I₂ * pointSplitEvalMinus d e (βQ(q) (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) = βQ(q) (1 ⊗ₜ x) :=
  no_gaussian_descent_of_left_mod3_ratios_map d e (fun x ↦ βQ(q) (1 ⊗ₜ x)) hq₁ hq₂

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
