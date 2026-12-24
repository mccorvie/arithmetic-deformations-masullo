module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_DegreeZeroBridge
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Cech
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_DirectProof
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_Calibration
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperObjectwiseComparison
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftMod3Ratio_Stage2_Imports

/-!
# Gaussian c5, Stage 2
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec IsProper)
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu AOmega.ProperPullback
open AOmega.ConstantsAssembly AOmega.PullbackClosure
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)

local instance stage2PrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

/-- The canonical period pair `instPeriodPairCyclo`, pinned for the cyclotomic data at `p = 3`. -/
local instance stage2PeriodPair (d : PeriodData 2 three) : PeriodPair (cyclo d) :=
  instPeriodPairCyclo (cyclo d)

/-- The separatedness field of the affine Gaussian model, pinned as an instance. -/
local instance stage2AffineSeparated (d : PeriodData 2 three) :
    AlgebraicGeometry.IsSeparated (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).a :=
  QIntegralModel.separated _

/-- The separatedness field of the pullback Gaussian model, pinned as an instance. -/
local instance stage2ProperSeparated (d : PeriodData 2 three) :
    AlgebraicGeometry.IsSeparated (integralModel d gaussian.hom gs gp).a :=
  QIntegralModel.separated _

/-- The commutative ring structure on the Witt ring of the period data, pinned as an instance. -/
local instance stage2W (d : PeriodData 2 three) : CommRing d.W := PeriodData.instCommRingW d

section ModelMap

variable (d : PeriodData 2 three)

/-- `gaussianModelMap d` is the forward map of `gaussianModelIso d`. -/
theorem gaussianModelMap_eq_iso : gaussianModelMap d = (gaussianModelIso d).hom :=
  (affineIntegralPullback (cyclo d) Gaussian.algebra).hom_ext
    ((gaussianModelMap_π d).trans ((Category.comp_id _).trans (gaussianModelIso_hom_fst d).symm))
    ((gaussianModelMap_a d).trans (gaussianModelIso_over d).symm)

end ModelMap

section SquareHelper

private theorem stage2MapSquare {C D : Type*} [Category* C] [Category* D]
    {W X Y Z : C} (F : C ⥤ D) {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {e : Y ⟶ Z}
    (h : a ≫ b = c ≫ e) : F.map a ≫ F.map b = F.map c ≫ F.map e := by
  rw [← F.map_comp, h, F.map_comp]

private theorem stage2MapThree {C : Type*} [Category* C] {R : Type*} [Ring R]
    (F : C ⥤ ModuleCat R) {W X Y Z : C} (a : W ⟶ X) (b : X ⟶ Y) (e : Y ⟶ Z) (m : F.obj W) :
    (F.map (a ≫ b ≫ e)).hom m = (F.map e).hom ((F.map (a ≫ b)).hom m) := by
  rw [← Category.assoc, F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- A generic seven-arrow chase: a chain through `F.map (e ≫ k ≫ e')`, a transported inverse and
two squares whose last vertical map is zero, is zero. -/
private theorem stage2ChainZero {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    (F : D ⥤ C) {B₀ B : D} {A A' W W' W'' Q Q' : C} (x₁ : A ⟶ A') (x₂ : A' ⟶ F.obj B₀)
    (e : B₀ ⟶ B) (k : B ⟶ B) (e' : B ⟶ B₀) (ti : F.obj B₀ ⟶ W) (e'' : B₀ ⟶ B)
    (t : F.obj B ⟶ W) (w₁ : W ⟶ W') (w₂ : W' ⟶ W'') (s₁ : F.obj B ⟶ Q) (k₁ : Q ⟶ Q)
    (t₁ : Q ⟶ W') (s₂ : Q ⟶ Q') (k₂ : Q' ⟶ Q') (t₂ : Q' ⟶ W'')
    (he : e' ≫ e'' = 𝟙 B) (ht : ti = F.map e'' ≫ t) (h₁ : s₁ ≫ t₁ = t ≫ w₁)
    (h₂ : F.map k ≫ s₁ = s₁ ≫ k₁) (h₃ : s₂ ≫ t₂ = t₁ ≫ w₂) (h₄ : k₁ ≫ s₂ = s₂ ≫ k₂)
    (hk : k₂ = 0) :
    x₁ ≫ x₂ ≫ F.map (e ≫ k ≫ e') ≫ ti ≫ w₁ ≫ w₂ = 0 := by
  subst ht hk
  have hcancel : F.map e' ≫ F.map e'' = 𝟙 _ := by rw [← F.map_comp, he, F.map_id]
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hcancel, ← reassoc_of% h₁, reassoc_of% h₂, ← h₃, reassoc_of% h₄,
    zero_comp, comp_zero, comp_zero, comp_zero, comp_zero, comp_zero]

/-- A generic five-arrow chase through two transported comparisons: if the first leg factors
through `LL.map (g₁ ≫ g₂)` and the full chain of `g₁ ≫ g₂` with the Witt pullbacks is zero,
then the composite through both comparisons is zero. -/
private theorem stage2GlueZero {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (LL : D ⥤ C) {A M M₂ M₃ : C} {Y₀ Y₀' Y₁ Y₂ Y₃ WS WG WP : D}
    (X : A ⟶ M) (K : A ⟶ LL.obj Y₀) (g₁ : Y₀ ⟶ Y₀') (g₂ : Y₀' ⟶ Y₁)
    (fS : M ≅ LL.obj Y₁) (fG : M₂ ≅ LL.obj Y₂) (fP : M₃ ≅ LL.obj Y₃)
    (tS : WS ≅ Y₁) (tG : WG ≅ Y₂) (tP : WP ≅ Y₃) (wGS : WS ⟶ WG) (wPG : WG ⟶ WP)
    (hA : X ≫ fS.hom = K ≫ LL.map (g₁ ≫ g₂))
    (hz : g₁ ≫ g₂ ≫ tS.inv ≫ wGS ≫ wPG = 0)
    (h0 : LL.map (0 : Y₀ ⟶ WP) = 0) :
    X ≫ (fS.hom ≫ LL.map (tS.inv ≫ wGS ≫ tG.hom) ≫ fG.inv) ≫
      (fG.hom ≫ LL.map (tG.inv ≫ wPG ≫ tP.hom) ≫ fP.inv) = 0 := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hA, ← LL.map_comp_assoc, ← LL.map_comp_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [show g₁ ≫ g₂ ≫ tS.inv ≫ wGS ≫ wPG ≫ tP.hom = 0 by rw [reassoc_of% hz, zero_comp]]
  rw [show (0 : Y₀ ⟶ Y₃) = (0 : Y₀ ⟶ WP) ≫ tP.hom from (zero_comp).symm, LL.map_comp, h0]
  simp only [zero_comp, comp_zero]

private theorem stage2MapApply3 {C : Type*} [Category* C] {R : Type*} [Ring R]
    (F : C ⥤ ModuleCat R) {W X Y Z : C} (a : W ⟶ X) (b : X ⟶ Y) (e : Y ⟶ Z) (m : F.obj W) :
    (F.map (a ≫ b ≫ e)).hom m = (F.map e).hom ((F.map b).hom ((F.map a).hom m)) := by
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

private theorem stage2MapApply4 {C : Type*} [Category* C] {R : Type*} [Ring R]
    (F : C ⥤ ModuleCat R) {V W X Y Z : C} (a₀ : V ⟶ W) (a : W ⟶ X) (b : X ⟶ Y) (e : Y ⟶ Z)
    (m : F.obj V) :
    (F.map ((a₀ ≫ a) ≫ b ≫ e)).hom m =
      (F.map e).hom ((F.map b).hom ((F.map a).hom ((F.map a₀).hom m))) := by
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Three linear maps commute with a scalar: if the chain sends `m` to `y`, it sends `c • m` to
`c • y`. -/
private theorem stage2SmulChain {R : Type*} [Ring R] {M₀ M₁ M₂ M₃ : Type*}
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] (f₀ : M₀ →ₗ[R] M₁) (f₁ : M₁ →ₗ[R] M₂)
    (f₂ : M₂ →ₗ[R] M₃) (c : R) (m : M₀) {y : M₃} (h : f₂ (f₁ (f₀ m)) = y) :
    f₂ (f₁ (f₀ (c • m))) = c • y := by
  rw [f₀.map_smul, f₁.map_smul, f₂.map_smul, h]

end SquareHelper

section XLevel

open ProEtale AnalyticSite AnalyticEtale Analytification AOmega.WittSection AOmega.FixedCech
open AOmega.GlobalComparison

attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local notation "X₃" => affineGeneric c Gaussian.algebra
local notation "hX₃" => affineGeneric_isLocallyNoetherianAnalytic c Gaussian.algebra
local notation "b₃" => affineGenericScalars c Gaussian.algebra
local notation "M₃" => analyticPeriodModule c (affineGenericScalars c Gaussian.algebra)
  (affineGeneric_isLocallyNoetherianAnalytic c Gaussian.algebra)
local notation "R₃" => (ULift (Ainf c) : Type 1)

/-- The Witt family of the global section `globalDiffSection s_z I` evaluated at `1`. -/
private def stage2DiffWitt
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : Ainf c) :
    ∀ U : (AnalyticProEtale X₃ hX₃)ᵒᵖ, (analyticWitt hX₃ l.val).obj.obj U :=
  letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  fun U => periodModuleWitt c U ((limit.π (M₃).obj U).hom ((globalDiffSection c s_z I).hom 1))

private theorem stage2DiffWitt_compat
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : Ainf c)
    {U V : (AnalyticProEtale X₃ hX₃)ᵒᵖ} (f : U ⟶ V) :
    ((analyticWitt hX₃ l.val).obj.map f).hom (stage2DiffWitt c s_z I U) =
      stage2DiffWitt c s_z I V := by
  let : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  refine (periodModuleWitt_map c f _).symm.trans ?_
  exact congrArg (periodModuleWitt c V)
    (ConcreteCategory.congr_hom (limit.w (M₃).obj f) ((globalDiffSection c s_z I).hom 1))

/-- `globalDiffSection s_z I` is the constant section `1` followed by multiplication by its own
Witt family. -/
private theorem stage2Diff_eq
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : Ainf c) :
    letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    globalDiffSection c s_z I = globalOneSection c ≫
      limMap (mulSection c hX₃ b₃ (stage2DiffWitt c s_z I)
        (stage2DiffWitt_compat c s_z I)).hom := by
  let : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  refine limit.hom_ext fun U => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  rw [Category.assoc, limMap_π]
  change _ = ((mulSection c hX₃ b₃ (stage2DiffWitt c s_z I)
    (stage2DiffWitt_compat c s_z I)).hom.app U).hom
      ((limit.π (M₃).obj U).hom ((globalOneSection c).hom 1))
  rw [globalOneSection_π, one_smul]
  change _ = ofWitt c hX₃ b₃ U (stage2DiffWitt c s_z I U * 1)
  rw [mul_one]
  rfl

local notation "S₃" => smoothModel c Gaussian.algebra
local notation "hS₃" => rigid_analytic (smoothModel c Gaussian.algebra)
local notation "mS₃" => Iso.hom (smoothModelRigidIso c Gaussian.algebra)

/-- The Witt family of `globalDiffSection s_z I`, pulled back to the smooth model. -/
private def stage2SmoothWitt
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : Ainf c) :
    ∀ U : (AnalyticProEtale (S₃).rigid hS₃)ᵒᵖ, (analyticWitt hS₃ l.val).obj.obj U :=
  pullSection mS₃ hX₃ hS₃ (stage2DiffWitt c s_z I)

/-- The derived global-sections unit of `globalDiffSection s_z I`, completed and transported to
the smooth model, is that of the constant section `1` followed by the derived completion of
multiplication by the pulled-back Witt family. -/
private theorem stage2Unit_transport
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : Ainf c) :
    haveI := completeTowerInjectives (ProEtale.analyticTopology (S₃).rigid hS₃) R₃
    PeriodCech.globalSectionsUnit c R₃ (M₃) (globalDiffSection c s_z I) ≫
        completeToModel c Gaussian.algebra =
      PeriodCech.globalSectionsUnit c R₃ (M₃) (globalOneSection c) ≫
        completeToModel c Gaussian.algebra ≫
        (RΓ (ProEtale.analyticTopology (S₃).rigid hS₃) R₃).map
          (eqToHom (ConstantsAssembly.period_eq c (S₃)) ≫
            koszulCompletionMap l.val (mulSection c hS₃ (Specialization.scalars (S₃))
              (stage2SmoothWitt c s_z I)
              (pullSection_compat mS₃ hX₃ hS₃ (stage2DiffWitt c s_z I))) ≫
            eqToHom (ConstantsAssembly.period_eq c (S₃)).symm) := by
  have := completeTowerInjectives (ProEtale.analyticTopology (S₃).rigid hS₃) R₃
  rw [stage2Diff_eq, globalSectionsUnit_natural, Category.assoc,
    completeToModel_natural c Gaussian.algebra
      (mulSection c hX₃ b₃ (stage2DiffWitt c s_z I) (stage2DiffWitt_compat c s_z I))
      (mulSection c hS₃ (Specialization.scalars (S₃)) (stage2SmoothWitt c s_z I)
        (pullSection_compat mS₃ hX₃ hS₃ (stage2DiffWitt c s_z I)))
      (fun P x => wittChange_mul mS₃ hX₃ hS₃ (stage2DiffWitt c s_z I)
        (stage2DiffWitt_compat c s_z I) P x)]
  rfl

/-- The Witt family of `globalDiffSection s_z I` is `s_z - I` read in the Witt ring. -/
private theorem stage2DiffWitt_eq
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : Ainf c) (U : (AnalyticProEtale X₃ hX₃)ᵒᵖ) :
    letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    letI := AnalyticEtale.finiteLimits hX₃
    stage2DiffWitt c s_z I U = periodModuleWitt c U ((limit.π (M₃).obj U).hom s_z) -
      (show (analyticWitt hX₃ l.val).obj.obj U from
        ((wittBase (ProEtale.analyticData X₃ hX₃) (Functor.op (toAdic X₃) ⋙ adicPlus) c
          (analyticScalars c b₃ hX₃)).app U).hom (ULift.up I)) := by
  let : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let := AnalyticEtale.finiteLimits hX₃
  change periodModuleWitt c U ((limit.π (M₃).obj U).hom ((globalDiffSection c s_z I).hom 1)) = _
  erw [globalDiffSection_def]
  change periodModuleWitt c U ((limit.π (M₃).obj U).hom
      ((LinearMap.toSpanSingleton R₃ (↑(limit (M₃).obj : ModuleCat.{1} R₃)) s_z) 1 -
        (globalOneSection c).hom ((⟨I⟩ : R₃) • (1 : R₃)))) = _
  rw [map_sub, LinearMap.toSpanSingleton_apply, one_smul, globalOneSection_π, smul_eq_mul,
    mul_one]
  exact congrArg (fun t : (analyticWitt hX₃ l.val).obj.obj U =>
    periodModuleWitt c U ((limit.π (M₃).obj U).hom s_z) - t) (mul_one _)

end XLevel

section PointLevel

open ProEtale AnalyticSite AnalyticEtale Analytification AOmega.WittSection AOmega.FixedCech
open AOmega.GlobalComparison

attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

variable (d : PeriodData 2 three)

local instance stage2CycloField : NontriviallyNormedField (cyclo d).C := Cyclo.fieldC (cyclo d)
local instance stage2CycloUltra : IsUltrametricDist (cyclo d).C := Cyclo.ultra (cyclo d)
local instance stage2CycloComplete : CompleteSpace (cyclo d).C := Cyclo.complete (cyclo d)
local instance stage2CycloClosed : IsAlgClosed (cyclo d).C := Cyclo.closed (cyclo d)
local instance stage2CycloExtension : NormedAlgebra ℚ_[3] (cyclo d).C := Cyclo.extension (cyclo d)

local notation "O₃" => 𝒪[ℂ_[3]]
local notation "X₃" => affineGeneric (cyclo d) Gaussian.algebra
local notation "hX₃" => affineGeneric_isLocallyNoetherianAnalytic (cyclo d) Gaussian.algebra
local notation "M₃" => analyticPeriodModule (cyclo d) (affineGenericScalars (cyclo d) Gaussian.algebra)
  (affineGeneric_isLocallyNoetherianAnalytic (cyclo d) Gaussian.algebra)
local notation "R₃" => (ULift (Ainf (cyclo d)) : Type 1)
local notation "S₃" => smoothModel (cyclo d) Gaussian.algebra
local notation "hS₃" => rigid_analytic (smoothModel (cyclo d) Gaussian.algebra)
local notation "G₃" => model d gaussian.hom gs
local notation "hG₃" => rigid_analytic (model d gaussian.hom gs)
local notation "P₃" => pointModel (cyclo d)
local notation "hP₃" => rigid_analytic (pointModel (cyclo d))
local notation "mGS" => formalMap (model d gaussian.hom gs) (smoothModel (cyclo d) Gaussian.algebra)
  (Iso.hom (gaussianModelIso d)) (gaussianModelIso_over d)
local notation "T₃" => Localization.Away d.μ
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame
local notation "H₀" => DerivedCategory.homologyFunctor (ModuleCat (Localization.Away d.μ)) 0
local notation "mSX" => Iso.hom (smoothModelRigidIso (cyclo d) Gaussian.algebra)


/-- The Witt value at the split point `r` of the global section `s_z`, and the vanishing at the
split point of the family `s_z - I`: there is `I` with `I² = -1` such that the Witt family of
`globalDiffSection s_z I`, pulled back to the point along the smooth model and the Gaussian
model, is zero. -/
private theorem stage2_exists_point_root
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃))
    (hsq : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      ∀ U : (AnalyticProEtale X₃ hX₃)ᵒᵖ,
        periodModuleWitt (cyclo d) U ((limit.π (M₃).obj U).hom s_z) *
          periodModuleWitt (cyclo d) U ((limit.π (M₃).obj U).hom s_z) = -1)
    (r : O₃) (hr : r ^ 2 + 1 = 0) :
    ∃ I : Ainf (cyclo d), I * I = -1 ∧ ∀ W,
      pullSection (formalMap (pointModel (cyclo d)) (model d gaussian.hom gs) (splitPoint d r hr)
          (splitPoint_over d r hr)) hG₃ hP₃
        (pullSection mGS hS₃ hG₃ (stage2SmoothWitt (cyclo d) s_z I)) W = 0 := by
  let : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let := AnalyticEtale.finiteLimits hX₃
  let := AnalyticEtale.finiteLimits hS₃
  let := AnalyticEtale.finiteLimits hG₃
  let := AnalyticEtale.finiteLimits hP₃
  let mPG := formalMap (pointModel (cyclo d)) (model d gaussian.hom gs) (splitPoint d r hr)
    (splitPoint_over d r hr)
  let topX := (ProEtale.ν (ProEtale.analyticData X₃ hX₃)).obj (⊤_ AnalyticEtale X₃)
  let Ψ := (evTop (l := three) mPG hG₃ hP₃).comp ((evTop (l := three) mGS hS₃ hG₃).comp
    (evTop (l := three) mSX hX₃ hS₃))
  let st := periodModuleWitt (cyclo d) (op topX) ((limit.π (M₃).obj (op topX)).hom s_z)
  refine ⟨(pointModelWittEquiv (cyclo d)).symm (Ψ st), ?_, fun W => ?_⟩
  · apply (pointModelWittEquiv (cyclo d)).injective
    rw [map_mul, RingEquiv.apply_symm_apply, ← map_mul, hsq, map_neg, map_one, map_neg, map_one]
  · refine pullSection_eq_zero mPG hG₃ hP₃ _ ?_ W
    change Ψ (stage2DiffWitt (cyclo d) s_z _ (op topX)) = 0
    rw [stage2DiffWitt_eq (cyclo d) s_z _ (op topX)]
    change Ψ (st - _) = 0
    rw [map_sub, sub_eq_zero]
    dsimp only
    change Ψ st = evTop (l := three) mPG hG₃ hP₃
      (evTop (l := three) mGS hS₃ hG₃ (evTop (l := three) mSX hX₃ hS₃ _))
    have e1 := evTop_wittBase (l := three) (cyclo d) mSX hX₃ hS₃ _ _
      (smoothModelRigidIso_scalars (cyclo d) Gaussian.algebra)
      (ULift.up ((pointModelWittEquiv (cyclo d)).symm (Ψ st)))
    have e2 := evTop_wittBase (l := three) (cyclo d) mGS hS₃ hG₃ _ _
      (PullbackClosure.formalMap_scalars (cyclo d) _ _ _ _)
      (ULift.up ((pointModelWittEquiv (cyclo d)).symm (Ψ st)))
    have e3 := evTop_wittBase (l := three) (cyclo d) mPG hG₃ hP₃ _ _
      (PullbackClosure.formalMap_scalars (cyclo d) _ _ _ _)
      (ULift.up ((pointModelWittEquiv (cyclo d)).symm (Ψ st)))
    refine ((pointModelWittEquiv (cyclo d)).apply_symm_apply (Ψ st)).symm.trans
      (((pointModelWittEquiv_apply (cyclo d) _).trans e3.symm).trans ?_)
    exact congrArg (evTop (l := three) mPG hG₃ hP₃)
      (e2.symm.trans (congrArg (evTop (l := three) mGS hS₃ hG₃) e1.symm))

/-- The chain of the derived global-sections unit of `globalDiffSection s_z I`, completed and
transported to the smooth model, followed by the Witt-limit pullbacks along the Gaussian model
and the split point, is zero once the pulled-back Witt family vanishes at the point. -/
private theorem stage2_chain_zero
    (s_z : letI : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      (limit (M₃).obj : ModuleCat.{1} R₃)) (I : Ainf (cyclo d)) (r : O₃) (hr : r ^ 2 + 1 = 0)
    (h0 : ∀ W, pullSection (formalMap (pointModel (cyclo d)) (model d gaussian.hom gs)
        (splitPoint d r hr) (splitPoint_over d r hr)) hG₃ hP₃
        (pullSection mGS hS₃ hG₃ (stage2SmoothWitt (cyclo d) s_z I)) W = 0) :
    haveI := properStructure d gaussian.hom gp
    haveI : IsProper (Analytification.sp (algebraMap _ _)) := frameModelMap_gaussian_isProper d
    haveI := completeTowerInjectives (ProEtale.analyticTopology (S₃).rigid hS₃) R₃
    PeriodCech.globalSectionsUnit (cyclo d) R₃ (M₃) (globalDiffSection (cyclo d) s_z I) ≫
      completeToModel (cyclo d) Gaussian.algebra ≫ (targetIso (cyclo d) (S₃)).inv ≫
      wittPullback (cyclo d) (G₃) (S₃) (gaussianModelIso d).hom (gaussianModelIso_over d) ≫
      wittPullback (cyclo d) (P₃) (G₃) (splitPoint d r hr) (splitPoint_over d r hr) = 0 := by
  have := properStructure d gaussian.hom gp
  have : IsProper (Analytification.sp (algebraMap _ _)) := frameModelMap_gaussian_isProper d
  have := completeTowerInjectives (ProEtale.analyticTopology (S₃).rigid hS₃) R₃
  rw [reassoc_of% (stage2Unit_transport (cyclo d) s_z I)]
  refine stage2ChainZero (RΓ (ProEtale.analyticTopology (S₃).rigid hS₃) R₃) _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
    (targetIso_completedToWitt (l := three) (cyclo d) (S₃))
    (completedToWitt_natural (cyclo d) (G₃) (S₃) (gaussianModelIso d).hom
      (gaussianModelIso_over d))
    (koszulMulSection_sectionsMap (cyclo d) (G₃) (S₃) (gaussianModelIso d).hom
      (gaussianModelIso_over d) _ _)
    (completedToWitt_natural (cyclo d) (P₃) (G₃) (splitPoint d r hr) (splitPoint_over d r hr))
    (koszulMulSection_sectionsMap (cyclo d) (P₃) (G₃) (splitPoint d r hr)
      (splitPoint_over d r hr) _ _) ?_
  have := ConstantsArrow.enoughTowers (ProEtale.analyticTopology (P₃).rigid hP₃) R₃
  refine (congrArg (fun m => (RΓ (ProEtale.analyticTopology (P₃).rigid hP₃) R₃).map
    (koszulCompletionMap 3 m))
    (mulSection_eq_zero (l := three) (cyclo d) hP₃ (Specialization.scalars (P₃)) _ _ h0)).trans ?_
  rw [koszulCompletionMap_zero, RΓ_map_zero]
  rfl

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2; BMS Proposition 9.14 and
Theorem 14.3(iv). For any prismatic-AΩ comparison data `a`, the pullbacks along a split point of
the Gaussian affine classes of `z` and of `1` differ by a square root of `-1`: the Witt value at the
point of the global section `s_z` of the analytic period module. -/
theorem affineSplitPull_ratio_of_data
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : PrismaticAOmegaComparisonData (cyclo d)) (r : O₃) (hr : r ^ 2 + 1 = 0) :
    ∃ I : T₃, I * I = -1 ∧ splitPull d r hr (affineFormalClassOfData d a gaussZ) =
      I • splitPull d r hr (affineFormalClassOfData d a 1) := by
  let : HasLimitsOfShape (AnalyticProEtale X₃ hX₃)ᵒᵖ (ModuleCat.{1} R₃) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let s : Set.Ici (Gaussian.frame.completedUnits (.period (cyclo d))) :=
    ⟨_, Set.mem_Ici.2 le_rfl⟩
  have := Gaussian.nonunit (cyclo d) rfl s
  obtain ⟨s_z, hs_z, hsq⟩ := exists_global_witt_z (cyclo d) s rfl
  obtain ⟨I₀, hI₀, h0⟩ := stage2_exists_point_root d s_z hsq r hr
  obtain ⟨src, hsrc⟩ := qSiteMorph_diff_localized (cyclo d) s rfl a I₀ s_z hs_z
  refine ⟨algebraMap d.W T₃ I₀, ?_, ?_⟩
  · refine (map_mul (algebraMap d.W T₃) I₀ I₀).symm.trans ?_
    rw [show (I₀ * I₀ : d.W) = -1 from hI₀]
    exact (map_neg (algebraMap d.W T₃) 1).trans (congrArg Neg.neg (map_one _))
  · have := properStructure d gaussian.hom gp
    have := smoothStructure d gaussian.hom gs
    have : IsProper (Analytification.sp (algebraMap _ _)) := frameModelMap_gaussian_isProper d
    have : IsProper gaussian.hom := gp
    have hprop : @IsProper _ (Spec (CommRingCat.of 𝒪[(cyclo d).C]))
        (structureMap d gaussian.hom) := modelProper d gaussian.hom
    have := hprop.toIsSeparated
    have := hprop.toLocallyOfFiniteType
    have := hprop.toUniversallyClosed
    have : @AlgebraicGeometry.QuasiCompact _ (Spec (CommRingCat.of 𝒪[(cyclo d).C]))
        (structureMap d gaussian.hom) :=
      ⟨fun _ _ hc => (AlgebraicGeometry.Scheme.Hom.isProperMap _).isCompact_preimage hc⟩
    have := completeTowerInjectives (ProEtale.analyticTopology (S₃).rigid hS₃) R₃
    let LL := largeLocalization d
    let Φ₁ := (formalGenericLarge d (S₃)).hom ≫
        LL.map ((targetIso (cyclo d) (S₃)).inv ≫
          wittPullback (cyclo d) (G₃) (S₃) (gaussianModelIso d).hom (gaussianModelIso_over d) ≫
          (targetIso (cyclo d) (G₃)).hom) ≫ (formalGenericLarge d (G₃)).inv
    let Φ₂ := (formalGenericLarge d (G₃)).hom ≫
        LL.map ((targetIso (cyclo d) (G₃)).inv ≫
          wittPullback (cyclo d) (P₃) (G₃) (splitPoint d r hr) (splitPoint_over d r hr) ≫
          (targetIso (cyclo d) (P₃)).hom) ≫ (formalGenericLarge d (P₃)).inv
    have hcls : ∀ x : GaussA, splitPull d r hr (affineFormalClassOfData d a x) =
        ((H₀).map Φ₂).hom (((H₀).map Φ₁).hom (((H₀).map ((invertMuLarge d).map
          (qSiteMorph (cyclo d) rfl x ≫ (a.iso Gaussian.algebra).hom))).hom (qSiteUnitGen d))) := by
      intro x
      rw [splitPull_eq, affineFormalClassOfData_def, smoothAffineClassOfData_def]
      rfl
    let I₁ : d.W := I₀
    let I₂ : (QBase.period (cyclo d)).ring := I₀
    let L := (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex
      (QBase.period (cyclo d)).ring).map
      ((CochainComplex.single₀ (ModuleCat.{0} (QBase.period (cyclo d)).ring)).map
        (I₂ • 𝟙 (ModuleCat.of (QBase.period (cyclo d)).ring (QBase.period (cyclo d)).ring)))
    let V := (ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory
    have := invertMu_additive (ULift.up d.μ)
    have hadd : (invertMuLarge d).Additive :=
      (inferInstance : (invertMu (ULift.up d.μ) ⋙ V).Additive)
    have hzero : (invertMuLarge d).map ((qSiteMorph (cyclo d) rfl gaussZ - L ≫
        qSiteMorph (cyclo d) rfl 1) ≫ (a.iso Gaussian.algebra).hom) ≫ Φ₁ ≫ Φ₂ = 0 := by
      refine stage2GlueZero LL _ (V.map ((invertMu (periodMu (cyclo d))).map src.hom))
        (PeriodCech.globalSectionsUnit (cyclo d) R₃ (M₃) (globalDiffSection (cyclo d) s_z I₀))
        (completeToModel (cyclo d) Gaussian.algebra) _ _ _ _ _ _ _ _ ?_
        (stage2_chain_zero d s_z I₀ r hr h0) ?_
      · refine Eq.trans ?_ ((congrArg V.map hsrc).trans ?_)
        · rw [← formalToProEtaleLocalized_eq_formalGenericLarge (l := three) d Gaussian.algebra]
          exact (V.map_comp _ _).symm
        · exact (congrArg V.map (Functor.map_comp _ _ _)).trans (V.map_comp _ _)
      · have : LL.Additive := (inferInstance : ((ModuleCat.restrictScalars.{1}
          (ULift.ringEquiv (R := d.W)).symm.toRingHom).mapDerivedCategory ⋙ invertMuLarge d).Additive)
        exact LL.map_zero _ _
    have e : (invertMuLarge d).map ((qSiteMorph (cyclo d) rfl gaussZ - L ≫
        qSiteMorph (cyclo d) rfl 1) ≫ (a.iso Gaussian.algebra).hom) =
        (invertMuLarge d).map (qSiteMorph (cyclo d) rfl gaussZ ≫ (a.iso Gaussian.algebra).hom) -
          (invertMuLarge d).map L ≫ (invertMuLarge d).map (qSiteMorph (cyclo d) rfl 1 ≫
            (a.iso Gaussian.algebra).hom) :=
      ((congrArg (invertMuLarge d).map (Preadditive.sub_comp _ _ _)).trans
        (Functor.map_sub _)).trans (congrArg (fun t => _ - t)
          ((congrArg (invertMuLarge d).map (Category.assoc _ _ _)).trans
            (Functor.map_comp _ _ _)))
    have hmor : (invertMuLarge d).map (qSiteMorph (cyclo d) rfl gaussZ ≫
        (a.iso Gaussian.algebra).hom) ≫ Φ₁ ≫ Φ₂ = ((invertMuLarge d).map L ≫
        (invertMuLarge d).map (qSiteMorph (cyclo d) rfl 1 ≫ (a.iso Gaussian.algebra).hom)) ≫
          Φ₁ ≫ Φ₂ := by
      refine sub_eq_zero.1 ?_
      refine (Preadditive.sub_comp _ _ _).symm.trans ?_
      exact (congrArg (· ≫ Φ₁ ≫ Φ₂) e.symm).trans hzero
    have hg : ((H₀).map ((invertMuLarge d).map L)).hom (qSiteUnitGen d) =
        algebraMap d.W T₃ I₁ • qSiteUnitGen d := qSiteUnitGen_smul d I₁
    have hH := (stage2MapApply3 (H₀) _ _ _ _).symm.trans
      ((congrArg (fun f => ((H₀).map f).hom (qSiteUnitGen d)) hmor).trans
        (stage2MapApply4 (H₀) _ _ _ _ _))
    refine (hcls gaussZ).trans (hH.trans ?_)
    refine (congrArg (fun t => ((H₀).map Φ₂).hom (((H₀).map Φ₁).hom (((H₀).map
      ((invertMuLarge d).map (qSiteMorph (cyclo d) rfl 1 ≫ (a.iso Gaussian.algebra).hom))).hom t)))
        hg).trans ?_
    exact stage2SmulChain ((H₀).map ((invertMuLarge d).map (qSiteMorph (cyclo d) rfl 1 ≫
      (a.iso Gaussian.algebra).hom))).hom ((H₀).map Φ₁).hom ((H₀).map Φ₂).hom
      (algebraMap d.W T₃ I₀) (qSiteUnitGen d) (hcls 1).symm

end PointLevel

section PullbackClass

variable (d : PeriodData 2 three)

local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame

/-- Localized pullback along `gaussianModelMap d` is `targetMap` along `gaussianModelIso d`. -/
theorem localized_formalSections_pullback_gaussian :
    have := properStructure d gaussian.hom gp
    have := smoothStructure d gaussian.hom gs
    haveI : IsProper (Analytification.sp (algebraMap _ _)) := frameModelMap_gaussian_isProper d
    (ProperBetaMaster.localized d 0).map (formalSections_pullback (cyclo d)
        (integralModel d gaussian.hom gs gp).atlas
        (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas (gaussianModelMap d)
        (gaussianModelMap_a d)) =
      targetMap d (model d gaussian.hom gs) (smoothModel (cyclo d) Gaussian.algebra)
        (gaussianModelIso d).hom (gaussianModelIso_over d) 0 := by
  have : IsProper (integralModel d gaussian.hom gs gp).a := properStructure d gaussian.hom gp
  have := properStructure d gaussian.hom gp
  have := smoothStructure d gaussian.hom gs
  have : IsProper (Analytification.sp (algebraMap _ _)) := frameModelMap_gaussian_isProper d
  have : IsProper (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).a :=
    frameModelMap_gaussian_isProper d
  let D := (integralModel d gaussian.hom gs gp).atlas
  let E := (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).atlas
  let f := gaussianModelMap d
  let hf := gaussianModelMap_a d
  let S := Localization.Away (periodMu (cyclo d))
  let H := DerivedCategory.homologyFunctor (ModuleCat.{1} S) 0
  let L := localizeModules (periodMu (cyclo d)) S
  have key := localized_pullback_of_classes d D E f hf 0 (fun _ =>
    wittClass_natural_of_factors (cyclo d) D E f hf 0
      (stage2MapSquare H (removeFormalEta_natural (cyclo d) D E f hf))
      (stage2MapSquare H (stage2MapSquare L (completedToWitt_natural (cyclo d) D E f hf))))
  have e : ∀ (f' : (integralModel d gaussian.hom gs gp).Z ⟶
      (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).Z)
      (hf' : f' ≫ (QIntegralModel.ofAffine (cyclo d) Gaussian.algebra).a = structureMap d gaussian.hom),
      f' = (gaussianModelIso d).hom →
      targetMap d (model d gaussian.hom gs) (smoothModel (cyclo d) Gaussian.algebra) f' hf' 0 =
        targetMap d (model d gaussian.hom gs) (smoothModel (cyclo d) Gaussian.algebra)
          (gaussianModelIso d).hom (gaussianModelIso_over d) 0 := by
    rintro _ _ rfl; rfl
  exact key.trans (e f hf (gaussianModelMap_eq_iso d))

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2. For combined BS 17.2 data `a`, the
class `pulledAffineClassOfData d a x` (through `formalSections_pullback` along
`gaussianModelMap d`) is the class `affineFormalClassOfData d a.affine x` (through `targetMap`
along `gaussianModelIso d`). -/
theorem pulledAffineClassOfData_eq [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)]
    (a : CombinedPrismaticAOmegaComparisonData (cyclo d)) (x : GaussA) :
    pulledAffineClassOfData d a x = affineFormalClassOfData d a.affine x := by
  rw [pulledAffineClassOfData_def, affineFormalClassOfData_def, smoothAffineClassOfData_def,
    ← localized_formalSections_pullback_gaussian d]
  exact stage2MapThree (ProperBetaMaster.localized d 0) _ _ _ _

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 17.2. The class `pulledAffineClass d x` of
the canonical combined BS 17.2 data is `affineFormalClassOfData` of its affine part. -/
theorem pulledAffineClass_eq_affineFormalClass
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (x : GaussA) :
    pulledAffineClass d x = affineFormalClassOfData d
      (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine x :=
  pulledAffineClassOfData_eq d _ x

end PullbackClass

section Descent

open ProperBeta EtaleComparison

local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0
local notation "SmSch" => Masullo.ADII.Descent.smoothSchemes.FullSubcategory

variable (d : PeriodData 2 three)

local notation "T₃" => Localization.Away d.μ
local instance stage2Period : Algebra L₂ T₃ := d.toTp.toAlgebra
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2; SGA 4 XVI Thm. 4.1;
BMS Theorem 5.7. The c5 non-descent statement for the actual objectwise comparison
`properQToFormalObjectwise`, from a cover-level Taylor datum with
`t.iso = coverTaylorQObjectwiseIso`, the two degree-0 calibrations of `1` and `z` up to a common
scalar, and the split-pull ratios of the affine classes `affineFormalClassOfData` of the affine
part of the canonical combined BS 17.2 data. The agreement of these classes with
`pulledAffineClass` is `pulledAffineClass_eq_affineFormalClass`. -/
theorem no_gaussian_descent_objectwise_of_cover_and_affine_ratios (e : Embeddings three)
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (t : CoverTaylorQData (cyclo d))
    (ht : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
      t.iso Y U = coverTaylorQObjectwiseIso (cyclo d) Y U)
    (w : d.W) (c₁ : DegreeZeroCalibration d w gaussianQOne 1)
    (c_z : DegreeZeroCalibration d w gaussianZ gaussZ)
    (hplus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (integralRoot e) (integralRoot_sq e) (affineFormalClassOfData d
        (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine gaussZ) =
        I • splitPull d (integralRoot e) (integralRoot_sq e) (affineFormalClassOfData d
          (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine 1))
    (hminus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (-integralRoot e) (neg_integralRoot_sq e) (affineFormalClassOfData d
        (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine gaussZ) =
        I • splitPull d (-integralRoot e) (neg_integralRoot_sq e) (affineFormalClassOfData d
          (bs_17_2_combined_prismatic_aomega_comparison (cyclo d)).some.affine 1)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) =
        properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ x) :=
  no_gaussian_descent_objectwise_of_cover_and_affine_splitPull d e t ht w c₁ c_z
    (pulledAffineClass_eq_affineFormalClass d 1) (pulledAffineClass_eq_affineFormalClass d gaussZ)
    hplus hminus

end Descent

section CoverTaylor

open ProperBeta EtaleComparison Masullo.ADII.Hab.TaylorNatural

local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0

variable (d : PeriodData 2 three)

local notation "T₃" => Localization.Away d.μ
local instance stage2CoverPeriod : Algebra L₂ T₃ := d.toTp.toAlgebra
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame
local notation "Kg" => completedDW d (siteD gaussian.hom gs)

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2; SGA 4 XVI Thm. 4.1;
BMS Theorem 5.7. The c5 non-descent statement for the actual objectwise comparison
`properQToFormalObjectwise`, with the cover-level Taylor datum discharged by
`coverTaylorQData` and the split-pull ratios at `±integralRoot e` discharged by
`affineSplitPull_ratio_of_data` (via `pulledAffineClass_eq_affineFormalClass`). The only
remaining inputs are the two forward degree-0 calibration class equations
(`degreeZeroCalibration_iff_forward`) of `gaussianQOne ↦ 1` and `gaussianZ ↦ z` with one
common scalar `w`. -/
theorem no_gaussian_descent_objectwise_of_forward_calibrations (e : Embeddings three)
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (w : d.W)
    (c₁ : algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) =
        ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
          (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
            (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne)))))
    (c_z : algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) =
        ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
          (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
            (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ))))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) =
        properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ x) :=
  no_gaussian_descent_objectwise_of_cover_and_affine_ratios d e (coverTaylorQData (cyclo d))
    (coverTaylorQData_iso (cyclo d)) w ((degreeZeroCalibration_iff_forward d w _ _).2 c₁)
    ((degreeZeroCalibration_iff_forward d w _ _).2 c_z)
    (affineSplitPull_ratio_of_data d _ (integralRoot e) (integralRoot_sq e))
    (affineSplitPull_ratio_of_data d _ (-integralRoot e) (neg_integralRoot_sq e))

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2; SGA 4 XVI Thm. 4.1;
BMS Theorem 5.7. The same non-descent statement for the specified comparison
`properBetaObjectwise d e gaussian.hom gs gp 0`: given the two forward degree-0 calibration class
equations of `gaussianQOne ↦ 1` and `gaussianZ ↦ z` with one common scalar `w`, there is no
`L₂`-linear isomorphism `a : Q₀ ≃ V₀` with `β(1 ⊗ x) = 1 ⊗ a x` for all `x`. -/
theorem no_gaussian_descent_properBetaObjectwise_of_forward_calibrations (e : Embeddings three)
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (w : d.W)
    (c₁ : algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl 1)).hom (qSiteUnitGen d) =
        ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
          (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
            (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne)))))
    (c_z : algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl gaussZ)).hom (qSiteUnitGen d) =
        ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
          (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
            (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ))))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      properBetaObjectwise d e gaussian.hom gs gp 0 (1 ⊗ₜ x) = 1 ⊗ₜ a x := by
  rintro ⟨a, ha⟩
  have key : ∀ (n : ℕ) (y : T₃ ⊗[L₂] QY gaussian.hom gs n),
      unconditionalBettiToFormal d gaussian.hom gs e gp n
          (properBetaObjectwise d e gaussian.hom gs gp n y) =
        properQToFormalObjectwise d gaussian.hom gs gp n y := by
    intro n y
    rw [properBetaObjectwise_ofNat d e gaussian.hom gs gp n]
    exact LinearEquiv.apply_symm_apply _ _
  refine no_gaussian_descent_objectwise_of_forward_calibrations d e w c₁ c_z ⟨a, fun x => ?_⟩
  exact (gaussianImage_def d (unconditionalRealization d) e (a x)).trans
    ((congrArg (unconditionalBettiToFormal d gaussian.hom gs e gp 0) (ha x)).symm.trans
      (key 0 (1 ⊗ₜ x)))

end CoverTaylor

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
