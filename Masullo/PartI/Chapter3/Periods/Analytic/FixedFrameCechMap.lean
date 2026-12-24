module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Imports

/-!
# Evaluation in the Witt sheaf of the fixed-frame Čech nerve

Paper: Complete I.3.5.3.1, p. 102, via BMS §5 and Proposition 9.14.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance 2000] frameSheafify frameGrothendieck

section Naturality

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  {p : Nat.Primes} [hp : Fact p.val.Prime] (Γ : Cᵒᵖ ⥤ CommRingCat.{0})
  {X Y : (objects S).FullSubcategoryᵒᵖ}

local notation "q" => (p : ℕ)
local notation "I" => integralPresheaf S Γ
local notation "W" => wittSheaf q (tiltedSheaf S Γ q)

variable {B : Type} [CommRing B] [Fact ¬IsUnit (p.val : B)]

/-- Passage from the completed presheaf to the Witt sheaf commutes with
pullback, independently of any acyclicity assertion. -/
private theorem evaluatePull (e : ModP B q ≃+* ModP ((I).obj X) q)
    (r : X ⟶ Y) {B' : Type} [CommRing B'] [Fact ¬IsUnit (p.val : B')]
    (e' : ModP B' q ≃+* ModP ((I).obj Y) q) (f : B →+* B')
    (hf : ∀ z, e' (ModP.map q f z) = ModP.map q ((I).map r).hom (e z))
    (x : WittVector q (PreTilt B q)) :
    ((W).obj.map r).hom (@wittEvaluation _ _ _ S p hp Γ X B _ _ e x) =
      @wittEvaluation _ _ _ S p hp Γ Y B' _ _ e' (WittVector.map (PreTilt.map q f) x) := by
  rw [@wittEvaluation_eq _ _ _ S p hp Γ X B _ _ e, @wittEvaluation_eq _ _ _ S p hp Γ Y B' _ _ e']
  change WittVector.map (((tiltedSheaf S Γ q).obj.map r).hom) _ = _
  apply WittVector.ext
  intro i
  exact @tiltEvaluation_natural _ _ _ S p hp Γ X B _ _ e Y r B' _ _ e' f hf (x.coeff i)

private theorem evaluateBijective (e : ModP B q ≃+* ModP ((I).obj X) q)
    (h : Function.Bijective (@tiltEvaluation _ _ _ S p hp Γ X B _ _ e)) :
    Function.Bijective (@wittEvaluation _ _ _ S p hp Γ X B _ _ e) := by
  rw [@wittEvaluation_eq _ _ _ S p hp Γ X B _ _ e]
  exact ⟨WittVector.map_injective _ h.1, WittVector.map_surjective _ h.2⟩

end Naturality

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "B" => Completed c b U

local instance evaluationPowerLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => frameFibrePowers c F k

local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

attribute [local instance] frameNerve_nonunit

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "W" => WittVector q (PreTilt B q)

local instance weakEvaluation : TopologicalSpace W := weakTopology c b U
local instance ringEvaluation : IsTopologicalRing W := topologicalWitt c b U

variable {k l : ℕ}

local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)

/-- The comparison from continuous cochains to sections of the ordinary
Witt sheaf, without claiming that sheafification is harmless. -/
def frameEvaluation (k : ℕ) : C(H k, W) →+* (WSh).obj.obj (op (Z k).Z) :=
  (@wittEvaluation _ _ _ S p hp Γ (op (Z k).Z) (Cₖ k : CommRingCat) _
    (frameNerve_nonunit c E F k) (completionMod q (Dₖ k : CommRingCat))).comp
    (frameNerveWitt c E F k).symm.toRingHom

/-- Evaluation in terms of the fixed-frame Witt equivalence. -/
theorem frameEvaluation_eq (k : ℕ) (x : C(H k, W)) :
    frameEvaluation c E F k x =
      @wittEvaluation _ _ _ S p hp Γ (op (Z k).Z) (Cₖ k : CommRingCat) _
        (frameNerve_nonunit c E F k) (completionMod q (Dₖ k : CommRingCat))
        ((frameNerveWitt c E F k).symm x) := by rfl

local notation "ev" k:max => @wittEvaluation _ _ _ S p hp Γ (op (PowerPresentation.Z (Z k))) (Cₖ k : CommRingCat) _
  (frameNerve_nonunit c E F k) (completionMod q (Dₖ k : CommRingCat))

private theorem evaluation_select (σ : Fin (k+1) → Fin (l+1)) (x : Tₖ k) :
    (ev l) (frameWittSelect c E F σ x) =
      ((WSh).obj.map ((Z k).select (Z l) σ).op).hom ((ev k) x) :=
  (@evaluatePull _ _ _ S p hp Γ (op (Z k).Z) (op (Z l).Z) (Cₖ k : CommRingCat) _
    (frameNerve_nonunit c E F k) (completionMod q (Dₖ k : CommRingCat))
    ((Z k).select (Z l) σ).op (Cₖ l : CommRingCat) _ (frameNerve_nonunit c E F l)
    (completionMod q (Dₖ l : CommRingCat))
    ((completeRing q).map ((I).map ((Z k).select (Z l) σ).op)).hom
    (completionMod_natural q _) x).symm

/-- Paper: BMS §9, Proposition 9.14, pp. 77–78. The continuous differential
maps to the actual alternating Čech differential of the Witt sheaf. -/
theorem frameEvaluation_d (k : ℕ) (x : C(H k, W)) :
    frameEvaluation c E F (k+1) (show C(H (k+1), W) from
      ((continuousCochains c b U).d k (k+1)).hom x) =
      ((WSh).obj.map ((Z k).select (Z (k+1)) Fin.succ).op).hom (frameEvaluation c E F k x) +
      ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) •
        ((WSh).obj.map ((Z k).select (Z (k+1)) j.succ.succAbove).op).hom
          (frameEvaluation c E F k x) := by
  obtain ⟨y,rfl⟩ := (frameNerveWitt c E F k).surjective x
  have h : (frameNerveWitt c E F (k+1)).symm
      (((continuousCochains c b U).d k (k+1)).hom (frameNerveWitt c E F k y)) =
        frameCechBoundary c E F k y := by
    apply (frameNerveWitt c E F (k+1)).symm_apply_eq.mpr
    exact ContinuousMap.ext fun g => (frameCechBoundary_apply c E F k y g).symm
  have h₀ : frameEvaluation c E F k (frameNerveWitt c E F k y) = (ev k) y :=
    congrArg (ev k) ((frameNerveWitt c E F k).symm_apply_apply y)
  refine (congrArg (ev (k+1)) h).trans ?_
  rw [h₀]
  simp only [frameCechBoundary, map_add, map_sum, map_zsmul, evaluation_select]

/-- Only bijectivity uses the evaluation clause of tilted acyclicity. -/
theorem frameEvaluation_bijective_of_acyclicity
    (h : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E)) (k : ℕ) :
    Function.Bijective (frameEvaluation c E F k) := by
  have he := h.evaluation (Z k).Z (frameFibrePowers_admissible c E F k)
    (frameNerve_nonunit c E F k).out
  exact (@evaluateBijective _ _ _ S p hp Γ (op (Z k).Z) (Cₖ k : CommRingCat) _
    (frameNerve_nonunit c E F k) (completionMod q (Dₖ k : CommRingCat)) he).comp
    (frameNerveWitt c E F k).symm.bijective

section Cech

open AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow ConstantsAssembly
open scoped Simplicial

local notation "R" => (ULift (Ainf c) : Type 1)
local notation "a" => affineGenericScalars c E
local notation "M" => analyticPeriodModule c a hn
local notation "L" => largeMod (Ainf c)
local notation "V" => continuousCochains c b U
local notation "β" => wittBase S Γ c (analyticScalars c a hn)

/-- Compatibility with constants on the fixed frame. This is a condition on
the chosen geometric scalar map before applying any derived functor. -/
@[expose] def PreservesConstants : Prop :=
  ∀ (k : ℕ) (r : Ainf c), frameEvaluation c E F k
      (ContinuousMap.const _ (towerScalars c b U r)) =
    ((β).app (op (Z k).Z)).hom (ULift.up r)

/-- It suffices to check the scalar identification at the single tower.
The last face pulls constant functions back to constant functions. -/
theorem preservesConstants_of_zero (h : ∀ r : Ainf c, frameEvaluation c E F 0
    (ContinuousMap.const _ (towerScalars c b U r)) =
      ((β).app (op (Z 0).Z)).hom (ULift.up r)) : PreservesConstants c E F := by
  intro k r
  induction k with
  | zero => exact h r
  | succ k ih =>
    let j : Fin (k+1) := Fin.last k
    let y := (frameNerveWitt c E F k).symm (ContinuousMap.const _ (towerScalars c b U r))
    have e : (frameNerveWitt c E F (k+1)).symm (ContinuousMap.const _ (towerScalars c b U r)) =
        frameWittSelect c E F j.succ.succAbove y := by
      apply (frameNerveWitt c E F (k+1)).symm_apply_eq.mpr
      apply ContinuousMap.ext
      intro g
      rw [frameNerveWitt_later]
      dsimp only [y]
      rw [RingEquiv.apply_symm_apply]
      rfl
    let f := ((Z k).select (Z (k+1)) j.succ.succAbove).op
    refine (congrArg (ev (k+1)) e).trans ((evaluation_select c E F _ y).trans ?_)
    refine (congrArg ((WSh).obj.map f).hom ih).trans ?_
    exact (ConcreteCategory.congr_hom ((β).naturality f) (ULift.up r)).symm

/-- The alternating Čech complex of the underived analytic period module. -/
@[expose] def frameWittCech : CochainComplex (ModuleCat.{1} R) ℕ :=
  (alternatingCofaceMapComplex _).obj ((frameNerve c F).rightOp ⋙ (M).obj)

private def bundleLinear {A : Type 1} [CommRing A] (D E : ModuleCat.{1} A) (f : D → E)
    (ha : ∀ x y, f (x+y) = f x + f y) (hs : ∀ (r : A) x, f (r • x) = r • f x) : D ⟶ E :=
  ModuleCat.ofHom (show D →ₗ[A] E from { toFun := f, map_add' := ha, map_smul' := hs })

private def evaluationLinear (h : PreservesConstants c E F) (k : ℕ) :
    (L).obj ((V).X k) ⟶ (M).obj.obj (op (Z k).Z) :=
  bundleLinear (A := R) ((L).obj ((V).X k)) ((M).obj.obj (op (Z k).Z))
    (fun x => frameEvaluation c E F k (ULift.down x))
    (fun x y => map_add (frameEvaluation c E F k) (ULift.down x) (ULift.down y))
    (fun r x => by
      change frameEvaluation c E F k
        (ContinuousMap.const _ (towerScalars c b U r.down) * (ULift.down x : C(H k, W))) =
        ((β).app (op (Z k).Z)).hom r * frameEvaluation c E F k (ULift.down x)
      erw [map_mul, h k])

private theorem alt_d {A : Type 1} [CommRing A]
    (Y : CosimplicialObject (ModuleCat.{1} A)) (n : ℕ) (x : Y.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj Y).d n (n+1)).hom x =
      (Y.δ 0).hom x + ∑ i : Fin (n+1), (-1 : ℤ) ^ (i.val+1) • (Y.δ i.succ).hom x := by
  simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  erw [LinearMap.sum_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
  rfl

private theorem evaluationLinear_comm (h : PreservesConstants c E F) (k : ℕ) :
    (L).map ((V).d k (k+1)) ≫ evaluationLinear c E F h (k+1) =
      evaluationLinear c E F h k ≫ (frameWittCech c E F).d k (k+1) := by
  apply ConcreteCategory.hom_ext
  intro x
  exact (frameEvaluation_d c E F k (ULift.down x)).trans
    (alt_d ((frameNerve c F).rightOp ⋙ (M).obj) k
      (frameEvaluation c E F k (ULift.down x))).symm

/-- On the specified scalar identification, evaluation defines a chain map
over the lifted period ring. The construction is independent of BMS 5.5. -/
def toFrameWittCech (h : PreservesConstants c E F) :
    ((L).mapHomologicalComplex (ComplexShape.up ℕ)).obj V ⟶ frameWittCech c E F where
  f := evaluationLinear c E F h
  comm' := by
    rintro i _ rfl
    exact (evaluationLinear_comm c E F h i).symm

/-- The coordinate map of the chain comparison. -/
theorem toFrameWittCech_apply (h : PreservesConstants c E F) (k : ℕ) (x : (V).X k) :
    ((toFrameWittCech c E F h).f k).hom (ULift.up x) =
      frameEvaluation c E F k x := by rfl

/-- The scalar identity is necessary for *any* linear chain map with the
specified pointwise formula, as witnessed by the constant function one. -/
theorem preservesConstants_iff :
    PreservesConstants c E F ↔
      ∃ g : ((L).mapHomologicalComplex (ComplexShape.up ℕ)).obj V ⟶ frameWittCech c E F,
        ∀ (k : ℕ) (x : (V).X k), (g.f k).hom (ULift.up x) = frameEvaluation c E F k x := by
  constructor
  · exact fun h => ⟨_, toFrameWittCech_apply c E F h⟩
  rintro ⟨g,hg⟩ k r
  let z : (V).X k := (1 : C(H k, W))
  have h := (g.f k).hom.map_smul (ULift.up.{1} r) (ULift.up z)
  have hh : frameEvaluation c E F k
      (ContinuousMap.const _ (towerScalars c b U r) * (1 : C(H k, W))) =
      ((β).app (op (Z k).Z)).hom (ULift.up r) * frameEvaluation c E F k (1 : C(H k, W)) := by
    exact (hg k _).symm.trans (h.trans (congrArg (fun t : (WSh).obj.obj (op (Z k).Z) =>
      ((β).app (op (Z k).Z)).hom (ULift.up r) * t) (hg k z)))
  rw [mul_one, map_one, mul_one] at hh
  exact hh

/-- Compatibility with the sheaf truncations defining the finite Witt tower. -/
theorem toFrameWittCech_truncate (h : PreservesConstants c E F) (k n : ℕ) (x : (V).X k) :
    ((truncateSheaf q (analyticTilted hn q) (tiltedConstants c a hn) β n).hom.app
        (op (Z k).Z)).hom (((toFrameWittCech c E F h).f k).hom (ULift.up x)) =
      WittVector.truncate n (frameEvaluation c E F k x :
        WittVector q ((analyticTilted hn q).obj.obj (op (Z k).Z))) := by rfl

/-- Acyclicity identifies the two underived Čech complexes degree by degree. -/
theorem toFrameWittCech_isIso_of_acyclicity (h : PreservesConstants c E F)
    (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E)) :
    IsIso (toFrameWittCech c E F h) := by
  have hi (k : ℕ) : IsIso ((toFrameWittCech c E F h).f k) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (frameEvaluation_bijective_of_acyclicity c E F ha k).comp
      (Equiv.ulift (α := (V).X k)).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Čech cochains of a sheaf on the fixed nerve, functorially in its coefficients. -/
@[expose] def frameCechFunctor :
    Sheaf (ProEtaleSite S) (ModuleCat.{1} R) ⥤ CochainComplex (ModuleCat.{1} R) ℕ :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj
    (frameNerve c F).rightOp ⋙ alternatingCofaceMapComplex _

local notation "T" => analyticTilted hn q
local notation "A₀" => tiltedConstants c a hn

/-- The maps with coefficients in the finite Witt sheaves commute with
all transitions in the inverse system, at the level of complexes. -/
def toFrameTruncations (h : PreservesConstants c E F) :
    (Functor.const ℕᵒᵖ).obj (((L).mapHomologicalComplex (ComplexShape.up ℕ)).obj V) ⟶
      periodTower S q T A₀ β ⋙ frameCechFunctor c E F :=
  (Functor.const ℕᵒᵖ).map (toFrameWittCech c E F h) ≫
    (Functor.constComp ℕᵒᵖ M (frameCechFunctor c E F)).inv ≫
    Functor.whiskerRight (truncateTower S q T A₀ β) (frameCechFunctor c E F)

/-- The component of the tower comparison is ordinary Witt truncation of
the uncompleted sheaf evaluation. -/
theorem toFrameTruncations_apply (h : PreservesConstants c E F) (k n : ℕ) (x : (V).X k) :
    (((toFrameTruncations c E F h).app (op n)).f k).hom (ULift.up x) =
      WittVector.truncate n (frameEvaluation c E F k x :
        WittVector q ((T).obj.obj (op (Z k).Z))) :=
  toFrameWittCech_truncate c E F h k n x

section Derived

open DerivedCategory HomologicalComplex ComplexShape
attribute [local instance] HasDerivedCategory.standard

local notation "D" => smoothModel c E

private def liftFrame (A : Type) [CommRing A] (K : CochainComplex (ModuleCat.{0} A) ℕ) :
    (ModuleCat.uliftFunctor.{1,0} A).mapDerivedCategory.obj (Q.obj (K.extend embeddingUpNat)) ≅
    (ModuleCat.restrictScalars.{1} (largeUp A)).mapDerivedCategory.obj
      (Q.obj ((((largeMod A).mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat)) :=
  (Functor.mapDerivedCategoryCompIso (largeMod A)
    (ModuleCat.restrictScalars.{1} (largeUp A))).symm.app _ ≪≫
  (ModuleCat.restrictScalars.{1} (largeUp A)).mapDerivedCategory.mapIso
    ((largeMod A).mapDerivedCategoryFactors.app (K.extend embeddingUpNat) ≪≫
      Q.mapIso (mapHomologicalComplexExtendIso (largeMod A) K embeddingUpNat).symm)

/-- Paper: BMS Proposition 9.14, pp. 77–78. The map from the ordinary Witt
Čech complex to pro-étale sections on the smooth model. Neither the
augmentation, completion nor transport requires tilted acyclicity. -/
def frameWittCechToModel :
    (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.obj
        (Q.obj ((frameWittCech c E F).extend embeddingUpNat)) ⟶
      formalProEtaleSections c D :=
  (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
    (frameCechToSections c E F R M ≫ completeToModel c E)

/-- The full fixed-frame comparison before décalage, conditional on the
scalar identification for the given frame. -/
def fixedFrameCechArrowOfConstants (h : PreservesConstants c E F) :
    frameCochains c E F ⟶ formalProEtaleSections c D :=
  (liftFrame _ V).hom ≫
    (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
      (Q.map (extendMap (toFrameWittCech c E F h) embeddingUpNat)) ≫
    frameWittCechToModel c E F

/-- Paper: BMS Theorem 9.4(iii), p. 70. Apply the two fixed-frame legs to
the comparison obtained from the specified scalar identification. -/
def fixedFrameToFormalOfConstants (h : PreservesConstants c E F) :
    frameDecalage c E F ⟶ formalSections c D :=
  fixedFrameToFormalSections c E F (fixedFrameCechArrowOfConstants c E F h)

end Derived

end Cech

section Literature

/-- Paper: BMS Lemma 5.5, p. 46. Evaluation identifies continuous Witt
cochains with ordinary sheaf sections at each vertex degree. -/
theorem frameEvaluation_bijective (k : ℕ) : Function.Bijective (frameEvaluation c E F k) :=
  frameEvaluation_bijective_of_acyclicity c E F
    (bms_5_5_tilted_acyclicity c hn (affineGenericBase c E)) k

/-- Paper: BMS Lemma 5.5, p. 46. All nonunits of the tilted valuation ring
annihilate the higher object cohomology of the tilted sheaf on each power. -/
theorem frameFibrePowers_higher (k i : ℕ) (hi : 0 < i)
    (r : PreTilt 𝒪[c.C] q) (hr : ¬IsUnit r) :
    (objectCohomology (ProEtale.analyticTopology X hn) (Z k).Z i).map
      (scalarAction (F := analyticTilted hn q)
        (analyticTiltScalars c (geometricScalars c (affineGenericBase c E)) hn) r) = 0 :=
  (bms_5_5_tilted_acyclicity c hn (affineGenericBase c E)).higher (Z k).Z
    (frameFibrePowers_admissible c E F k) i hi r hr

end Literature

section Comparison

open DerivedCategory HomologicalComplex ComplexShape Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

local notation "D" => smoothModel c E
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

private theorem removeIso {C T : Type*} [Category* C] [Category* T]
    (Φ : C ⥤ T) {A B₁ B₂ B₃ : C} (i : A ≅ B₁) (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃) (hf : IsIso f) :
    IsIso (Φ.map (i.hom ≫ f ≫ g)) ↔ IsIso (Φ.map g) := by
  rw [Functor.map_comp, isIso_comp_left_iff, Functor.map_comp, isIso_comp_left_iff]

/-- Remove the continuous-cochain presentation from the first leg.
After identification on each power the remaining map is defined on the
ordinary Witt Čech complex and no longer refers to the scalar hypothesis. -/
theorem legOne_iff_of_acyclicity (h : PreservesConstants c E F)
    (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E)) :
    IsIso ((η).map (fixedFrameCechArrowOfConstants c E F h)) ↔
      IsIso ((η).map (frameWittCechToModel c E F)) := by
  have hi := toFrameWittCech_isIso_of_acyclicity c E F h ha
  have he : IsIso (extendMap (toFrameWittCech c E F h) embeddingUpNat) :=
    @Functor.map_isIso _ _ _ _ _ _ (embeddingUpNat.extendFunctor _) _ hi
  let Ψ := ModuleCat.restrictScalars.{1} (largeUp (Ainf c))
  let Φ := Q ⋙ Ψ.mapDerivedCategory
  exact removeIso η (liftFrame (Ainf c) (continuousCochains c b U))
    (Φ.map (extendMap (toFrameWittCech c E F h) embeddingUpNat))
    (frameWittCechToModel c E F) (@Functor.map_isIso _ _ _ _ _ _ Φ _ he)

/-- Paper: BMS Proposition 9.14. Under the scalar identification, Leg 1 is
equivalent to the comparison for the ordinary Witt Čech complex. -/
theorem frameToProEtale_isIso_iff (h : PreservesConstants c E F) :
    IsIso (frameToProEtale c E F (fixedFrameCechArrowOfConstants c E F h)) ↔
      IsIso ((η).map (frameWittCechToModel c E F)) :=
  (isIso_comp_left_iff (GlobalComparison.frameDecalageIso c E F).hom _).trans
    (legOne_iff_of_acyclicity c E F h (bms_5_5_tilted_acyclicity c hn (affineGenericBase c E)))

/-- Paper: BMS Theorem 9.4(iii). The literature input for the final
sheafification step is confined to this reduction of the integral composite. -/
theorem fixedFrameToFormalOfConstants_isIso_iff (h : PreservesConstants c E F) :
    IsIso (fixedFrameToFormalOfConstants c E F h) ↔
      IsIso ((η).map (frameWittCechToModel c E F)) := by
  have := bms_9_4_iii_proEtale_to_formalSections c E F
  exact (isIso_comp_right_iff (frameToProEtale c E F (fixedFrameCechArrowOfConstants c E F h))
    (proEtaleToFormalSections c D)).trans (frameToProEtale_isIso_iff c E F h)

end Comparison

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
