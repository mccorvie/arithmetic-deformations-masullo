module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Sheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Cech_Imports

/-!
# The enlarged Čech complex and the comparison with formal pro-étale sections

Paper: Complete I.3.5.3.1, p. 102 and BMS Proposition 9.14, pp. 77–78.
Use the actual finite list of period units throughout.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PeriodCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison FixedCech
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
theorem evaluatePull (e : ModP B q ≃+* ModP ((I).obj X) q)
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

end Naturality

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U

local instance evaluationPowerLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k

local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

attribute [local instance] periodNerve_nonunit

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "W" => WittVector q (PreTilt B q)

local instance weakEvaluation : TopologicalSpace W := weakTopology c b U
local instance ringEvaluation : IsTopologicalRing W := topologicalWitt c b U

variable {k l : ℕ}

local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)

local notation "ev" k:max => @wittEvaluation _ _ _ S p hp Γ (op (PowerPresentation.Z (Z k))) (Cₖ k : CommRingCat) _
  (periodNerve_nonunit c F s k) (completionMod q (Dₖ k : CommRingCat))

private theorem evaluation_select (σ : Fin (k+1) → Fin (l+1)) (x : Tₖ k) :
    (ev l) (periodWittSelect c F s σ x) =
      ((WSh).obj.map ((Z k).select (Z l) σ).op).hom ((ev k) x) := by
  rw [periodWittSelect_eq]
  exact (@evaluatePull _ _ _ S p hp Γ (op (Z k).Z) (op (Z l).Z) (Cₖ k : CommRingCat) _
    (periodNerve_nonunit c F s k) (completionMod q (Dₖ k : CommRingCat))
    ((Z k).select (Z l) σ).op (Cₖ l : CommRingCat) _ (periodNerve_nonunit c F s l)
    (completionMod q (Dₖ l : CommRingCat))
    ((completeRing q).map ((I).map ((Z k).select (Z l) σ).op)).hom
    (completionMod_natural q _) x).symm

/-- Paper: BMS §9, Proposition 9.14, pp. 77–78. The continuous differential
maps to the actual alternating Čech differential of the Witt sheaf. -/
theorem cochainEvaluation_d (k : ℕ) (x : C(H k, W)) :
    cochainEvaluation c F s (k+1) (show C(H (k+1), W) from
      ((continuousCochains c b U).d k (k+1)).hom x) =
      ((WSh).obj.map ((Z k).select (Z (k+1)) Fin.succ).op).hom (cochainEvaluation c F s k x) +
      ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) •
        ((WSh).obj.map ((Z k).select (Z (k+1)) j.succ.succAbove).op).hom
          (cochainEvaluation c F s k x) := by
  obtain ⟨y,rfl⟩ := (periodNerveWitt c F s k).surjective x
  have h : (periodNerveWitt c F s (k+1)).symm
      (((continuousCochains c b U).d k (k+1)).hom (periodNerveWitt c F s k y)) =
        periodCechBoundary c F s k y := by
    apply (periodNerveWitt c F s (k+1)).symm_apply_eq.mpr
    exact ContinuousMap.ext fun g => (periodCechBoundary_apply c F s k y g).symm
  have h₀ : cochainEvaluation c F s k (periodNerveWitt c F s k y) = (ev k) y := by
    rw [cochainEvaluation_eq]
    exact congrArg (ev k) ((periodNerveWitt c F s k).symm_apply_apply y)
  rw [cochainEvaluation_eq c F s (k+1)]
  refine (congrArg (ev (k+1)) h).trans ?_
  rw [h₀]
  simp only [periodCechBoundary_eq, map_add, map_sum, map_zsmul, evaluation_select]

section Cech

open AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow ConstantsAssembly
open scoped Simplicial

local notation "R" => (ULift (Ainf c) : Type 1)
local notation "a" => affineGenericScalars c E
local notation "M" => analyticPeriodModule c a hn
local notation "L" => largeMod (Ainf c)
local notation "V" => continuousCochains c b U
local notation "β" => wittBase S Γ c (analyticScalars c a hn)

/-- Compatibility with constants on the enlarged cover. This is a condition on
the chosen geometric scalar map before applying any derived functor. -/
@[expose] def PreservesConstants : Prop :=
  ∀ (k : ℕ) (r : Ainf c), cochainEvaluation c F s k
      (ContinuousMap.const _ (towerScalars c b U r)) =
    ((β).app (op (Z k).Z)).hom (ULift.up r)

/-- The alternating Čech complex of the underived analytic period module. -/
@[expose] def wittCech : CochainComplex (ModuleCat.{1} R) ℕ :=
  (alternatingCofaceMapComplex _).obj (TiltedCech.periodDiagram c F s ⋙ (M).obj)

private def bundleLinear {A : Type 1} [CommRing A] (D E : ModuleCat.{1} A) (f : D → E)
    (ha : ∀ x y, f (x+y) = f x + f y) (hs : ∀ (r : A) x, f (r • x) = r • f x) : D ⟶ E :=
  ModuleCat.ofHom (show D →ₗ[A] E from { toFun := f, map_add' := ha, map_smul' := hs })

private def evaluationLinear (h : PreservesConstants c F s) (k : ℕ) :
    (L).obj ((V).X k) ⟶ (M).obj.obj (op (Z k).Z) :=
  bundleLinear (A := R) ((L).obj ((V).X k)) ((M).obj.obj (op (Z k).Z))
    (fun x => cochainEvaluation c F s k (ULift.down x))
    (fun x y => map_add (cochainEvaluation c F s k) (ULift.down x) (ULift.down y))
    (fun r x => by
      change cochainEvaluation c F s k
        (ContinuousMap.const _ (towerScalars c b U r.down) * (ULift.down x : C(H k, W))) =
        ((β).app (op (Z k).Z)).hom r * cochainEvaluation c F s k (ULift.down x)
      erw [map_mul, h k])

private theorem alt_d {A : Type 1} [CommRing A]
    (Y : CosimplicialObject (ModuleCat.{1} A)) (n : ℕ) (x : Y.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj Y).d n (n+1)).hom x =
      (Y.δ 0).hom x + ∑ i : Fin (n+1), (-1 : ℤ) ^ (i.val+1) • (Y.δ i.succ).hom x := by
  simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  erw [LinearMap.sum_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
  rfl

private theorem evaluationLinear_comm (h : PreservesConstants c F s) (k : ℕ) :
    (L).map ((V).d k (k+1)) ≫ evaluationLinear c F s h (k+1) =
      evaluationLinear c F s h k ≫ (wittCech c F s).d k (k+1) := by
  apply ConcreteCategory.hom_ext
  intro x
  exact (cochainEvaluation_d c F s k (ULift.down x)).trans
    (alt_d (TiltedCech.periodDiagram c F s ⋙ (M).obj) k
      (cochainEvaluation c F s k (ULift.down x))).symm

/-- On the specified scalar identification, evaluation defines a chain map
over the lifted period ring. The construction is independent of BMS 5.5. -/
def toWittCech (h : PreservesConstants c F s) :
    ((L).mapHomologicalComplex (ComplexShape.up ℕ)).obj V ⟶ wittCech c F s where
  f := evaluationLinear c F s h
  comm' := by
    rintro i _ rfl
    exact (evaluationLinear_comm c F s h i).symm

/-- The coordinate map of the chain comparison. -/
theorem toWittCech_apply (h : PreservesConstants c F s) (k : ℕ) (x : (V).X k) :
    ((toWittCech c F s h).f k).hom (ULift.up x) =
      cochainEvaluation c F s k x := by rfl

section Derived

open DerivedCategory HomologicalComplex ComplexShape
attribute [local instance] HasDerivedCategory.standard

local notation "D" => smoothModel c E

/-- Scalar and universe identification used in the enlarged Čech arrow. -/
@[expose] def liftCochains (A : Type) [CommRing A] (K : CochainComplex (ModuleCat.{0} A) ℕ) :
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
def wittCechToModel :
    (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.obj
        (Q.obj ((wittCech c F s).extend embeddingUpNat)) ⟶
      formalProEtaleSections c D :=
  (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
    (cechToSections c F s R M ≫ completeToModel c E)

/-- The full enlarged comparison before décalage, conditional on the
scalar identification for the given frame. -/
def periodCechToModelOfConstants (h : PreservesConstants c F s) :
    (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).obj V ⟶ formalProEtaleSections c D :=
  (liftCochains _ V).hom ≫
    (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
      (Q.map (extendMap (toWittCech c F s h) embeddingUpNat)) ≫
    wittCechToModel c F s

theorem liftCochains_natural (A : Type) [CommRing A]
    {K K' : CochainComplex (ModuleCat.{0} A) ℕ} (g : K ⟶ K') :
    (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex A).map g ≫
        (liftCochains A K').hom =
      (liftCochains A K).hom ≫ (ModuleCat.restrictScalars.{1} (largeUp A)).mapDerivedCategory.map
        (Q.map (extendMap (((largeMod A).mapHomologicalComplex (.up ℕ)).map g) embeddingUpNat)) := by
  let RMod := (ModuleCat.restrictScalars.{1} (largeUp A)).mapDerivedCategory
  let emb := embeddingUpNat
  let eC := Functor.mapDerivedCategoryCompIso (largeMod A) (ModuleCat.restrictScalars.{1} (largeUp A))
  have hA : (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex A).map g ≫
      eC.inv.app (Q.obj (K'.extend emb)) =
      eC.inv.app (Q.obj (K.extend emb)) ≫
        RMod.map ((largeMod A).mapDerivedCategory.map (Q.map (extendMap g emb))) :=
    eC.inv.naturality (Q.map (extendMap g emb))
  have hB : (largeMod A).mapDerivedCategory.map (Q.map (extendMap g emb)) ≫
      (largeMod A).mapDerivedCategoryFactors.hom.app (K'.extend emb) =
      (largeMod A).mapDerivedCategoryFactors.hom.app (K.extend emb) ≫
        Q.map (((largeMod A).mapHomologicalComplex (.up ℤ)).map (extendMap g emb)) :=
    (largeMod A).mapDerivedCategoryFactors.hom.naturality (extendMap g emb)
  have hC : ((largeMod A).mapHomologicalComplex (.up ℤ)).map (extendMap g emb) ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (largeMod A) K' emb).inv =
      (HomologicalComplex.mapHomologicalComplexExtendIso (largeMod A) K emb).inv ≫
        extendMap (((largeMod A).mapHomologicalComplex (.up ℕ)).map g) emb :=
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality (largeMod A) K g emb
  change _ ≫ (eC.inv.app (Q.obj (K'.extend emb)) ≫
      RMod.map ((largeMod A).mapDerivedCategoryFactors.hom.app (K'.extend emb) ≫
        Q.map (HomologicalComplex.mapHomologicalComplexExtendIso (largeMod A) K' emb).inv)) =
    (eC.inv.app (Q.obj (K.extend emb)) ≫
      RMod.map ((largeMod A).mapDerivedCategoryFactors.hom.app (K.extend emb) ≫
        Q.map (HomologicalComplex.mapHomologicalComplexExtendIso (largeMod A) K emb).inv)) ≫ _
  erw [← Category.assoc, hA]
  rw [Category.assoc, ← RMod.map_comp, ← Category.assoc ((largeMod A).mapDerivedCategory.map _),
    hB, Category.assoc, ← Q.map_comp, hC, Q.map_comp]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- Factor the enlarged comparison before taking the cohomology of the model. -/
theorem periodCechToModelOfConstants_eq (h : PreservesConstants c F s) :
    periodCechToModelOfConstants c F s h =
      (liftCochains _ V).hom ≫
        (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
          (Q.map (extendMap (toWittCech c F s h) embeddingUpNat)) ≫
        wittCechToModel c F s := (rfl)

/-- Defining factorization of `wittCechToModel`. -/
theorem wittCechToModel_eq :
    wittCechToModel c F s =
      (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
        (cechToSections c F s R M ≫ completeToModel c E) := by
  rfl

/-- Naturality of `periodCechToModelOfConstants` on chain maps out of a degree-0 complex,
with the source comparison an isomorphism. -/
theorem periodCechToModelOfConstants_comp_single_iso (h : PreservesConstants c F s)
    (T : ModuleCat.{0} (Ainf c)) (T' : ModuleCat.{1} R) (e : (L).obj T ≅ T')
    (f : (CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T ⟶ V)
    (α : (CochainComplex.single₀ (ModuleCat.{1} R)).obj T' ⟶ wittCech c F s)
    (hα : ∀ x : T, (α.f 0).hom (e.hom.hom (ULift.up x)) = cochainEvaluation c F s 0 ((f.f 0).hom x)) :
    ∃ src : (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).obj
        ((CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T) ≅
        (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{1} R) 0).obj T'),
      (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).map f ≫
          periodCechToModelOfConstants c F s h =
        src.hom ≫
          (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
            ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).hom.app T' ≫
              Q.map ((HomologicalComplex.extendSingleIso embeddingUpNat T' 0 0 rfl).inv ≫
                extendMap α embeddingUpNat)) ≫
          wittCechToModel c F s := by
  let RMod := (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory
  let K₀ := (CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T
  let emb := embeddingUpNat
  let g₀ : ((L).mapHomologicalComplex (.up ℕ)).obj K₀ ⟶
      (CochainComplex.single₀ (ModuleCat.{1} R)).obj T' :=
    (HomologicalComplex.singleMapHomologicalComplex (L) (.up ℕ) 0).hom.app T ≫
      (CochainComplex.single₀ (ModuleCat.{1} R)).map e.hom
  let src : (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).obj K₀ ⟶
      RMod.obj ((DerivedCategory.singleFunctor (ModuleCat.{1} R) 0).obj T') :=
    (liftCochains (Ainf c) K₀).hom ≫
      RMod.map (Q.map (extendMap g₀ emb ≫ (HomologicalComplex.extendSingleIso emb T' 0 0 rfl).hom) ≫
        (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).inv.app T')
  let gIso : ((L).mapHomologicalComplex (.up ℕ)).obj K₀ ≅
      (CochainComplex.single₀ (ModuleCat.{1} R)).obj T' :=
    (HomologicalComplex.singleMapHomologicalComplex (L) (.up ℕ) 0).app T ≪≫
      (CochainComplex.single₀ (ModuleCat.{1} R)).mapIso e
  let srcIso : (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).obj K₀ ≅
      RMod.obj ((DerivedCategory.singleFunctor (ModuleCat.{1} R) 0).obj T') :=
    liftCochains (Ainf c) K₀ ≪≫
      RMod.mapIso (Q.mapIso ((emb.extendFunctor _).mapIso gIso ≪≫
          HomologicalComplex.extendSingleIso emb T' 0 0 rfl) ≪≫
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).app T').symm)
  have hsrc : srcIso.hom = src := rfl
  refine ⟨srcIso, ?_⟩
  rw [hsrc]
  have hliftNat : (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).map f ≫
      (liftCochains (Ainf c) V).hom =
      (liftCochains (Ainf c) K₀).hom ≫
        RMod.map (Q.map (extendMap (((L).mapHomologicalComplex (.up ℕ)).map f) emb)) :=
    liftCochains_natural (Ainf c) f
  have hchain : ((L).mapHomologicalComplex (.up ℕ)).map f ≫ toWittCech c F s h = g₀ ≫ α := by
    apply (cancel_epi ((HomologicalComplex.singleMapHomologicalComplex (L) (.up ℕ) 0).inv.app T)).mp
    erw [← Category.assoc, ← Category.assoc]
    dsimp only [g₀]
    erw [Iso.inv_hom_id_app_assoc]
    apply HomologicalComplex.from_single_hom_ext
    apply ConcreteCategory.hom_ext
    rintro ⟨x⟩
    refine Eq.trans ?_ ((hα x).symm.trans ?_)
    · rfl
    · rfl
  dsimp only [periodCechToModelOfConstants, src]
  change (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).map f ≫
      (liftCochains (Ainf c) V).hom ≫
        RMod.map (Q.map (extendMap (toWittCech c F s h) emb)) ≫ wittCechToModel c F s =
    ((liftCochains (Ainf c) K₀).hom ≫
        RMod.map (Q.map (extendMap g₀ emb ≫ (HomologicalComplex.extendSingleIso emb T' 0 0 rfl).hom) ≫
          (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).inv.app T')) ≫
      RMod.map ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).hom.app T' ≫
        Q.map ((HomologicalComplex.extendSingleIso emb T' 0 0 rfl).inv ≫
          extendMap α emb)) ≫ wittCechToModel c F s
  have key : RMod.map (Q.map (extendMap (((L).mapHomologicalComplex (.up ℕ)).map f) emb)) ≫
      RMod.map (Q.map (extendMap (toWittCech c F s h) emb)) =
    RMod.map (Q.map (extendMap g₀ emb ≫ (HomologicalComplex.extendSingleIso emb T' 0 0 rfl).hom) ≫
        (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).inv.app T') ≫
      RMod.map ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).hom.app T' ≫
        Q.map ((HomologicalComplex.extendSingleIso emb T' 0 0 rfl).inv ≫ extendMap α emb)) := by
    rw [← RMod.map_comp]
    erw [← RMod.map_comp]
    congr 1
    erw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp, ← Q.map_comp]
    congr 1
    erw [Category.assoc, Iso.hom_inv_id_assoc, ← extendMap_comp, ← extendMap_comp, hchain]
  erw [← Category.assoc, ← Category.assoc, hliftNat]
  refine (congrArg (· ≫ wittCechToModel c F s)
    ((Category.assoc _ _ _).trans (congrArg ((liftCochains (Ainf c) K₀).hom ≫ ·) key))).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans
    (Category.assoc _ _ _).symm

/-- Naturality of `periodCechToModelOfConstants` on chain maps out of a degree-0 complex. -/
theorem periodCechToModelOfConstants_comp_single (h : PreservesConstants c F s)
    (T : ModuleCat.{0} (Ainf c)) (T' : ModuleCat.{1} R) (e : (L).obj T ≅ T')
    (f : (CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T ⟶ V)
    (α : (CochainComplex.single₀ (ModuleCat.{1} R)).obj T' ⟶ wittCech c F s)
    (hα : ∀ x : T, (α.f 0).hom (e.hom.hom (ULift.up x)) = cochainEvaluation c F s 0 ((f.f 0).hom x)) :
    ∃ src : (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).obj
        ((CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T) ⟶
        (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{1} R) 0).obj T'),
      (Masullo.Foundations.ChartSite.NormalizedLimit.liftComplex (Ainf c)).map f ≫
          periodCechToModelOfConstants c F s h =
        src ≫
          (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
            ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).hom.app T' ≫
              Q.map ((HomologicalComplex.extendSingleIso embeddingUpNat T' 0 0 rfl).inv ≫
                extendMap α embeddingUpNat)) ≫
          wittCechToModel c F s := by
  obtain ⟨src, hsrc⟩ := periodCechToModelOfConstants_comp_single_iso c F s h T T' e f α hα
  exact ⟨src.hom, hsrc⟩

end Derived

end Cech

end Masullo.Foundations.PrismaticSite.AOmega.PeriodCech
