module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Augmentation_Imports

/-!
# Čech comparison for a period pro-étale cover

Paper: Complete I.3.5.3.1, p. 102, via BMS Proposition 9.14.
The extra vertex is chosen separately over each test object. This argument
uses the indicated powers and does not require products of arbitrary pro-étale objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PeriodCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AnalyticSite
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso AlgebraicTopology
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

section Derived

variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
  [IsGrothendieckAbelian.{1} A] [HasCoproducts.{0} B]
open Stacks.DerivedFunctor

local notation "cc" => ComplexShape.up ℤ

private def injectiveComputation (Γ : A ⥤ B) [Γ.Additive] (I : CochainComplex A ℤ) [I.IsKInjective] :
    DerivedCategory.Q.obj ((Γ.mapHomologicalComplex cc).obj I) ≅
      (totalRightDerived Γ).obj (DerivedCategory.Q.obj I) :=
  ((DerivedCategory.quotientCompQhIso B).app _).symm ≪≫
    (DerivedCategory.Qh.mapIso ((Γ.mapHomotopyCategoryFactors cc).app I)).symm ≪≫
    (@asIso _ _ _ _ _ (isIso_totalRightDerivedUnit_app_of_isKInjective Γ I)) ≪≫
    (totalRightDerived Γ).mapIso ((DerivedCategory.quotientCompQhIso A).app I)

private def totalComparison
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B (.up ℤ) 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    (X : A) (I : CochainComplex A ℤ) [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (ι : (single A (.up ℤ) 0).obj X ⟶ I) [QuasiIso ι] :
    DerivedCategory.Q.obj (F.obj X) ⟶
      (totalRightDerived Γ).obj ((DerivedCategory.singleFunctor A 0).obj X) := by
  let G := F.mapHomologicalComplex (.up ℤ)
  let H := Γ.mapHomologicalComplex (.up ℤ)
  let tot := HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)
  let a := (NatTrans.mapHomologicalComplex ε (.up ℤ)).app I
  have ha : QuasiIso (tot.map a) :=
    quasiIso_total_map a 0
      (fun _ _ h => isZero_single_obj_X _ _ _ _ (ne_of_lt h))
      (fun i h => (Γ ⋙ single B (.up ℤ) 0).map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ _ h => hF _ _ h) (fun i h => F.map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ => hε _ inferInstance)
  let r := @asIso _ _ _ _ (totalSingleRowZeroUnit (H.obj I)) (isIso_totalSingleRowZeroUnit _)
  let c := (shiftFunctorZero (CochainComplex B ℤ) ℤ).symm.app (F.obj X) ≪≫
    @asIso _ _ _ _ (totalSingleColumnUnit (F.obj X) 0) (isIso_totalSingleColumnUnit _ _)
  let e := (singleMapHomologicalComplex F (.up ℤ) 0).app X
  have := CochainComplex.isKInjective_of_injective I 0
  let t := ((DerivedCategory.singleFunctorIsoCompQ A 0).app X ≪≫
    asIso (DerivedCategory.Q.map ι)).symm
  exact DerivedCategory.Q.map ((c ≪≫ tot.mapIso e.symm).hom ≫ tot.map (G.map ι)) ≫
    inv (DerivedCategory.Q.map (tot.map a)) ≫ DerivedCategory.Q.map r.inv ≫
    (injectiveComputation Γ I).hom ≫ (totalRightDerived Γ).map t.hom

private def derivedComparison
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B (.up ℤ) 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) (X : A) :
    DerivedCategory.Q.obj (F.obj X) ⟶
      (totalRightDerived Γ).obj ((DerivedCategory.singleFunctor A 0).obj X) := by
  let K := (CochainComplex.singleFunctor A 0).obj X
  let h := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
  let I := h.choose
  let i := h.choose_spec.choose
  have hi := h.choose_spec.choose_spec.1
  have hi' := h.choose_spec.choose_spec.2.1
  have hI := h.choose_spec.choose_spec.2.2
  exact totalComparison F hF Γ ε hε X I i

end Derived

private def cechSingleExtend (C : Type*) [Category* C] [Abelian C] :
    CochainComplex.single₀ C ⋙ embeddingUpNat.extendFunctor C ≅ single C (.up ℤ) 0 := by
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  refine NatIso.ofComponents (fun X ↦ extendSingleIso embeddingUpNat X 0 0 h) ?_
  intro X Y f
  apply to_single_hom_ext
  change (extendMap ((single C (.up ℕ) 0).map f) embeddingUpNat ≫
    (extendSingleIso embeddingUpNat Y 0 0 h).hom).f 0 =
    ((extendSingleIso embeddingUpNat X 0 0 h).hom ≫ (single C (.up ℤ) 0).map f).f 0
  rw [comp_f, comp_f, extendMap_f _ embeddingUpNat h, extendSingleIso_hom_f,
    extendSingleIso_hom_f, single_map_f_self, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

section Cech

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (D : CosimplicialObject Cᵒᵖ) (R : Type 1) [CommRing R]

/-- Alternating cochains of the given cosimplicial diagram of test objects. -/
@[expose] def cech : Sheaf J (ModuleCat.{1} R) ⥤ CochainComplex (ModuleCat.{1} R) ℕ :=
  sheafToPresheaf J (ModuleCat.{1} R) ⋙ (Functor.whiskeringLeft _ _ _).obj D ⋙ alternatingCofaceMapComplex (ModuleCat.{1} R)

private instance cech_zero : (cech J D R).PreservesZeroMorphisms where
  map_zero _ _ := by apply HomologicalComplex.hom_ext; intro i; rfl

variable [HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R)]

private def augmentation :
    (sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim) ⋙ CochainComplex.single₀ _ ⟶ cech J D R where
  app F := mkHomFromSingle (limit.π F.obj (D.obj ⦋0⦌)) (by
    intro k hk
    obtain rfl : 0 + 1 = k := hk
    have hd : ((cech J D R).obj F).d 0 1 = (D ⋙ F.obj).map (SimplexCategory.δ (0 : Fin 2)) -
        (D ⋙ F.obj).map (SimplexCategory.δ (1 : Fin 2)) := by
      have h := Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (D ⋙ F.obj) 0
      erw [h, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, sub_eq_add_neg]
      rfl
    rw [hd]
    change limit.π F.obj (D.obj ⦋0⦌) ≫
      (F.obj.map (D.map (SimplexCategory.δ (0 : Fin 2))) -
       F.obj.map (D.map (SimplexCategory.δ (1 : Fin 2)))) = 0
    rw [Preadditive.comp_sub, limit.w, limit.w, sub_self])
  naturality {F G} f := by
    apply from_single_hom_ext
    rw [comp_f, comp_f]
    change ((CochainComplex.single₀ _).map (lim.map f.hom)).f 0 ≫ _ = _
    rw [CochainComplex.single₀_map_f_zero]
    erw [mkHomFromSingle_f, mkHomFromSingle_f]
    change lim.map f.hom ≫ 𝟙 _ ≫ limit.π G.obj _ = (𝟙 _ ≫ limit.π F.obj _) ≫ f.hom.app _
    rw [Category.id_comp, Category.id_comp, lim_map, limMap_π]

end Cech

section Powers

variable {C : Type 1} [Category.{0} C] (D : CosimplicialObject Cᵒᵖ) {U : C}
    (π : ∀ n : ℕ, Fin (n+1) → ((D.obj ⦋n⦌).unop ⟶ U))

private def liftVertices (h : ∀ n, IsPower (π n)) (n : ℕ) {Y : Cᵒᵖ}
    (f : Fin (n+1) → (Y.unop ⟶ U)) : D.obj ⦋n⦌ ⟶ Y :=
  ((h n _ f).choose).op

private theorem liftVertices_proj (h : ∀ n, IsPower (π n)) (n : ℕ) {Y : Cᵒᵖ}
    (f : Fin (n+1) → (Y.unop ⟶ U)) (i : Fin (n+1)) :
    (liftVertices D π h n (Y := Y) f).unop ≫ π n i = f i :=
  (h n _ f).choose_spec.1 i

private def prepend (h : ∀ n, IsPower (π n)) (n : ℕ) (Y : Cᵒᵖ) (f : D.obj ⦋n⦌ ⟶ Y) :
    D.obj ⦋n+1⦌ ⟶ Y :=
  let p : Nonempty (Y.unop ⟶ U) := ⟨f.unop ≫ π n 0⟩
  liftVertices D π h (n+1) (Fin.cases (Classical.choice p) (fun i => f.unop ≫ π n i))

private def faces : Prop := ∀ (n : ℕ) (i : Fin (n+2)) (j : Fin (n+1)),
  (D.δ i).unop ≫ π n j = π (n+1) (i.succAbove j)

private theorem prepend_zero (h : ∀ n, IsPower (π n)) (hd : faces D π)
    (n : ℕ) (Y : Cᵒᵖ) (f : D.obj ⦋n⦌ ⟶ Y) :
    D.δ 0 ≫ prepend D π h n Y f = f := by
  unfold faces at hd
  apply Quiver.Hom.unop_inj
  apply (h n).ext
  intro i
  rw [unop_comp, Category.assoc, hd, Fin.zero_succAbove]
  unfold prepend
  rw [liftVertices_proj, Fin.cases_succ]

private theorem prepend_succ (h : ∀ n, IsPower (π n)) (hd : faces D π)
    (n : ℕ) (Y : Cᵒᵖ) (f : D.obj ⦋n+1⦌ ⟶ Y) (i : Fin (n+2)) :
    D.δ i.succ ≫ prepend D π h (n+1) Y f = prepend D π h n Y (D.δ i ≫ f) := by
  unfold faces at hd
  apply Quiver.Hom.unop_inj
  apply (h (n+1)).ext
  intro j
  rw [unop_comp, Category.assoc, hd]
  unfold prepend
  rw [liftVertices_proj, liftVertices_proj]
  cases j using Fin.cases
  · rw [Fin.succ_succAbove_zero, Fin.cases_zero, Fin.cases_zero]
  · rw [Fin.succ_succAbove_succ, Fin.cases_succ, Fin.cases_succ, unop_comp,
      Category.assoc, hd]

private theorem edge (h : ∀ n, IsPower (π n)) (hd : faces D π) (Y : Cᵒᵖ)
    (f g : D.obj ⦋0⦌ ⟶ Y) :
    ∃ u : D.obj ⦋1⦌ ⟶ Y, D.δ 0 ≫ u = f ∧ D.δ 1 ≫ u = g := by
  unfold faces at hd
  let z : Fin 2 → (Y.unop ⟶ U) := Fin.cases (g.unop ≫ π 0 0) (fun _ => f.unop ≫ π 0 0)
  refine ⟨liftVertices D π h 1 z, ?_, ?_⟩
  all_goals
    apply Quiver.Hom.unop_inj
    apply (h 0).ext
    intro j
    obtain rfl := Fin.eq_zero j
    rw [unop_comp, Category.assoc, hd, liftVertices_proj]
    rfl

variable (J : GrothendieckTopology C) (R : Type 1) [CommRing R]

private theorem injectiveAugmentation (h : ∀ n, IsPower (π n)) (hd : faces D π)
    (hu : J.CoversTop (fun _ : Unit => U))
    (F : Sheaf J (ModuleCat.{1} R)) (hi : Injective F) :
    letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    QuasiIso ((augmentation J D R).app F) := by
  let : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  have hz : J.CoversTop (fun _ : Unit => (D.obj ⦋0⦌).unop) := by
    intro X
    apply J.superset_covering _ (hu X)
    rintro Y f ⟨_, ⟨g⟩⟩
    exact ⟨(), ⟨(h 0 Y (fun _ => g)).choose⟩⟩
  apply Masullo.ADIII.FinalCover.augmentation D (prepend D π h) (prepend_zero D π h hd)
    (prepend_succ D π h hd) hz (edge D π h hd) F
  unfold augmentation
  dsimp only
  erw [mkHomFromSingle_f, Category.id_comp]

private def fromCech (h : ∀ n, IsPower (π n)) (hd : faces D π)
    (hu : J.CoversTop (fun _ : Unit => U)) (X : Sheaf J (ModuleCat.{1} R)) :
    DerivedCategory.Q.obj (((cech J D R).obj X).extend embeddingUpNat) ⟶
      (RΓ J R).obj ((DerivedCategory.singleFunctor _ 0).obj X) := by
  letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let F := cech J D R ⋙ embeddingUpNat.extendFunctor _
  let Γ := sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim
  let ε := (Functor.isoWhiskerLeft Γ (cechSingleExtend _)).inv ≫
      Functor.whiskerRight (augmentation J D R) (embeddingUpNat.extendFunctor _)
  refine derivedComparison F ?_ Γ ε ?_ X ≫
    ((eqToIso (RΓ_def J R)).symm.app _).hom
  · intro Y i hi
    exact ((cech J D R).obj Y).isZero_extend_X embeddingUpNat i
      (fun n => by change (n : ℤ) ≠ i; omega)
  · intro Y hY
    exact (quasiIso_iff_comp_left ((Functor.isoWhiskerLeft Γ (cechSingleExtend _)).inv.app Y) _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
        (injectiveAugmentation D π J R h hd hu Y hY))

end Powers

section Frame

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "J" => ProEtale.analyticTopology X hn

local instance periodAugmentationLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

theorem coversTop : (J).CoversTop (fun _ : Unit => periodObject c F s) := by
  let t := IsTerminal.isTerminalObj (ν S) _ (AnalyticEtale.baseIsTerminal hn)
  rw [(J).coversTop_iff_of_isTerminal _ t]
  apply (J).superset_covering _ (periodCover_mem c F s)
  erw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact ⟨(), ⟨𝟙 _⟩⟩

/-- Paper: BMS Proposition 9.14, pp. 77–78. Čech comparison with derived
global sections on the enlarged cover. This uses the row quasi-isomorphism
for injectives and makes no acyclicity assumption on the input sheaf. -/
def cechToSections (R : Type 1) [CommRing R] (M : Sheaf J (ModuleCat.{1} R)) :
    DerivedCategory.Q.obj (((cech J (TiltedCech.periodDiagram c F s) R).obj M).extend embeddingUpNat) ⟶
      (RΓ J R).obj ((DerivedCategory.singleFunctor _ 0).obj M) :=
  fromCech (TiltedCech.periodDiagram c F s) (fun n => (periodFibrePowers c F s n).proj) J R
    (fun n => (periodFibrePowers c F s n).power)
    (fun _ i j => (periodFibrePowers c F s _).select_proj (periodFibrePowers c F s _)
      (SimplexCategory.δ i).toOrderHom j)
    (coversTop c F s) M

/-- The enlarged comparison uses the same construction as the fixed one. -/
theorem cechToSections_eq_fixed (R : Type 1) [CommRing R] (M : Sheaf J (ModuleCat.{1} R)) :
    cechToSections c F s R M =
      FixedCech.fromCech (TiltedCech.periodDiagram c F s)
        (fun n => (periodFibrePowers c F s n).proj) J R
        (fun n => (periodFibrePowers c F s n).power)
        (fun _ i j => (periodFibrePowers c F s _).select_proj (periodFibrePowers c F s _)
          (SimplexCategory.δ i).toOrderHom j)
        (coversTop c F s) M := (rfl)

private theorem totalComparison_augmentation
    {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
    [IsGrothendieckAbelian.{1} A] [HasCoproducts.{0} B]
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ Y i, i < 0 → IsZero ((F.obj Y).X i))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B (.up ℤ) 0 ⟶ F)
    (hε : ∀ Y, Injective Y → QuasiIso (ε.app Y))
    (M₀ : A) (I : CochainComplex A ℤ) [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (ι : (single A (.up ℤ) 0).obj M₀ ⟶ I) [QuasiIso ι] :
    DerivedCategory.Q.map (ε.app M₀) ≫ totalComparison F hF Γ ε hε M₀ I ι =
      DerivedCategory.Q.map ((singleMapHomologicalComplex Γ (.up ℤ) 0).inv.app M₀) ≫
        ((DerivedCategory.quotientCompQhIso B).app _).symm.hom ≫
        (DerivedCategory.Qh.mapIso ((Γ.mapHomotopyCategoryFactors (.up ℤ)).app _)).symm.hom ≫
        ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso A (.up ℤ))).app _ ≫
        (Stacks.DerivedFunctor.totalRightDerived Γ).map
          ((DerivedCategory.quotientCompQhIso A).hom.app _ ≫
            ((DerivedCategory.singleFunctorIsoCompQ A 0).app M₀).inv) := by
  let G := F.mapHomologicalComplex (.up ℤ)
  let H := Γ.mapHomologicalComplex (.up ℤ)
  let tot := HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)
  let a := (NatTrans.mapHomologicalComplex ε (.up ℤ)).app I
  have ha : QuasiIso (tot.map a) :=
    quasiIso_total_map a 0
      (fun _ _ h => isZero_single_obj_X _ _ _ _ (ne_of_lt h))
      (fun i h => (Γ ⋙ single B (.up ℤ) 0).map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ _ h => hF _ _ h) (fun i h => F.map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ => hε _ inferInstance)
  let r : H.obj I ≅ tot.obj (singleRowZero (H.obj I)) :=
    @asIso _ _ _ _ (totalSingleRowZeroUnit (H.obj I)) (isIso_totalSingleRowZeroUnit _)
  let c := (shiftFunctorZero (CochainComplex B ℤ) ℤ).symm.app (F.obj M₀) ≪≫
    @asIso _ _ _ _ (totalSingleColumnUnit (F.obj M₀) 0) (isIso_totalSingleColumnUnit _ _)
  let e := (singleMapHomologicalComplex F (.up ℤ) 0).app M₀
  have := CochainComplex.isKInjective_of_injective I 0
  let t := ((DerivedCategory.singleFunctorIsoCompQ A 0).app M₀ ≪≫
    asIso (DerivedCategory.Q.map ι)).symm
  have hsq : ε.app M₀ ≫ (c ≪≫ tot.mapIso e.symm).hom ≫ tot.map (G.map ι) =
      (singleMapHomologicalComplex Γ (.up ℤ) 0).inv.app M₀ ≫ H.map ι ≫ r.hom ≫ tot.map a := by
    apply HomologicalComplex.from_single_hom_ext
    let f₀ : M₀ ⟶ I.X 0 := (singleObjXSelf (.up ℤ) 0 M₀).inv ≫ ι.f 0
    have he_eq : (singleObjXSelf (.up ℤ) 0 (F.obj M₀)).inv ≫ e.inv.f 0 =
        F.map (singleObjXSelf (.up ℤ) 0 M₀).inv := by
      change (singleObjXSelf (.up ℤ) 0 (F.obj M₀)).inv ≫
          (if h : (0 : ℤ) = 0 then eqToHom (by simp) else 0) = _
      rw [dite_eq_left rfl]
      simp only [singleObjXSelf, singleObjXIsoOfEq, eqToIso.inv, eqToHom_map, eqToHom_trans]
    have hΓ_eq : ((singleMapHomologicalComplex Γ (.up ℤ) 0).inv.app M₀).f 0 =
        (singleObjXSelf (.up ℤ) 0 (Γ.obj M₀)).hom ≫
          Γ.map (singleObjXSelf (.up ℤ) 0 M₀).inv := by
      dsimp only [singleMapHomologicalComplex, NatIso.ofComponents_inv_app]
      rw [dite_eq_left rfl]
      simp only [singleObjXSelf, singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, eqToHom_map,
        eqToHom_trans]
    have hL : (ε.app M₀ ≫ (c ≪≫ tot.mapIso e.symm).hom ≫ tot.map (G.map ι)).f 0 =
        (ε.app M₀).f 0 ≫ (F.map f₀).f 0 ≫
          HomologicalComplex₂.ιTotal (G.obj I) (up ℤ) 0 0 0 (zero_add 0) := by
      have hsh : ((shiftFunctorZero (CochainComplex B ℤ) ℤ).symm.app (F.obj M₀)).hom.f 0 =
          𝟙 _ := rfl
      have htot_e : HomologicalComplex₂.ιTotal (singleColumn (F.obj M₀) 0) (up ℤ) 0 0 0 (zero_add 0) ≫
            (tot.map e.inv).f 0 =
          (e.inv.f 0).f 0 ≫
            HomologicalComplex₂.ιTotal ((single A (.up ℤ) 0 ⋙ G).obj M₀) (up ℤ) 0 0 0 (zero_add 0) :=
        HomologicalComplex₂.ιTotal_map _ _ (φ := e.inv) (c₁₂ := up ℤ) 0 0 0 (zero_add 0)
      have htot_i : HomologicalComplex₂.ιTotal ((single A (.up ℤ) 0 ⋙ G).obj M₀) (up ℤ) 0 0 0 (zero_add 0) ≫
            (tot.map (G.map ι)).f 0 =
          ((G.map ι).f 0).f 0 ≫
            HomologicalComplex₂.ιTotal (G.obj I) (up ℤ) 0 0 0 (zero_add 0) :=
        HomologicalComplex₂.ιTotal_map _ _ (φ := G.map ι) (c₁₂ := up ℤ) 0 0 0 (zero_add 0)
      change (ε.app M₀).f 0 ≫
          ((((shiftFunctorZero (CochainComplex B ℤ) ℤ).symm.app (F.obj M₀)).hom.f 0 ≫
              ((singleObjXSelf (.up ℤ) 0 (F.obj M₀)).inv.f 0 ≫
                HomologicalComplex₂.ιTotal (singleColumn (F.obj M₀) 0) (up ℤ) 0 0 0 (zero_add 0))) ≫
            (tot.map e.inv).f 0) ≫ (tot.map (G.map ι)).f 0 = _
      rw [hsh]
      dsimp only [Functor.id_obj]
      rw [Category.id_comp]
      erw [Category.assoc ((singleObjXSelf (.up ℤ) 0 (F.obj M₀)).inv.f 0),
        Category.assoc ((singleObjXSelf (.up ℤ) 0 (F.obj M₀)).inv.f 0),
        htot_e, Category.assoc, htot_i,
        ← Category.assoc ((singleObjXSelf (.up ℤ) 0 (F.obj M₀)).inv.f 0),
        ← HomologicalComplex.comp_f, he_eq, ← Category.assoc ((F.map _).f 0),
        ← HomologicalComplex.comp_f, ← F.map_comp]
      rfl
    have hR : ((singleMapHomologicalComplex Γ (.up ℤ) 0).inv.app M₀ ≫
          H.map ι ≫ r.hom ≫ tot.map a).f 0 =
        ((single B (.up ℤ) 0).map (Γ.map f₀)).f 0 ≫ (ε.app (I.X 0)).f 0 ≫
          HomologicalComplex₂.ιTotal (G.obj I) (up ℤ) 0 0 0 (zero_add 0) := by
      have ha0 : HomologicalComplex₂.ιTotal (singleRowZero (H.obj I)) (up ℤ) 0 0 0 (zero_add 0) ≫
            (tot.map a).f 0 =
          (ε.app (I.X 0)).f 0 ≫ HomologicalComplex₂.ιTotal (G.obj I) (up ℤ) 0 0 0 (zero_add 0) :=
        HomologicalComplex₂.ιTotal_map _ _ (φ := a) (c₁₂ := up ℤ) 0 0 0 (zero_add 0)
      change ((singleMapHomologicalComplex Γ (.up ℤ) 0).inv.app M₀).f 0 ≫
          Γ.map (ι.f 0) ≫
          ((singleObjXSelf (.up ℤ) 0 (Γ.obj (I.X 0))).inv ≫
            HomologicalComplex₂.ιTotal (singleRowZero (H.obj I)) (up ℤ) 0 0 0 (zero_add 0)) ≫
          (tot.map a).f 0 = _
      erw [Category.assoc ((singleObjXSelf (.up ℤ) 0 (Γ.obj (I.X 0))).inv), ha0]
      rw [hΓ_eq, single_map_f_self, Γ.map_comp]
      simp only [Category.assoc]
      rfl
    rw [hL, hR]
    have hnatε := congrArg (fun φ => φ.f 0) (ε.naturality f₀)
    simp only [Functor.comp_map, HomologicalComplex.comp_f] at hnatε
    rw [← Category.assoc, ← Category.assoc, hnatε]
  dsimp only [totalComparison]
  rw [← Category.assoc, ← DerivedCategory.Q.map_comp, hsq, DerivedCategory.Q.map_comp,
    DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
  simp only [Category.assoc]
  have := isIso_totalSingleRowZeroUnit (H.obj I)
  have hr_inv : DerivedCategory.Q.map r.hom ≫
      DerivedCategory.Q.map (asIso (totalSingleRowZeroUnit ((Γ.mapHomologicalComplex (up ℤ)).obj I))).inv =
      𝟙 _ := by
    have hcomp : DerivedCategory.Q.map r.hom ≫ DerivedCategory.Q.map r.inv =
        DerivedCategory.Q.map (r.hom ≫ r.inv) := (DerivedCategory.Q.map_comp r.hom r.inv).symm
    exact hcomp.trans (by rw [r.hom_inv_id, DerivedCategory.Q.map_id])
  rw [IsIso.hom_inv_id_assoc, ← Category.assoc (DerivedCategory.Q.map r.hom), hr_inv,
    Category.id_comp]
  dsimp only [injectiveComputation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, asIso_hom]
  simp only [Category.assoc]
  have hQnat : DerivedCategory.Q.map (H.map ι) ≫ ((DerivedCategory.quotientCompQhIso B).app (H.obj I)).inv =
      ((DerivedCategory.quotientCompQhIso B).app (H.obj ((single A (.up ℤ) 0).obj M₀))).inv ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient B (.up ℤ)).map (H.map ι)) :=
    (DerivedCategory.quotientCompQhIso B).inv.naturality (H.map ι)
  rw [← Category.assoc (DerivedCategory.Q.map (H.map ι)), hQnat]
  have hFnat : (HomotopyCategory.quotient B (.up ℤ)).map (H.map ι) ≫
      ((Γ.mapHomotopyCategoryFactors (.up ℤ)).app I).inv =
      ((Γ.mapHomotopyCategoryFactors (.up ℤ)).app ((single A (.up ℤ) 0).obj M₀)).inv ≫
        (Γ.mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient A (.up ℤ)).map ι) :=
    (Γ.mapHomotopyCategoryFactors (.up ℤ)).inv.naturality ι
  rw [Category.assoc (((DerivedCategory.quotientCompQhIso B).app _).inv),
    ← Category.assoc (DerivedCategory.Qh.map _), ← DerivedCategory.Qh.map_comp, hFnat,
    DerivedCategory.Qh.map_comp]
  have hUnat := ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (.up ℤ))).naturality ((HomotopyCategory.quotient A (.up ℤ)).map ι)
  dsimp only [Functor.comp_map] at hUnat
  rw [Category.assoc (DerivedCategory.Qh.map ((Γ.mapHomotopyCategoryFactors (.up ℤ)).app _).inv),
    ← Category.assoc (DerivedCategory.Qh.map ((Γ.mapHomotopyCategory (.up ℤ)).map _)), hUnat]
  simp only [Category.assoc]
  congr 1; congr 1; congr 1; congr 1
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  dsimp only [t, Iso.symm_hom, Iso.trans_inv, asIso_inv]
  have hA : DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map ι) ≫
      ((DerivedCategory.quotientCompQhIso A).app I).hom =
      (DerivedCategory.quotientCompQhIso A).hom.app ((single A (.up ℤ) 0).obj M₀) ≫
        DerivedCategory.Q.map ι :=
    (DerivedCategory.quotientCompQhIso A).hom.naturality ι
  rw [← Category.assoc, hA, Category.assoc, IsIso.hom_inv_id_assoc]

/-- Evaluating `cechToSections` on the Čech augmentation of a global section yields the
canonical derived global-sections unit. -/
theorem cechToSections_augmentation (R : Type 1) [CommRing R] (M : Sheaf J (ModuleCat.{1} R))
    {T : ModuleCat.{1} R}
    (g : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
         T ⟶ limit M.obj)
    (α : (CochainComplex.single₀ (ModuleCat.{1} R)).obj T ⟶
        (cech J (TiltedCech.periodDiagram c F s) R).obj M)
    (hα : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
          α.f 0 = g ≫ limit.π M.obj (op (periodFibrePowers c F s 0).Z)) :
    letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    letI : (lim : ((AnalyticProEtale X hn)ᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    let Γ := sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim
    (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app T ≫
      DerivedCategory.Q.map ((HomologicalComplex.extendSingleIso embeddingUpNat T 0 0 rfl).inv ≫
        HomologicalComplex.extendMap α embeddingUpNat) ≫
      cechToSections c F s R M =
    (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app T ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map g ≫
        (HomologicalComplex.singleMapHomologicalComplex Γ (.up ℤ) 0).inv.app M) ≫
      ((DerivedCategory.quotientCompQhIso _).app _).symm.hom ≫
      (DerivedCategory.Qh.mapIso ((Γ.mapHomotopyCategoryFactors (.up ℤ)).app _)).symm.hom ≫
      ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app _ ≫
      (Stacks.DerivedFunctor.totalRightDerived Γ).map
        ((DerivedCategory.quotientCompQhIso _).hom.app _ ≫
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).inv) ≫
      ((eqToIso (RΓ_def J R)).symm.app _).hom := by
  let : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  have : (lim : ((AnalyticProEtale X hn)ᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  intro Γ
  have hαeq : α = (CochainComplex.single₀ _).map g ≫
      (augmentation J (TiltedCech.periodDiagram c F s) R).app M := by
    apply from_single_hom_ext
    rw [comp_f, CochainComplex.single₀_map_f_zero]
    unfold augmentation
    dsimp only
    erw [mkHomFromSingle_f, Category.id_comp]
    exact hα
  have hext : (HomologicalComplex.extendSingleIso embeddingUpNat T 0 0 rfl).inv ≫
      HomologicalComplex.extendMap α embeddingUpNat =
      (CochainComplex.singleFunctor _ 0).map g ≫
        ((Functor.isoWhiskerLeft Γ (cechSingleExtend _)).inv ≫
          Functor.whiskerRight (augmentation J (TiltedCech.periodDiagram c F s) R)
            (embeddingUpNat.extendFunctor _)).app M := by
    rw [hαeq, HomologicalComplex.extendMap_comp]
    apply from_single_hom_ext
    simp only [comp_f, NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, cechSingleExtend, NatIso.ofComponents_inv_app]
    have hnat := ((cechSingleExtend (ModuleCat.{1} R)).inv.naturality g).symm
    have h0 := congrArg (fun φ => φ.f 0) hnat
    simp only [Functor.comp_map, comp_f] at h0
    dsimp only [cechSingleExtend, NatIso.ofComponents_inv_app] at h0
    rw [← Category.assoc]
    erw [h0]
    rw [Category.assoc]
    rfl
  rw [hext, DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
  dsimp only [cechToSections, fromCech, derivedComparison, Γ]
  simp only [Category.assoc]
  congr 1; congr 1
  rw [← Category.assoc, totalComparison_augmentation]
  simp only [Category.assoc]

/-- Every Čech 0-cocycle on `periodFibrePowers c F s 0` lifts uniquely to a global section
of `M` on `ProEtale.analyticData (affineGeneric c E) _`. -/
theorem existsUnique_global_of_cechCycle (R : Type 1) [CommRing R]
    (M : Sheaf J (ModuleCat.{1} R))
    (a : M.obj.obj (op (periodFibrePowers c F s 0).Z))
    (ha : (((cech J (TiltedCech.periodDiagram c F s) R).obj M).d 0 1).hom a = 0) :
    letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    ∃! x : (limit M.obj : ModuleCat.{1} R),
      (limit.π M.obj (op (periodFibrePowers c F s 0).Z)).hom x = a := by
  let : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let D : CosimplicialObject (AnalyticProEtale X hn)ᵒᵖ := TiltedCech.periodDiagram c F s
  have hE : (J).CoversTop (fun _ : Unit => (D.obj ⦋0⦌).unop) := by
    intro W
    apply (J).superset_covering _ (coversTop c F s W)
    rintro Y f ⟨_, ⟨g⟩⟩
    exact ⟨(), ⟨((periodFibrePowers c F s 0).power Y (fun _ => g)).choose⟩⟩
  have h₂ := edge D (fun n => (periodFibrePowers c F s n).proj)
    (fun n => (periodFibrePowers c F s n).power)
    (fun _ i j => (periodFibrePowers c F s _).select_proj (periodFibrePowers c F s _)
      (SimplexCategory.δ i).toOrderHom j)
  have hd : ((cech J D R).obj M).d 0 1 = M.obj.map (D.δ 0) - M.obj.map (D.δ 1) := by
    have h := Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (D ⋙ M.obj) 0
    erw [h, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
    exact (sub_eq_add_neg _ _).symm
  rw [hd] at ha
  have hx' : (M.obj.map (D.δ 0)).hom a = (M.obj.map (D.δ 1)).hom a := sub_eq_zero.mp ha
  let P := M.obj ⋙ forget _
  let z : Presheaf.FamilyOfElementsOnObjects P (fun _ : Unit => (D.obj ⦋0⦌).unop) := fun _ => a
  have hz : z.IsCompatible := by
    intro W _ _ f g
    change (M.obj.map f.op).hom a = (M.obj.map g.op).hom a
    obtain ⟨u, hu, hv⟩ := h₂ (op W) f.op g.op
    rw [← hu, ← hv, M.obj.map_comp, M.obj.map_comp]
    exact congrArg (M.obj.map u).hom hx'
  have hf : Presheaf.IsSheaf J P :=
    (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _)).mp M.property
  obtain ⟨y, hy, hyu⟩ := hz.existsUnique_section hE hf
  let i := isLimitOfPreserves (forget (ModuleCat.{1} R)) (limit.isLimit M.obj)
  refine ⟨(Types.isLimitEquivSections i).symm y,
    (Types.isLimitEquivSections_symm_apply i y (D.obj ⦋0⦌)).trans (hy ()), ?_⟩
  intro x hx
  apply (Types.isLimitEquivSections i).injective
  rw [Equiv.apply_symm_apply]
  exact hyu (Types.isLimitEquivSections i x) (fun _ => hx)

end Frame

end Masullo.Foundations.PrismaticSite.AOmega.PeriodCech
