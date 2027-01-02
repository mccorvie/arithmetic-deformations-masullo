module

public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation_Imports

/-!
# Čech comparison for a fixed-frame pro-étale cover

Paper: Complete I.3.5.3.1, p. 102, via BMS Proposition 9.14.
The extra vertex is chosen separately over each test object. This argument
uses the indicated powers and does not require products of arbitrary pro-étale objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison AnalyticSite
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso AlgebraicTopology
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

local instance (priority := 2000) frameSheafify {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (R : Type 1) [CommRing R] :
    HasSheafify J (ModuleCat.{1} R) :=
  Stacks.ModuleSheaf.hasSheafify_moduleCat.{1} R J

local instance frameGrothendieck {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (R : Type 1) [CommRing R] : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} R)

section Derived

variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
  [IsGrothendieckAbelian.{1} A] [HasCoproducts.{0} B]
open Stacks.DerivedFunctor

local notation "cc" => ComplexShape.up ℤ

@[expose] def injectiveComputation (Γ : A ⥤ B) [Γ.Additive] (I : CochainComplex A ℤ) [I.IsKInjective] :
    DerivedCategory.Q.obj ((Γ.mapHomologicalComplex cc).obj I) ≅
      (totalRightDerived Γ).obj (DerivedCategory.Q.obj I) :=
  ((DerivedCategory.quotientCompQhIso B).app _).symm ≪≫
    (DerivedCategory.Qh.mapIso ((Γ.mapHomotopyCategoryFactors cc).app I)).symm ≪≫
    (@asIso _ _ _ _ _ (isIso_totalRightDerivedUnit_app_of_isKInjective Γ I)) ≪≫
    (totalRightDerived Γ).mapIso ((DerivedCategory.quotientCompQhIso A).app I)

@[expose] def totalComparison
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

@[expose] def derivedComparison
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

/-- An arrow represented by applying a complex of functors to an
injective resolution and then totalizing. The two end identifications
are isomorphisms and the equality concerns the specified arrow. -/
@[expose] def HasTotalPresentation
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (X : A) {W : DerivedCategory B} (g : DerivedCategory.Q.obj (F.obj X) ⟶ W) : Prop :=
  let G := F.mapHomologicalComplex (.up ℤ)
  let tot := HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)
  ∃ (I : CochainComplex A ℤ) (_ : I.IsStrictlyGE 0) (_ : ∀ n, Injective (I.X n))
    (ι : (single A (.up ℤ) 0).obj X ⟶ I) (_ : QuasiIso ι)
    (e : F.obj X ≅ tot.obj (G.obj ((single A (.up ℤ) 0).obj X)))
    (j : DerivedCategory.Q.obj (tot.obj (G.obj I)) ≅ W),
    g = DerivedCategory.Q.map (e.hom ≫ tot.map (G.map ι)) ≫ j.hom

private theorem presentation_comp
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (X : A) {W V : DerivedCategory B} {g : DerivedCategory.Q.obj (F.obj X) ⟶ W}
    (h : HasTotalPresentation F X g) (v : W ⟶ V) [IsIso v] :
    HasTotalPresentation F X (g ≫ v) := by
  obtain ⟨I,l,t,ι,q,e,j,rfl⟩ := h
  exact ⟨I,l,t,ι,q,e,j ≪≫ asIso v,Category.assoc _ _ _⟩

private theorem derivedComparison_presentation
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B (.up ℤ) 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) (X : A) :
    HasTotalPresentation F X (derivedComparison F hF Γ ε hε X) := by
  let K := (CochainComplex.singleFunctor A 0).obj X
  let h := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
  let I := h.choose
  let i := h.choose_spec.choose
  have hi := h.choose_spec.choose_spec.1
  have hi' := h.choose_spec.choose_spec.2.1
  have hI := h.choose_spec.choose_spec.2.2
  have := CochainComplex.isKInjective_of_injective I 0
  let tot := HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)
  let a := (NatTrans.mapHomologicalComplex ε (.up ℤ)).app I
  have ha : QuasiIso (tot.map a) :=
    quasiIso_total_map a 0
      (fun _ _ h => isZero_single_obj_X _ _ _ _ (ne_of_lt h))
      (fun i h => (Γ ⋙ single B (.up ℤ) 0).map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ _ h => hF _ _ h) (fun i h => F.map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ => hε _ inferInstance)
  let r := @asIso _ _ _ _ (totalSingleRowZeroUnit ((Γ.mapHomologicalComplex cc).obj I))
    (isIso_totalSingleRowZeroUnit _)
  let c := (shiftFunctorZero (CochainComplex B ℤ) ℤ).symm.app (F.obj X) ≪≫
    @asIso _ _ _ _ (totalSingleColumnUnit (F.obj X) 0) (isIso_totalSingleColumnUnit _ _)
  let e := (singleMapHomologicalComplex F (.up ℤ) 0).app X
  let t := ((DerivedCategory.singleFunctorIsoCompQ A 0).app X ≪≫
    asIso (DerivedCategory.Q.map i)).symm
  exact ⟨I,inferInstance,fun _ => inferInstance,i,inferInstance,c ≪≫ tot.mapIso e.symm,
    (asIso (DerivedCategory.Q.map (tot.map a))).symm ≪≫ DerivedCategory.Q.mapIso r.symm ≪≫
      injectiveComputation Γ I ≪≫ (totalRightDerived Γ).mapIso t, rfl⟩

end Derived

@[expose] def cechSingleExtend (C : Type*) [Category* C] [Abelian C] :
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

instance cech_zero : (cech J D R).PreservesZeroMorphisms where
  map_zero _ _ := by apply HomologicalComplex.hom_ext; intro i; rfl

variable [HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R)]

@[expose] def augmentation :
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

@[expose] def faces : Prop := ∀ (n : ℕ) (i : Fin (n+2)) (j : Fin (n+1)),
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

theorem injectiveAugmentation (h : ∀ n, IsPower (π n)) (hd : faces D π)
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

@[expose] def fromCech (h : ∀ n, IsPower (π n)) (hd : faces D π)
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
    (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "J" => ProEtale.analyticTopology X hn

local instance frameAugmentationLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

theorem coversTop : (J).CoversTop (fun _ : Unit => frameObject c F) := by
  let t := IsTerminal.isTerminalObj (ν S) _ (AnalyticEtale.baseIsTerminal hn)
  rw [(J).coversTop_iff_of_isTerminal _ t]
  apply (J).superset_covering _ (frameCover_mem c F)
  erw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact ⟨(), ⟨𝟙 _⟩⟩

/-- Paper: BMS Proposition 9.14, pp. 77–78. Čech comparison with derived
global sections on the fixed cover. This uses the row quasi-isomorphism
for injectives and makes no acyclicity assumption on the input sheaf. -/
def frameCechToSections (R : Type 1) [CommRing R] (M : Sheaf J (ModuleCat.{1} R)) :
    DerivedCategory.Q.obj (((cech J (frameNerve c F).rightOp R).obj M).extend embeddingUpNat) ⟶
      (RΓ J R).obj ((DerivedCategory.singleFunctor _ 0).obj M) :=
  fromCech (frameNerve c F).rightOp (fun n => (frameFibrePowers c F n).proj) J R
    (fun n => (frameFibrePowers c F n).power)
    (fun _ i j => frameNerve_proj c F (SimplexCategory.δ i).op j)
    (coversTop c E F) M

/-- Comparison on the frame as the augmentation for its cosimplicial diagram. -/
theorem frameCechToSections_eq (R : Type 1) [CommRing R] (M : Sheaf J (ModuleCat.{1} R)) :
    frameCechToSections c E F R M =
      fromCech (frameNerve c F).rightOp (fun n => (frameFibrePowers c F n).proj) J R
        (fun n => (frameFibrePowers c F n).power)
        (fun _ i j => frameNerve_proj c F (SimplexCategory.δ i).op j)
        (coversTop c E F) M := (rfl)

/-- The fixed Čech comparison is the total evaluation of an injective
resolution, with the specified source and target identifications. -/
theorem frameCechToSections_presentation (R : Type 1) [CommRing R]
    (M : Sheaf J (ModuleCat.{1} R)) :
    HasTotalPresentation (cech J (frameNerve c F).rightOp R ⋙ embeddingUpNat.extendFunctor _)
      M (frameCechToSections c E F R M) := by
  let J' := ProEtale.analyticTopology (affineGeneric c E)
    (affineGeneric_isLocallyNoetherianAnalytic c E)
  have ha : (sheafToPresheaf J' (ModuleCat.{1} R) ⋙ lim).Additive :=
    Functor.additive_of_preserves_binary_products _
  unfold frameCechToSections fromCech
  exact presentation_comp _ _ (derivedComparison_presentation _ _ _ _ _ _) _

end Frame

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
