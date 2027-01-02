module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_PresheafFactor

/-!
# Evaluating the removal of décalage on presheaves

Paper: Complete I.3.5.3.2, p. 103; BMS Proposition 9.14, pp. 77–78.
After inverting the parameter, the comparison removing presheaf décalage takes on each
object the value of the comparison removing décalage of modules. The proof is a
computation on strict complexes, where both maps are the first projection of the pair model.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
attribute [local instance] HasDerivedCategory.standard

section Factors

variable {M₁ M₂ M₃ : Type*} [Category* M₁] [Category* M₂] [Category* M₃]
  [Abelian M₁] [Abelian M₂] [Abelian M₃]
  (F : M₁ ⥤ M₂) (G : M₂ ⥤ M₃) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private theorem compFactors (K : CochainComplex M₁ ℤ) :
    (Functor.mapDerivedCategoryCompIso F G).hom.app (Q.obj K) ≫
        (F ⋙ G).mapDerivedCategoryFactors.hom.app K =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  have hid : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K =
      𝟙 _ := rfl
  rw [hid]
  erw [Q.map_id, Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

private theorem compFactorsInv (K : CochainComplex M₁ ℤ) :
    (Functor.mapDerivedCategoryCompIso F G).inv.app (Q.obj K) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) =
      (F ⋙ G).mapDerivedCategoryFactors.hom.app K := by
  rw [← compFactors F G K, Iso.inv_hom_id_app_assoc]

private theorem factorsNatural {K L : CochainComplex M₁ ℤ} (f : K ⟶ L) :
    F.mapDerivedCategory.map (Q.map f) ≫ F.mapDerivedCategoryFactors.hom.app L =
      F.mapDerivedCategoryFactors.hom.app K ≫ Q.map ((F.mapHomologicalComplex (.up ℤ)).map f) :=
  F.mapDerivedCategoryFactors.hom.naturality f

end Factors

section Switch

universe v

variable {R : Type 1} [CommRing R] (x : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "ev" A:max b:max =>
  Functor.obj (evaluation _ (ModuleCat A : Type 2)) b

private theorem extendAdditive :
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).left_adjoint_additive

local instance (priority := 10000) legExtendAdditive :
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).Additive := extendAdditive S

variable (B : Type 1) [Category.{v} B]

local notation "W" => Functor.obj (Functor.whiskeringRight B (ModuleCat R : Type 2)
  (ModuleCat S : Type 2)) (ModuleCat.extendScalars (algebraMap R S))

/-- Exact localization of diagrams away from `x`, for any size of the index morphisms. This is
`localizePresheafModel` or `InvertMu.localizeDiagram` for the two sizes in use. -/
@[expose] def localizeOver :
    DerivedCategory (B ⥤ ModuleCat.{1} R) ⥤ DerivedCategory (B ⥤ ModuleCat.{1} S) := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits W := ⟨fun _ => by infer_instance⟩
  exact (W).mapDerivedCategory

/-- Localization of presheaves away from `x` on a strict complex is termwise. -/
@[expose] def presheafFactors :
    (Q : CochainComplex (B ⥤ ModuleCat.{1} R) ℤ ⥤ _) ⋙ localizeOver x S B ≅
      (W).mapHomologicalComplex (.up ℤ) ⋙ Q := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits W := ⟨fun _ => by infer_instance⟩
  exact (W).mapDerivedCategoryFactors

variable {B} (b : B)

/-- Localization of presheaves commutes with evaluation at an object. -/
@[expose] def evalSwitch :
    localizeOver x S B ⋙ (ev S b).mapDerivedCategory ≅
      (ev R b).mapDerivedCategory ⋙ localizeModules x S := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits W := ⟨fun _ => by infer_instance⟩
  exact Functor.mapDerivedCategoryCompIso W (ev S b) ≪≫
    (Functor.mapDerivedCategoryCompIso (ev R b)
      (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))).symm

private theorem evalSwitch_factors (K : CochainComplex (B ⥤ ModuleCat.{1} R) ℤ) :
    (evalSwitch x S b).hom.app (Q.obj K) ≫
        (localizeModules x S).map ((ev R b).mapDerivedCategoryFactors.hom.app K) ≫
        (localizeFactors x S).hom.app (((ev R b).mapHomologicalComplex (.up ℤ)).obj K) =
      (ev S b).mapDerivedCategory.map ((presheafFactors x S B).hom.app K) ≫
        (ev S b).mapDerivedCategoryFactors.hom.app
          (((W).mapHomologicalComplex (.up ℤ)).obj K) := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits W := ⟨fun _ => by infer_instance⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (compFactorsInv (ev R b)
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)) K)).trans (compFactors W (ev S b) K))

private theorem presheafFactors_natural {K L : CochainComplex (B ⥤ ModuleCat.{1} R) ℤ}
    (f : K ⟶ L) :
    (localizeOver x S B).map (Q.map f) ≫ (presheafFactors x S B).hom.app L =
      (presheafFactors x S B).hom.app K ≫ Q.map (((W).mapHomologicalComplex (.up ℤ)).map f) :=
  (presheafFactors x S B).hom.naturality f

private theorem localizeFactors_natural {K L : CochainComplex (ModuleCat.{1} R) ℤ} (f : K ⟶ L) :
    (localizeModules x S).map (Q.map f) ≫ (localizeFactors x S).hom.app L =
      (localizeFactors x S).hom.app K ≫ Q.map
        (((ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).mapHomologicalComplex (.up ℤ)).map f)
            :=
  (localizeFactors x S).hom.naturality f

end Switch

section Diagram

variable {R : Type 1} [CommRing R] (x : R)

local notation "ev" A:max b:max =>
  Functor.obj (evaluation _ (ModuleCat A : Type 2)) b

/-- The functorial resolution computes derived décalage. Same formula as `moduleLEtaResolve`. -/
@[expose] def resolveEta : leta x ⋙ Q ≅ Q ⋙ moduleLEta x :=
  let e : leta x ⋙ Q ⟶ etaComplex x ⋙ Q := Functor.whiskerRight freeCounit (etaComplex x ⋙ Q)
  have : ∀ K, IsIso (e.app K) := fun K => by
    have h := (isIso_Q_map_iff_quasiIso _ (freeCounit.app K)).mpr (freeCounit_quasiIso K)
    exact (NatIso.isIso_map_iff (moduleLEtaFactors x) (freeCounit.app K)).mp
      (inferInstanceAs (IsIso ((moduleLEta x).map (Q.map (freeCounit.app K)))))
  have : IsIso e := NatIso.isIso_of_isIso_app e
  asIso e ≪≫ (moduleLEtaFactors x).symm

variable {D : Type 1} [SmallCategory D] (s : D)

/-- Derived décalage of a small diagram on a strict complex. -/
@[expose] def diagramFactors : Q ⋙ derivedEtaDiagram D x ≅ etaDiagram D x ⋙ Q :=
  Localization.fac _ (etaDiagram_inverts D x) Q

/-- Evaluation of the décalage of a small diagram, by the functorial resolution. -/
@[expose] def etaEvaluationModel :
    derivedEtaDiagram D x ⋙ (ev R s).mapDerivedCategory ≅
      (ev R s).mapDerivedCategory ⋙ moduleLEta x := by
  let V := (evaluation D (ModuleCat.{1} R)).obj s
  let F := derivedEtaDiagram D x ⋙ V.mapDerivedCategory
  let G := V.mapDerivedCategory ⋙ moduleLEta x
  let j : etaDiagram D x ⋙ V.mapHomologicalComplex (.up ℤ) ≅
      V.mapHomologicalComplex (.up ℤ) ⋙ leta x := Iso.refl _
  refine Localization.liftNatIso Q
    (HomologicalComplex.quasiIso (D ⥤ ModuleCat.{1} R) (.up ℤ)) (Q ⋙ F) (Q ⋙ G) F G ?_
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (diagramFactors x) V.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j Q ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (resolveEta x) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight V.mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _

private theorem resolveEta_factors (K : CochainComplex (ModuleCat.{1} R) ℤ) :
    (resolveEta x).hom.app K ≫ (moduleLEtaFactors x).hom.app K =
      Q.map ((etaComplex x).map (freeCounit.app K)) := by
  change (Q.map ((etaComplex x).map (freeCounit.app K)) ≫ (moduleLEtaFactors x).inv.app K) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

private theorem etaEvaluation_factors (K : CochainComplex (D ⥤ ModuleCat.{1} R) ℤ) :
    (etaEvaluationModel x s).hom.app (Q.obj K) ≫
        (moduleLEta x).map ((ev R s).mapDerivedCategoryFactors.hom.app K) ≫
        (moduleLEtaFactors x).hom.app (((ev R s).mapHomologicalComplex (.up ℤ)).obj K) =
      (ev R s).mapDerivedCategory.map ((diagramFactors x).hom.app K) ≫
        (ev R s).mapDerivedCategoryFactors.hom.app ((etaDiagram D x).obj K) ≫
        Q.map ((etaComplex x).map
          (freeCounit.app (((ev R s).mapHomologicalComplex (.up ℤ)).obj K))) := by
  have h : (etaEvaluationModel x s).hom.app (Q.obj K) =
      (ev R s).mapDerivedCategory.map ((diagramFactors x).hom.app K) ≫
        (ev R s).mapDerivedCategoryFactors.hom.app ((etaDiagram D x).obj K) ≫
        (resolveEta x).hom.app (((ev R s).mapHomologicalComplex (.up ℤ)).obj K) ≫
        (moduleLEta x).map ((ev R s).mapDerivedCategoryFactors.inv.app K) := by
    dsimp only [etaEvaluationModel]
    rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
    erw [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
    simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) (Q.map_id _)).trans (Category.id_comp _)))
  rw [h]
  simp only [Category.assoc]
  erw [Category.assoc, ← (moduleLEta x).map_comp_assoc, Iso.inv_hom_id_app,
    (moduleLEta x).map_id, Category.id_comp]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (resolveEta_factors x _))

end Diagram

section Paste

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (V : A ⥤ B) (L : C ⥤ B)

private theorem pasteEvaluation {a₀ a₁ a₂ a₃ a₄ : A} {c₀ c₁ c₂ c₃ c₄ c₅ : C} {b₀ b₁ b₂ : B}
    (dI : a₀ ⟶ a₁) (κ₁ : V.obj a₁ ⟶ L.obj c₁) (κ₂ : V.obj a₀ ⟶ L.obj c₀)
    (κ₃ : V.obj a₂ ⟶ L.obj c₂) (ε : c₀ ⟶ c₃) (m : L.obj c₃ ⟶ L.obj c₁) {f : c₁ ⟶ c₄}
    {u : L.obj c₄ ⟶ b₀} {g : a₁ ⟶ a₃} {h : V.obj a₃ ⟶ b₀} {c₆ : C} {t : c₃ ⟶ c₆}
    {w : L.obj c₆ ⟶ b₁} {e : b₁ ⟶ b₀} {j : c₀ ⟶ c₂} {f' : c₂ ⟶ c₅} {k : c₅ ⟶ c₆}
    {l : a₀ ⟶ a₂} {g' : a₂ ⟶ a₄} {h' : V.obj a₄ ⟶ b₂} {u' : L.obj c₅ ⟶ b₂} {s : a₄ ⟶ a₃}
    {k' : b₂ ⟶ b₁} {s' : b₂ ⟶ b₀}
    (e₁ : κ₁ ≫ L.map f ≫ u = V.map g ≫ h) (e₂ : m ≫ L.map f ≫ u = L.map t ≫ w ≫ e)
    (e₃ : ε ≫ t = j ≫ f' ≫ k) (e₄ : V.map l ≫ κ₃ = κ₂ ≫ L.map j)
    (e₅ : κ₃ ≫ L.map f' ≫ u' = V.map g' ≫ h') (e₆ : dI ≫ g = l ≫ g' ≫ s)
    (e₇ : L.map k ≫ w = u' ≫ k') (e₈ : V.map s ≫ h = h' ≫ s') (e₉ : s' = k' ≫ e) :
    (V.map dI ≫ κ₁) ≫ L.map f ≫ u = (κ₂ ≫ L.map ε ≫ m) ≫ L.map f ≫ u := by
  have r : L.map ε ≫ L.map t = L.map j ≫ L.map f' ≫ L.map k := by
    rw [← L.map_comp, e₃, L.map_comp, L.map_comp]
  have r' : V.map dI ≫ V.map g = V.map l ≫ V.map g' ≫ V.map s := by
    rw [← V.map_comp, e₆, V.map_comp, V.map_comp]
  rw [Category.assoc, e₁, reassoc_of% r', e₈, ← reassoc_of% e₅, reassoc_of% e₄, e₉]
  simp only [Category.assoc]
  rw [e₂, reassoc_of% r, reassoc_of% e₇]

end Paste

section DiagramRemoval

variable {R : Type 1} [CommRing R] (x : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "ev" A:max b:max =>
  Functor.obj (evaluation _ (ModuleCat A : Type 2)) b

attribute [local instance 10000] legExtendAdditive

variable {D : Type 1} [SmallCategory D] (s : D)

local notation "W" => Functor.obj (Functor.whiskeringRight D (ModuleCat R : Type 2)
  (ModuleCat S : Type 2)) (ModuleCat.extendScalars (algebraMap R S))
local notation "LD" => localizeOver x S D
local notation "LM" => localizeModules x S

private theorem diagramIso_factors (K : CochainComplex (D ⥤ ModuleCat.{1} R) ℤ) :
    (diagramIso D x S).hom.app (Q.obj K) ≫ (presheafFactors x S D).hom.app K =
      (LD).map ((diagramFactors x).hom.app K) ≫
        (presheafFactors x S D).hom.app ((etaDiagram D x).obj K) ≫
        Q.map ((strictDiagramIsoModel D x S).hom.app K ≫
          ((W).mapHomologicalComplex (.up ℤ)).map ((augmentModel D).app K)) := by
  have h := diagramIso_hom_app_Q D x S K
  have n := presheafFactors_natural x S ((augmentModel D).app K)
  refine (congrArg (· ≫ (presheafFactors x S D).hom.app K) h).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Q.map_comp _ _).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n).trans ?_)
  exact Iso.inv_hom_id_app_assoc (presheafFactors x S D) _ _

private theorem removeEta_factors {M : DerivedCategory (ModuleCat.{1} R)}
    (K : CochainComplex (ModuleCat.{1} R) ℤ) (f : M ⟶ Q.obj K) :
    (moduleRemoveEta x S).hom.app M ≫ (LM).map f ≫ (localizeFactors x S).hom.app K =
      (LM).map ((moduleLEta x).map f ≫ (moduleLEtaFactors x).hom.app K) ≫
        (localizeFactors x S).hom.app ((etaComplex x).obj K) ≫ Q.map ((etaIso x S).hom.app K) := by
  have n := (moduleRemoveEta x S).hom.naturality f
  dsimp only [Functor.comp_map] at n
  rw [← Category.assoc, ← n, moduleRemoveEta_hom_app_Q]
  simp only [Category.assoc, Functor.map_comp]
  rw [Iso.inv_hom_id_app]
  erw [Category.comp_id]

private theorem strictSquare (K : CochainComplex (D ⥤ ModuleCat.{1} R) ℤ) :
    Q.map (((ev S s).mapHomologicalComplex (.up ℤ)).map
        ((strictDiagramIsoModel D x S).hom.app K ≫
          ((W).mapHomologicalComplex (.up ℤ)).map ((augmentModel D).app K))) =
      Q.map (((ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).mapHomologicalComplex
          (.up ℤ)).map ((etaComplex x).map
            (freeCounit.app (((ev R s).mapHomologicalComplex (.up ℤ)).obj K)))) ≫
        Q.map ((etaIso x S).hom.app (((ev R s).mapHomologicalComplex (.up ℤ)).obj K)) := by
  refine Eq.trans ?_ (Q.map_comp _ _)
  exact congrArg Q.map ((etaIso x S).hom.naturality
    (freeCounit.app (((ev R s).mapHomologicalComplex (.up ℤ)).obj K))).symm

private theorem diagramIso_evaluation_Q (K : CochainComplex (D ⥤ ModuleCat.{1} R) ℤ) :
    (ev S s).mapDerivedCategory.map ((diagramIso D x S).hom.app (Q.obj K)) ≫
        (evalSwitch x S s).hom.app (Q.obj K) =
      (evalSwitch x S s).hom.app ((derivedEtaDiagram D x).obj (Q.obj K)) ≫
        (LM).map ((etaEvaluationModel x s).hom.app (Q.obj K)) ≫
          (moduleRemoveEta x S).hom.app ((ev R s).mapDerivedCategory.obj (Q.obj K)) := by
  have e₁ := evalSwitch_factors x S s K
  have e₂ := removeEta_factors x S (((ev R s).mapHomologicalComplex (.up ℤ)).obj K)
    ((ev R s).mapDerivedCategoryFactors.hom.app K)
  have e₃ := etaEvaluation_factors x s K
  have e₄ := (evalSwitch x S s).hom.naturality ((diagramFactors x).hom.app K)
  have e₅ := evalSwitch_factors x S s ((etaDiagram D x).obj K)
  have e₆ := diagramIso_factors x S K
  have e₇ := localizeFactors_natural x S ((etaComplex x).map
    (freeCounit.app (((ev R s).mapHomologicalComplex (.up ℤ)).obj K)))
  have e₈ := factorsNatural (ev S s) ((strictDiagramIsoModel D x S).hom.app K ≫
          ((W).mapHomologicalComplex (.up ℤ)).map ((augmentModel D).app K))
  have e₉ := strictSquare x S s K
  have h := pasteEvaluation (ev S s).mapDerivedCategory LM _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  exact (cancel_mono _).mp h

/-- The removal of décalage on a small diagram, evaluated at an object. -/
theorem diagramIso_evaluation (P : DerivedCategory (D ⥤ ModuleCat.{1} R)) :
    (ev S s).mapDerivedCategory.map ((diagramIso D x S).hom.app P) ≫
        (evalSwitch x S s).hom.app P =
      (evalSwitch x S s).hom.app ((derivedEtaDiagram D x).obj P) ≫
        (LM).map ((etaEvaluationModel x s).hom.app P) ≫
          (moduleRemoveEta x S).hom.app ((ev R s).mapDerivedCategory.obj P) := by
  let l : derivedEtaDiagram D x ⋙ LD ⋙ (ev S s).mapDerivedCategory ⟶
      (ev R s).mapDerivedCategory ⋙ LM :=
    Functor.whiskerRight (diagramIso D x S).hom (ev S s).mapDerivedCategory ≫ (evalSwitch x S s).hom
  let r : derivedEtaDiagram D x ⋙ LD ⋙ (ev S s).mapDerivedCategory ⟶
      (ev R s).mapDerivedCategory ⋙ LM :=
    Functor.whiskerLeft (derivedEtaDiagram D x) (evalSwitch x S s).hom ≫
      Functor.whiskerRight (etaEvaluationModel x s).hom LM ≫
        Functor.whiskerLeft (ev R s).mapDerivedCategory (moduleRemoveEta x S).hom
  have h : l = r := Localization.natTrans_ext Q
    (HomologicalComplex.quasiIso (D ⥤ ModuleCat.{1} R) (.up ℤ))
    (fun K => diagramIso_evaluation_Q x S s K)
  exact NatTrans.congr_app h P

end DiagramRemoval

section PastePresheaf

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

private theorem pasteSwitch (V : A ⥤ B) (L : C ⥤ B) {a₀ a₁ a₂ a₃ a₄ : A} {b₁ b₂ : B}
    {c₀ c₁ c₂ c₃ : C} (sw : a₀ ⟶ a₁) (d : V.obj a₁ ⟶ b₁) (κ : b₁ ⟶ L.obj c₁)
    (κ' : V.obj a₀ ⟶ L.obj c₀) (a : c₀ ⟶ c₁) {f : c₁ ⟶ c₂} {b₀ : B} {u : L.obj c₂ ⟶ b₀}
    {g : b₁ ⟶ b₂} {h : b₂ ⟶ b₀} {j : a₁ ⟶ a₂} {d' : V.obj a₂ ⟶ b₂} {k : a₂ ⟶ a₃}
    {h' : V.obj a₃ ⟶ b₀} {l : a₀ ⟶ a₄} {k' : a₄ ⟶ a₃} {m : c₀ ⟶ c₃} {n : c₃ ⟶ c₂}
    {κ'' : V.obj a₄ ⟶ L.obj c₃}
    (e₁ : κ ≫ L.map f ≫ u = g ≫ h) (e₂ : d ≫ g = V.map j ≫ d') (e₃ : d' ≫ h = V.map k ≫ h')
    (e₄ : sw ≫ j ≫ k = l ≫ k') (e₅ : a ≫ f = m ≫ n) (e₆ : κ' ≫ L.map m = V.map l ≫ κ'')
    (e₇ : κ'' ≫ L.map n ≫ u = V.map k' ≫ h') :
    (V.map sw ≫ d ≫ κ) ≫ L.map f ≫ u = (κ' ≫ L.map a) ≫ L.map f ≫ u := by
  have r : V.map sw ≫ V.map j ≫ V.map k = V.map l ≫ V.map k' := by
    rw [← V.map_comp, ← V.map_comp, e₄, V.map_comp]
  have r' : L.map a ≫ L.map f = L.map m ≫ L.map n := by rw [← L.map_comp, e₅, L.map_comp]
  simp only [Category.assoc]
  rw [e₁, reassoc_of% e₂, e₃, reassoc_of% r, reassoc_of% r', reassoc_of% e₆, e₇]

private theorem pasteReindex (V : A ⥤ B) {a₀ a₁ a₂ : A} {b₁ b₂ b₃ b₄ : B}
    {ρ : a₀ ⟶ a₂} {i : a₀ ⟶ a₁} {j : a₁ ⟶ a₂} {φ : V.obj a₂ ⟶ b₃} {a : V.obj a₀ ⟶ b₁}
    {b : b₁ ⟶ b₂} {g : b₁ ⟶ b₄} {a' : V.obj a₁ ⟶ b₄} {h : b₄ ⟶ b₃} {φ' : b₂ ⟶ b₃}
    (e₁ : ρ = i ≫ j) (e₂ : V.map i ≫ a' = a ≫ g)
    (e₃ : a' ≫ h = V.map j ≫ φ) (e₄ : b ≫ φ' = g ≫ h) :
    V.map ρ ≫ φ = (a ≫ b) ≫ φ' := by
  rw [Category.assoc, e₄, ← reassoc_of% e₂, e₃, e₁, V.map_comp, Category.assoc]

private theorem pasteRemoval (V : A ⥤ B) (L : C ⥤ B) {a₀ a₁ a₂ a₃ a₄ : A} {b₁ b₂ : B}
    {c₀ c₁ c₂ c₃ c₄ c₅ : C}
    {sw : a₀ ⟶ a₁} {dI : a₁ ⟶ a₂} {sw' : a₃ ≅ a₂} {ρ : a₃ ⟶ a₄}
    {κ : V.obj a₄ ⟶ L.obj c₅} {κ₀ : V.obj a₀ ⟶ L.obj c₀} {a : c₀ ⟶ c₁} {ε : c₁ ⟶ c₂}
    {β : c₂ ⟶ c₃} {m : L.obj c₃ ⟶ L.obj c₅} {κ₃ : V.obj a₃ ⟶ L.obj c₄} {r : c₄ ⟶ c₅}
    {c₆ : C} {a' : c₄ ⟶ c₆} {b : c₆ ⟶ c₅} {d₁ : V.obj a₁ ⟶ b₁} {d₂ : V.obj a₂ ⟶ b₂}
    {w : b₁ ⟶ b₂} {k₁ : b₁ ⟶ L.obj c₁} {k₂ : b₂ ⟶ L.obj c₆} {m' : L.obj c₂ ⟶ L.obj c₆}
    (e₁ : V.map ρ ≫ κ = κ₃ ≫ L.map r) (e₂ : r = a' ≫ b)
    (e₃ : V.map sw'.hom ≫ d₂ ≫ k₂ = κ₃ ≫ L.map a') (e₄ : V.map dI ≫ d₂ = d₁ ≫ w)
    (e₅ : w ≫ k₂ = k₁ ≫ L.map ε ≫ m') (e₆ : V.map sw ≫ d₁ ≫ k₁ = κ₀ ≫ L.map a)
    (e₇ : m' ≫ L.map b = L.map β ≫ m) :
    V.map (sw ≫ dI ≫ sw'.inv ≫ ρ) ≫ κ = κ₀ ≫ L.map (a ≫ ε ≫ β) ≫ m := by
  have h : V.map sw'.inv ≫ κ₃ ≫ L.map a' = d₂ ≫ k₂ := by
    rw [← e₃, ← V.map_comp_assoc, Iso.inv_hom_id, V.map_id, Category.id_comp]
  simp only [V.map_comp, L.map_comp, Category.assoc]
  rw [e₁, e₂, L.map_comp, reassoc_of% h, reassoc_of% e₄, reassoc_of% e₅, reassoc_of% e₆, e₇]

end PastePresheaf

section Presheaf

variable {R : Type 1} [CommRing R] (x : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

local notation "ev" A:max b:max =>
  Functor.obj (evaluation _ (ModuleCat A : Type 2)) b

attribute [local instance 10000] legExtendAdditive

variable {C : Type 1} [Category.{0} C] (t : Cᵒᵖ)

local notation "LM" => localizeModules x S

/-- Evaluation after enlarging the index morphisms. -/
@[expose] def upSwitch (A : Type 1) [CommRing A] :
    ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} A)).obj
        AsSmall.up).mapDerivedCategory ⋙ (ev A t).mapDerivedCategory ≅
      (ev A (AsSmall.up.obj t)).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1}
      A)).obj AsSmall.up) (ev A t)

/-- Evaluation after restricting the index morphisms. -/
@[expose] def downSwitch :
    ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
        AsSmall.down).mapDerivedCategory ⋙ (ev R (AsSmall.up.obj t)).mapDerivedCategory ≅
      (ev R t).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1}
      R)).obj AsSmall.down) (ev R (AsSmall.up.obj t))

/-- Paper: BMS Proposition 9.14, pp. 77–78. The value on an object of the presheaf décalage,
with the same formula as `GlobalComparison.presheafEtaEvaluation`. -/
@[expose] def presheafEtaEvaluationModel :
    presheafEta C R x ⋙ (ev R t).mapDerivedCategory ≅
      (ev R t).mapDerivedCategory ⋙ moduleLEta x :=
  Functor.isoWhiskerLeft (((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
      AsSmall.down).mapDerivedCategory ⋙ derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) x) (upSwitch t R) ≪≫
    Functor.isoWhiskerLeft ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
        AsSmall.down).mapDerivedCategory (etaEvaluationModel x (AsSmall.up.obj t)) ≪≫
    Functor.isoWhiskerRight (downSwitch t) (moduleLEta x)

private theorem switchRestriction_evaluation_Q (K : CochainComplex ((AsSmall.{1} Cᵒᵖ) ⥤
    ModuleCat.{1} R) ℤ) :
    (ev S t).mapDerivedCategory.map ((switchRestrictionModel x S Cᵒᵖ).hom.app (Q.obj K)) ≫
        (upSwitch t S).hom.app ((localizeOver x S (AsSmall.{1} Cᵒᵖ)).obj (Q.obj K)) ≫
          (evalSwitch x S (AsSmall.up.obj t)).hom.app (Q.obj K) =
      (evalSwitch x S t).hom.app (((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1}
          R)).obj AsSmall.up).mapDerivedCategory.obj (Q.obj K)) ≫
        (LM).map ((upSwitch t R).hom.app (Q.obj K)) := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  let WC := (Functor.whiskeringRight Cᵒᵖ _ _).obj E
  let WD := (Functor.whiskeringRight (AsSmall.{1} Cᵒᵖ) _ _).obj E
  have : PreservesFiniteLimits WC := ⟨fun _ => by infer_instance⟩
  have : PreservesFiniteLimits WD := ⟨fun _ => by infer_instance⟩
  have e₁ := evalSwitch_factors x S (AsSmall.up.obj t : (AsSmall.{1} Cᵒᵖ)) K
  have e₂ := (upSwitch t S).hom.naturality ((presheafFactors x S (AsSmall.{1} Cᵒᵖ)).hom.app K)
  have e₃ := compFactors ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj
      AsSmall.up) (ev S t) ((WD.mapHomologicalComplex (.up ℤ)).obj K)
  have e₄ : (switchRestrictionModel x S Cᵒᵖ).hom.app (Q.obj K) ≫
      ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj
          AsSmall.up).mapDerivedCategory.map ((presheafFactors x S (AsSmall.{1} Cᵒᵖ)).hom.app K) ≫
        ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj
            AsSmall.up).mapDerivedCategoryFactors.hom.app ((WD.mapHomologicalComplex (.up ℤ)).obj
            K) =
      (localizeOver x S Cᵒᵖ).map (((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1}
          R)).obj AsSmall.up).mapDerivedCategoryFactors.hom.app K) ≫
        (presheafFactors x S Cᵒᵖ).hom.app ((((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ)
            (ModuleCat.{1} R)).obj AsSmall.up).mapHomologicalComplex (.up ℤ)).obj K) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (compFactorsInv WD ((Functor.whiskeringLeft
        Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj AsSmall.up) K)).trans
      (compFactors ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
          AsSmall.up) WC K))
  have e₅ := compFactors ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
      AsSmall.up) (ev R t) K
  have e₆ := ((evalSwitch x S t).hom.naturality (((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ)
      (ModuleCat.{1} R)).obj AsSmall.up).mapDerivedCategoryFactors.hom.app K)).symm
  have e₇ := evalSwitch_factors x S t ((((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ)
      (ModuleCat.{1} R)).obj AsSmall.up).mapHomologicalComplex (.up ℤ)).obj K)
  have h := pasteSwitch (ev S t).mapDerivedCategory LM _ _ _ _ _ e₁ e₂.symm e₃ e₄ e₅ e₆ e₇
  exact (cancel_mono _).mp h

private theorem switchRestriction_evaluation (P : DerivedCategory ((AsSmall.{1} Cᵒᵖ) ⥤
    ModuleCat.{1} R)) :
    (ev S t).mapDerivedCategory.map ((switchRestrictionModel x S Cᵒᵖ).hom.app P) ≫
        (upSwitch t S).hom.app ((localizeOver x S (AsSmall.{1} Cᵒᵖ)).obj P) ≫
          (evalSwitch x S (AsSmall.up.obj t)).hom.app P =
      (evalSwitch x S t).hom.app (((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1}
          R)).obj AsSmall.up).mapDerivedCategory.obj P) ≫
        (LM).map ((upSwitch t R).hom.app P) := by
  let l : ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
      AsSmall.up).mapDerivedCategory ⋙ localizeOver x S Cᵒᵖ ⋙ (ev S t).mapDerivedCategory ⟶
      (ev R (AsSmall.up.obj t : (AsSmall.{1} Cᵒᵖ))).mapDerivedCategory ⋙ LM :=
    Functor.whiskerRight (switchRestrictionModel x S Cᵒᵖ).hom (ev S t).mapDerivedCategory ≫
      Functor.whiskerLeft (localizeOver x S (AsSmall.{1} Cᵒᵖ)) (upSwitch t S).hom ≫
        (evalSwitch x S (AsSmall.up.obj t : (AsSmall.{1} Cᵒᵖ))).hom
  let r : ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
      AsSmall.up).mapDerivedCategory ⋙ localizeOver x S Cᵒᵖ ⋙ (ev S t).mapDerivedCategory ⟶
      (ev R (AsSmall.up.obj t : (AsSmall.{1} Cᵒᵖ))).mapDerivedCategory ⋙ LM :=
    Functor.whiskerLeft ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
        AsSmall.up).mapDerivedCategory (evalSwitch x S t).hom ≫
      Functor.whiskerRight (upSwitch t R).hom LM
  have h : l = r := Localization.natTrans_ext Q
    (HomologicalComplex.quasiIso ((AsSmall.{1} Cᵒᵖ) ⥤ ModuleCat.{1} R) (.up ℤ))
    (fun K => switchRestriction_evaluation_Q x S t K)
  exact NatTrans.congr_app h P

private theorem reindex_evaluation (P : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} R)) :
    (ev R t).mapDerivedCategory.map ((reindexIsoModel Cᵒᵖ R).hom.app P) =
      (upSwitch t R).hom.app (((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1}
          R)).obj AsSmall.down).mapDerivedCategory.obj P) ≫ (downSwitch t).hom.app P := by
  let l : ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
      AsSmall.down).mapDerivedCategory ⋙ ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ)
      (ModuleCat.{1} R)).obj AsSmall.up).mapDerivedCategory ⋙ (ev R t).mapDerivedCategory ⟶
      (ev R t).mapDerivedCategory :=
    Functor.whiskerRight (reindexIsoModel Cᵒᵖ R).hom (ev R t).mapDerivedCategory
  let r : ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
      AsSmall.down).mapDerivedCategory ⋙ ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ)
      (ModuleCat.{1} R)).obj AsSmall.up).mapDerivedCategory ⋙ (ev R t).mapDerivedCategory ⟶
      (ev R t).mapDerivedCategory :=
    Functor.whiskerLeft ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
        AsSmall.down).mapDerivedCategory (upSwitch t R).hom ≫ (downSwitch t).hom
  have h : l = r := by
    refine Localization.natTrans_ext Q
      (HomologicalComplex.quasiIso (Cᵒᵖ ⥤ ModuleCat.{1} R) (.up ℤ)) (fun K => ?_)
    let iK := (((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
        AsSmall.down).mapHomologicalComplex (.up ℤ)).obj K
    have e₁ : (reindexIsoModel Cᵒᵖ R).hom.app (Q.obj K) =
        ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
            AsSmall.up).mapDerivedCategory.map (((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ
            (ModuleCat.{1} R)).obj AsSmall.down).mapDerivedCategoryFactors.hom.app K) ≫
          ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
              AsSmall.up).mapDerivedCategoryFactors.hom.app iK := by
      have c := compFactors ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
          AsSmall.down) ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
          AsSmall.up) K
      have d := Functor.mapDerivedCategoryIdIso_hom_app K
      have z : Q.map ((Functor.mapHomologicalComplexIdIso (Cᵒᵖ ⥤ ModuleCat.{1} R)
          (.up ℤ)).hom.app K) = 𝟙 _ := Q.map_id _
      exact (congrArg (_ ≫ ·) (d.trans ((congrArg (_ ≫ ·) z).trans (Category.comp_id _)))).trans c
    have e₂ := (upSwitch t R).hom.naturality (((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ
        (ModuleCat.{1} R)).obj AsSmall.down).mapDerivedCategoryFactors.hom.app K)
    have e₃ := compFactors ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj
        AsSmall.up) (ev R t) iK
    have e₄ := compFactors ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
        AsSmall.down) (ev R (AsSmall.up.obj t : (AsSmall.{1} Cᵒᵖ))) K
    apply (cancel_mono ((ev R t).mapDerivedCategoryFactors.hom.app K)).mp
    change (ev R t).mapDerivedCategory.map ((reindexIsoModel Cᵒᵖ R).hom.app (Q.obj K)) ≫ _ =
      ((upSwitch t R).hom.app (((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1}
          R)).obj AsSmall.down).mapDerivedCategory.obj (Q.obj K)) ≫
        (downSwitch t).hom.app (Q.obj K)) ≫ _
    exact pasteReindex (ev R t).mapDerivedCategory e₁ e₂ e₃ e₄
  exact NatTrans.congr_app h P

/-- Paper: BMS Proposition 9.14, pp. 77–78; Complete I.3.5.3.2, p. 103. After inverting the
parameter, the value on an object of the removal of presheaf décalage is the removal of
décalage on the value. -/
theorem presheafRemoveEta_evaluation (P : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} R)) :
    (ev S t).mapDerivedCategory.map ((presheafRemoveEta x S C).hom.app P) ≫
        (evalSwitch x S t).hom.app P =
      (evalSwitch x S t).hom.app ((presheafEta C R x).obj P) ≫
        (LM).map ((presheafEtaEvaluationModel x t).hom.app P) ≫
          (moduleRemoveEta x S).hom.app ((ev R t).mapDerivedCategory.obj P) := by
  let iP := ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj
      AsSmall.down).mapDerivedCategory.obj P
  have e₁ := (evalSwitch x S t).hom.naturality ((reindexIsoModel Cᵒᵖ R).hom.app P)
  have e₂ := reindex_evaluation t P
  have e₃ := switchRestriction_evaluation x S t iP
  have e₄ := (upSwitch t S).hom.naturality ((diagramIso (AsSmall.{1} Cᵒᵖ) x S).hom.app iP)
  have e₅ := diagramIso_evaluation x S (AsSmall.up.obj t : (AsSmall.{1} Cᵒᵖ)) iP
  have e₆ := switchRestriction_evaluation x S t ((derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) x).obj iP)
  have e₇ := ((moduleRemoveEta x S).hom.naturality ((downSwitch t).hom.app P)).symm
  exact pasteRemoval (ev S t).mapDerivedCategory LM
    (sw' := (switchRestrictionModel x S Cᵒᵖ).app iP) e₁ e₂ e₃ e₄ e₅ e₆ e₇

end Presheaf

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
