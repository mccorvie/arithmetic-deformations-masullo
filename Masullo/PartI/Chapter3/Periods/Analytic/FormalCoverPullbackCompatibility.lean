module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Pull
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Derived
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom

/-!
# Compatibility of the formal pullback with cover descent

Paper: Complete Theorem I.3.5.3.2 c3–c4, pp. 103–104; BS Theorem 17.2, pp. 117–120.
For a representably flat continuous map of sites and covering diagrams related by a
refinement, cover descent of derived global sections is compatible with the
direct image: the comparison of derived sections along the direct image, the
contravariance of the derived limit along the refinement and the restriction of
sections match descent on the two sites (`coverDescent_push`,
`coverDescent_sectionsMap`). Applied to the formal Zariski sites of compatible
integral models, this proves `FormalCoverPullbackCompatibility`. Along the way the
four unit equations `DerivedPullEq`, `SiteAdjunctionUnit`, `PullSectionsUnit` and
`SectionsPushUnit` are proved for every representably flat site map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory
open Stacks.DerivedFunctor Stacks.Cohomology.SiteCohomologyPresheaf
open Masullo.Foundations.PrismaticSite.AOmega
attribute [local instance] HasDerivedCategory.standard

section Generic

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
  (K : GrothendieckTopology B) (A : Type 1) [CommRing A] (φ : C ⥤ B)
  [φ.IsContinuous J K] [RepresentablyFlat φ]
  {I I' : Type} [SmallCategory I] [SmallCategory I'] (uJ : I ⥤ Cᵒᵖ) (uK : I' ⥤ Bᵒᵖ)
  (w : I' ⥤ I) (θ : w ⋙ uJ ⋙ φ.op ⟶ uK) {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "pre(" w ")" =>
  Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w

local instance (priority := 10000) genSheafifyJ : HasSheafify J (ModuleCat.{1} A) :=
  Stacks.ConstantSheaf.hasSheafify_moduleCat_of_univLE.{1, 0, 1, 1} J A

local instance (priority := 10000) genSheafifyK : HasSheafify K (ModuleCat.{1} A) :=
  Stacks.ConstantSheaf.hasSheafify_moduleCat_of_univLE.{1, 0, 1, 1} K A

local instance genGrothJ : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

local instance genGrothK : IsGrothendieckAbelian.{1} (Sheaf K (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K (ModuleCat.{1} A)

local instance genLimC : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance genLimB : HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance genLimAddC : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ ModuleCat.{1} A).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance genLimAddB : (lim : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ ModuleCat.{1} A).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance genPushAdditive : (φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The underived square: restriction of global sections to the cover diagram of the
target factors through the source cover diagram of the direct image. -/
theorem coverLimitIso_inv_push
    (hlimJ : ∀ P : Sheaf J (ModuleCat.{1} A), IsIso (limit.pre P.obj uJ))
    (hlimK : ∀ P : Sheaf K (ModuleCat.{1} A), IsIso (limit.pre P.obj uK))
    (G : Sheaf K (ModuleCat.{1} A)) :
    (coverLimitIso K A uK ψ hlimK).inv.app G =
      (ModuleCat.restrictScalars.{1} ψ.toRingHom).map (limit.pre G.obj φ.op) ≫
        (coverLimitIso J A uJ ψ hlimJ).inv.app
          ((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj G) ≫
        limit.pre ((coverSiteSections J A uJ ψ).obj
          ((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj G)) w ≫
        lim.map ((coverPushSections J K A φ uJ uK w θ ψ).app G) := by
  apply limit.hom_ext
  intro s
  rw [coverLimitIso_inv_app_π]
  erw [Category.assoc, Category.assoc, Category.assoc, lim_map, limMap_π, limit.pre_π_assoc,
    reassoc_of% (coverLimitIso_inv_app_π J A uJ ψ hlimJ)]
  have e : limit.π G.obj (uK.obj s) = limit.pre G.obj φ.op ≫
      limit.π (φ.op ⋙ G.obj) (uJ.obj (w.obj s)) ≫ G.obj.map (θ.app s) := by
    rw [limit.pre_π_assoc]
    exact (limit.w G.obj (θ.app s)).symm
  rw [e]
  erw [Functor.map_comp, Functor.map_comp]
  rfl

/-- The unit equation of `coverPushMap` on the homotopy category. -/
theorem coverPushMap_unit_app (X : HomotopyCategory (Sheaf K (ModuleCat.{1} A)) (.up ℤ)) :
    (pre(w)).mapDerivedCategoryFactorsh.inv.app
        (((coverSiteSections J A uJ ψ).mapHomotopyCategory (.up ℤ)).obj
          (((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).mapHomotopyCategory
            (.up ℤ)).obj X)) ≫
      (pre(w)).mapDerivedCategory.map
        (((homotopyMap (coverSiteSections J A uJ ψ)).totalRightDerivedUnit DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (.up ℤ))).app
            (((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).mapHomotopyCategory
              (.up ℤ)).obj X) ≫
          (coverDerivedSections J A uJ ψ).map
            (((homotopyMap (φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
              ).totalRightDerivedUnit DerivedCategory.Qh
                (HomotopyCategory.quasiIso _ (.up ℤ))).app X)) ≫
      (coverPushMap J K A φ uJ uK w θ ψ).app (DerivedCategory.Qh.obj X) =
    DerivedCategory.Qh.map (((pre(w)).mapHomotopyCategory (.up ℤ)).map
        ((Functor.mapHomotopyCategoryCompIso (Iso.refl
          (φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ coverSiteSections J A uJ ψ))
            (.up ℤ)).hom.app X) ≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl
          ((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ coverSiteSections J A uJ ψ) ⋙
            pre(w))) (.up ℤ)).hom.app X ≫
        (NatTrans.mapHomotopyCategory (coverPushSections J K A φ uJ uK w θ ψ) (.up ℤ)).app X) ≫
      ((homotopyMap (coverSiteSections K A uK ψ)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X := by
  have := coverPushComposite_isIso J K A φ uJ ψ
  let P := φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let SJ := coverSiteSections J A uJ ψ
  let δ := derivedComposite P SJ _ (Iso.refl (P ⋙ SJ))
  have hδ := NatTrans.congr_app (derivedComposite_unit P SJ _ (Iso.refl (P ⋙ SJ))) X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at hδ
  have h₁ : ((homotopyMap SJ).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app ((P.mapHomotopyCategory (.up ℤ)).obj X) ≫
      (totalRightDerived SJ).map (((homotopyMap P).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X) ≫
      (inv δ).app (DerivedCategory.Qh.obj X) =
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ SJ))
        (.up ℤ)).hom.app X) ≫
      ((homotopyMap (P ⋙ SJ)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X := by
    rw [NatIso.isIso_inv_app, ← Category.assoc, IsIso.comp_inv_eq, Category.assoc, hδ,
      ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
  let SK := coverSiteSections K A uK ψ
  let σ := coverPushSections J K A φ uJ uK w θ ψ
  have hp : (coverPushMap J K A φ uJ uK w θ ψ).app (DerivedCategory.Qh.obj X) =
      (pre(w)).mapDerivedCategory.map ((inv δ).app (DerivedCategory.Qh.obj X)) ≫
      (coverPostExact (P ⋙ SJ) (pre(w))).inv.app (DerivedCategory.Qh.obj X) ≫
      (coverDerivedMap σ).app (DerivedCategory.Qh.obj X) := by
    simp only [coverPushMap, NatTrans.comp_app, Functor.associator_inv_app,
      Category.id_comp]
    rfl
  have hD : ((homotopyMap ((P ⋙ SJ) ⋙ pre(w))).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
      (coverDerivedMap σ).app (DerivedCategory.Qh.obj X) =
      DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory σ (.up ℤ)).app X) ≫
      ((homotopyMap SK).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X :=
    Functor.rightDerived_fac_app _ _ _ _ _ X
  have hN := (pre(w)).mapDerivedCategoryFactorsh.hom.naturality
    ((Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ SJ)) (.up ℤ)).hom.app X)
  have hE := coverPostExact_inv_unit_app (P ⋙ SJ) (pre(w)) X
  have h₂ : ∀ {Z : DerivedCategory (I' ⥤ ModuleCat.{1} R)}
      (k : (pre(w)).mapDerivedCategory.obj ((totalRightDerived (P ⋙ SJ)).obj
        (DerivedCategory.Qh.obj X)) ⟶ Z),
      (pre(w)).mapDerivedCategory.map
        (((homotopyMap SJ).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso _ (.up ℤ))).app ((P.mapHomotopyCategory (.up ℤ)).obj X) ≫
        (totalRightDerived SJ).map (((homotopyMap P).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X)) ≫
      (pre(w)).mapDerivedCategory.map ((inv δ).app (DerivedCategory.Qh.obj X)) ≫ k =
      (pre(w)).mapDerivedCategory.map (DerivedCategory.Qh.map
        ((Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ SJ)) (.up ℤ)).hom.app X)) ≫
      (pre(w)).mapDerivedCategory.map (((homotopyMap (P ⋙ SJ)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X) ≫ k := by
    intro Z k
    rw [← Functor.map_comp_assoc, Category.assoc, h₁, Functor.map_comp_assoc]
  rw [hp]
  erw [h₂]
  erw [reassoc_of% hE, hD]
  erw [reassoc_of% hN, Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- The homotopy-level square behind the push compatibility of cover descent. -/
theorem coverDescent_push_homotopy
    (hlimJ : ∀ P : Sheaf J (ModuleCat.{1} A), IsIso (limit.pre P.obj uJ))
    (hlimK : ∀ P : Sheaf K (ModuleCat.{1} A), IsIso (limit.pre P.obj uK))
    (X : HomotopyCategory (Sheaf K (ModuleCat.{1} A)) (.up ℤ)) :
    letI : φ.op.Initial := initial_of_representablyCoflat _
    (Functor.mapHomotopyCategoryCompIso (Iso.refl ((sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim) ⋙
        ModuleCat.restrictScalars.{1} ψ.toRingHom)) (.up ℤ)).hom.app
        X ≫
      (Functor.mapHomotopyCategoryCompIso (coverLimitIso K A uK ψ hlimK) (.up ℤ)).inv.app
        X =
    ((ModuleCat.restrictScalars.{1} ψ.toRingHom).mapHomotopyCategory (.up ℤ)).map
        ((Functor.mapHomotopyCategoryCompIso
          (Functor.isoWhiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso φ.op) :
            φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙
              (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) ≅
              (sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim)) (.up ℤ)).inv.app
          X) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl ((sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) ⋙
        ModuleCat.restrictScalars.{1} ψ.toRingHom)) (.up ℤ)).hom.app
        (((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).mapHomotopyCategory (.up ℤ)).obj
          X) ≫
      (Functor.mapHomotopyCategoryCompIso (coverLimitIso J A uJ ψ hlimJ) (.up ℤ)).inv.app
        (((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).mapHomotopyCategory (.up ℤ)).obj
          X) ≫
      (NatTrans.mapHomotopyCategory (coverRestrict w : (lim : (I ⥤ ModuleCat.{1} R) ⥤ _) ⟶ _)
        (.up ℤ)).app
        (((coverSiteSections J A uJ ψ).mapHomotopyCategory (.up ℤ)).obj
          (((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).mapHomotopyCategory (.up ℤ)).obj
            X)) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (pre(w) ⋙ lim)) (.up ℤ)).inv.app
        (((coverSiteSections J A uJ ψ).mapHomotopyCategory (.up ℤ)).obj
          (((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).mapHomotopyCategory (.up ℤ)).obj
            X)) ≫
      ((lim : (I' ⥤ ModuleCat.{1} R) ⥤ _).mapHomotopyCategory (.up ℤ)).map
        (((pre(w)).mapHomotopyCategory (.up ℤ)).map
          ((Functor.mapHomotopyCategoryCompIso (Iso.refl
            (φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ coverSiteSections J A uJ ψ))
              (.up ℤ)).hom.app X) ≫
          (Functor.mapHomotopyCategoryCompIso (Iso.refl
            ((φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ coverSiteSections J A uJ ψ) ⋙
              pre(w))) (.up ℤ)).hom.app X ≫
          (NatTrans.mapHomotopyCategory (coverPushSections J K A φ uJ uK w θ ψ) (.up ℤ)).app
            X) := by
  let : φ.op.Initial := initial_of_representablyCoflat _
  obtain ⟨X₀⟩ := X
  refine (Functor.map_comp (HomotopyCategory.quotient _ (.up ℤ)) _ _).symm.trans ?_
  let Pf := φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let SJ := coverSiteSections J A uJ ψ
  let ρ := ModuleCat.restrictScalars.{1} ψ.toRingHom
  let Y₀ := (SJ.mapHomologicalComplex (.up ℤ)).obj ((Pf.mapHomologicalComplex (.up ℤ)).obj X₀)
  have key : (Functor.mapHomologicalComplexCompIso
        (Iso.refl ((sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim) ⋙ ρ)) (.up ℤ)).hom.app X₀ ≫
      (Functor.mapHomologicalComplexCompIso (coverLimitIso K A uK ψ hlimK) (.up ℤ)).inv.app X₀ =
    (ρ.mapHomologicalComplex (.up ℤ)).map
        ((Functor.mapHomologicalComplexCompIso
          (Functor.isoWhiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso φ.op) :
            Pf ⋙ (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) ≅
              (sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim)) (.up ℤ)).inv.app X₀) ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl ((sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) ⋙
        ρ)) (.up ℤ)).hom.app ((Pf.mapHomologicalComplex (.up ℤ)).obj X₀) ≫
      (Functor.mapHomologicalComplexCompIso (coverLimitIso J A uJ ψ hlimJ) (.up ℤ)).inv.app
        ((Pf.mapHomologicalComplex (.up ℤ)).obj X₀) ≫
      (NatTrans.mapHomologicalComplex (coverRestrict w : (lim : (I ⥤ ModuleCat.{1} R) ⥤ _) ⟶ _)
        (.up ℤ)).app Y₀ ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (pre(w) ⋙ lim)) (.up ℤ)).inv.app Y₀ ≫
      ((lim : (I' ⥤ ModuleCat.{1} R) ⥤ _).mapHomologicalComplex (.up ℤ)).map
        (((pre(w)).mapHomologicalComplex (.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Pf ⋙ SJ)) (.up ℤ)).hom.app X₀) ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl ((Pf ⋙ SJ) ⋙ pre(w)))
            (.up ℤ)).hom.app X₀ ≫
          (NatTrans.mapHomologicalComplex (coverPushSections J K A φ uJ uK w θ ψ)
            (.up ℤ)).app X₀) := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplexCompIso_hom_app_f,
      Functor.mapHomologicalComplexCompIso_inv_app_f, Functor.mapHomologicalComplex_map_f,
      Iso.refl_hom, NatTrans.id_app]
    rw [coverLimitIso_inv_push J K A φ uJ uK w θ ψ hlimJ hlimK]
    erw [Category.id_comp]
  refine (congrArg (HomotopyCategory.quotient _ (.up ℤ)).map key).trans ?_
  simp only [Functor.map_comp]
  rfl

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Cover descent is compatible with direct
image: descent over the target cover factors through the derived sections of the
direct image, the contravariance of the derived limit along the refinement, and the
restriction of sections. -/
theorem coverDescent_push
    (hlanJ : PreservesFiniteLimits (uJ.lan : (I ⥤ (ModuleCat.{1} A)) ⥤ (Cᵒᵖ ⥤ (ModuleCat.{1} A))))
    (hlimJ : ∀ P : Sheaf J (ModuleCat.{1} A), IsIso (limit.pre P.obj uJ))
    (hlanK : PreservesFiniteLimits (uK.lan : (I' ⥤ (ModuleCat.{1} A)) ⥤ (Bᵒᵖ ⥤ (ModuleCat.{1} A))))
    (hlimK : ∀ P : Sheaf K (ModuleCat.{1} A), IsIso (limit.pre P.obj uK))
    (N : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    (coverDescent K A uK ψ hlanK hlimK).hom.app N =
      (ModuleCat.restrictScalars.{1} ψ.toRingHom).mapDerivedCategory.map
          ((PullbackFinal.sectionsPush J K A φ).hom.app N) ≫
        (coverDescent J A uJ ψ hlanJ hlimJ).hom.app ((derivedPush J K A φ).obj N) ≫
        (coverDerivedLimitPull R w).app
          ((coverDerivedSections J A uJ ψ).obj ((derivedPush J K A φ).obj N)) ≫
        (coverDerivedLimit I' R).map ((coverPushMap J K A φ uJ uK w θ ψ).app N) := by
  let ρ := ModuleCat.restrictScalars.{1} ψ.toRingHom
  let ΓK := sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim
  let eK := eqToIso (RΓ_def K A)
  let τ₁ : totalRightDerived ΓK ⋙ ρ.mapDerivedCategory ⟶
      coverDerivedSections K A uK ψ ⋙ coverDerivedLimit I' R :=
    Functor.whiskerRight eK.inv _ ≫ (coverDescent K A uK ψ hlanK hlimK).hom
  let τ₂ : totalRightDerived ΓK ⋙ ρ.mapDerivedCategory ⟶
      coverDerivedSections K A uK ψ ⋙ coverDerivedLimit I' R :=
    Functor.whiskerRight eK.inv _ ≫
      Functor.whiskerRight (PullbackFinal.sectionsPush J K A φ).hom _ ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (derivedPush J K A φ) (coverDescent J A uJ ψ hlanJ hlimJ).hom ≫
      Functor.whiskerLeft (derivedPush J K A φ)
        (Functor.whiskerLeft (coverDerivedSections J A uJ ψ) (coverDerivedLimitPull R w)) ≫
      Functor.whiskerRight (coverPushMap J K A φ uJ uK w θ ψ) (coverDerivedLimit I' R)
  have hτ : τ₁ = τ₂ := by
    have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap ΓK) ρ.mapDerivedCategory
    refine Functor.rightDerived_ext _
      (totalRightDerivedCompUnit (homotopyMap ΓK) ρ.mapDerivedCategory)
      (HomotopyCategory.quasiIso _ (.up ℤ)) _ τ₁ τ₂ ?_
    ext X
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      totalRightDerivedCompUnit_app, Functor.associator_hom_app, Category.id_comp, τ₁, τ₂]
    let Pf := φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let SJ := coverSiteSections J A uJ ψ
    let ΓJ := sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim
    let eJ := eqToIso (RΓ_def J A)
    let βP :=
      ((homotopyMap Pf).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X
    let : φ.op.Initial := initial_of_representablyCoflat _
    let tI : Pf ⋙ ΓJ ≅ ΓK :=
      Functor.isoWhiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso φ.op)
    have hS0 := PullbackFinal.sectionsPush_unit_app J K A φ X
    have hS :
        ((homotopyMap ΓK).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
        eK.inv.app (Qh.obj X) ≫ (PullbackFinal.sectionsPush J K A φ).hom.app (Qh.obj X) =
        Qh.map ((Functor.mapHomotopyCategoryCompIso tI (.up ℤ)).inv.app X) ≫
        ((homotopyMap ΓJ).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app
          ((Pf.mapHomotopyCategory (.up ℤ)).obj X) ≫
        eJ.inv.app (Qh.obj ((Pf.mapHomotopyCategory (.up ℤ)).obj X)) ≫ (RΓ J A).map βP := by
      refine (cancel_mono (eJ.hom.app ((derivedPush J K A φ).obj (Qh.obj X)))).1 ?_
      simp only [Category.assoc]
      erw [hS0, Category.assoc, Category.assoc, Category.assoc, ← eJ.inv.naturality_assoc βP,
        Iso.inv_hom_id_app, Category.comp_id]
      rfl
    have hS₂ :
        (((homotopyMap ΓK).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
        eK.inv.app (Qh.obj X)) ≫ (PullbackFinal.sectionsPush J K A φ).hom.app (Qh.obj X) =
        Qh.map ((Functor.mapHomotopyCategoryCompIso tI (.up ℤ)).inv.app X) ≫
        (((homotopyMap ΓJ).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app
          ((Pf.mapHomotopyCategory (.up ℤ)).obj X) ≫
        eJ.inv.app (Qh.obj ((Pf.mapHomotopyCategory (.up ℤ)).obj X))) ≫ (RΓ J A).map βP := by
      rw [Category.assoc, hS, Category.assoc]
    have hDJ := (coverDescent J A uJ ψ hlanJ hlimJ).hom.naturality βP
    have hUJ := coverDescent_unit_app J A uJ ψ hlanJ hlimJ ((Pf.mapHomotopyCategory (.up ℤ)).obj X)
    erw [← Functor.map_comp_assoc, coverDescent_unit_app K A uK ψ hlanK hlimK X]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hS₂]
    erw [Functor.map_comp ρ.mapDerivedCategory, Functor.map_comp ρ.mapDerivedCategory,
      Category.assoc, Category.assoc]
    erw [reassoc_of% hDJ, reassoc_of% hUJ]
    let SK := coverSiteSections K A uK ψ
    let Y := (SJ.mapHomotopyCategory (.up ℤ)).obj ((Pf.mapHomotopyCategory (.up ℤ)).obj X)
    let βSJ := ((homotopyMap SJ).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app
      ((Pf.mapHomotopyCategory (.up ℤ)).obj X)
    let βl := (homotopyMap (lim : (I ⥤ ModuleCat.{1} R) ⥤ _)).totalRightDerivedUnit Qh
      (HomotopyCategory.quasiIso _ (.up ℤ))
    let βl' := (homotopyMap (lim : (I' ⥤ ModuleCat.{1} R) ⥤ _)).totalRightDerivedUnit Qh
      (HomotopyCategory.quasiIso _ (.up ℤ))
    have hPN : ∀ {Z : DerivedCategory (ModuleCat.{1} R)}
        (k : (coverDerivedLimit I' R).obj ((pre(w)).mapDerivedCategory.obj
          ((coverDerivedSections J A uJ ψ).obj ((derivedPush J K A φ).obj (Qh.obj X)))) ⟶ Z),
        (coverDerivedLimit I R).map βSJ ≫
          (coverDerivedLimit I R).map ((coverDerivedSections J A uJ ψ).map βP) ≫
          (coverDerivedLimitPull R w).app
            ((coverDerivedSections J A uJ ψ).obj ((derivedPush J K A φ).obj (Qh.obj X))) ≫ k =
        (coverDerivedLimitPull R w).app (Qh.obj Y) ≫
          (coverDerivedLimit I' R).map ((pre(w)).mapDerivedCategory.map
            (βSJ ≫ (coverDerivedSections J A uJ ψ).map βP)) ≫ k := by
      intro Z k
      erw [← Functor.map_comp_assoc]
      exact (coverDerivedLimitPull R w).naturality_assoc _ k
    have hPU := NatTrans.congr_app (coverDerivedLimitPull_fac R w) Y
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, coverPullUnit, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp] at hPU
    have hTail : βl'.app (((pre(w)).mapHomotopyCategory (.up ℤ)).obj Y) ≫
        (Functor.whiskerRight (pre(w)).mapDerivedCategoryFactorsh.inv (coverDerivedLimit I' R) ≫
          (Functor.associator DerivedCategory.Qh (pre(w)).mapDerivedCategory
            (coverDerivedLimit I' R)).hom).app Y ≫
        (coverDerivedLimit I' R).map ((pre(w)).mapDerivedCategory.map
          (βSJ ≫ (coverDerivedSections J A uJ ψ).map βP)) ≫
        (coverDerivedLimit I' R).map ((coverPushMap J K A φ uJ uK w θ ψ).app (Qh.obj X)) =
        Qh.map (((lim : (I' ⥤ ModuleCat.{1} R) ⥤ _).mapHomotopyCategory (.up ℤ)).map
          (((pre(w)).mapHomotopyCategory (.up ℤ)).map
            ((Functor.mapHomotopyCategoryCompIso (Iso.refl (Pf ⋙ SJ)) (.up ℤ)).hom.app X) ≫
          (Functor.mapHomotopyCategoryCompIso (Iso.refl ((Pf ⋙ SJ) ⋙ pre(w))) (.up ℤ)).hom.app X ≫
          (NatTrans.mapHomotopyCategory (coverPushSections J K A φ uJ uK w θ ψ) (.up ℤ)).app X)) ≫
        βl'.app ((SK.mapHomotopyCategory (.up ℤ)).obj X) ≫
        (coverDerivedLimit I' R).map
          (((homotopyMap SK).totalRightDerivedUnit Qh
            (HomotopyCategory.quasiIso _ (.up ℤ))).app X) := by
      erw [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
        Category.comp_id
          ((coverDerivedLimit I' R).map ((pre(w)).mapDerivedCategoryFactorsh.inv.app Y))]
      erw [← Functor.map_comp, ← Functor.map_comp, coverPushMap_unit_app J K A φ uJ uK w θ ψ X,
        Functor.map_comp]
      exact (βl'.naturality_assoc _ _).symm
    have hρN :=
      (ModuleCat.restrictScalars.{1} ψ.toRingHom).mapDerivedCategoryFactorsh.hom.naturality
      ((Functor.mapHomotopyCategoryCompIso tI (.up ℤ)).inv.app X)
    erw [Category.assoc, Category.assoc, Category.assoc]
    erw [hPN, reassoc_of% hPU]
    erw [hTail]
    erw [reassoc_of% hρN]
    have hQ : Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl (ΓK ⋙ ρ)) (.up ℤ)).hom.app X ≫
        (Functor.mapHomotopyCategoryCompIso (coverLimitIso K A uK ψ hlimK) (.up ℤ)).inv.app X) =
        Qh.map ((ρ.mapHomotopyCategory (.up ℤ)).map
          ((Functor.mapHomotopyCategoryCompIso tI (.up ℤ)).inv.app X)) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl (ΓJ ⋙ ρ)) (.up ℤ)).hom.app
            ((Pf.mapHomotopyCategory (.up ℤ)).obj X) ≫
          (Functor.mapHomotopyCategoryCompIso (coverLimitIso J A uJ ψ hlimJ) (.up ℤ)).inv.app
            ((Pf.mapHomotopyCategory (.up ℤ)).obj X)) ≫
        Qh.map ((NatTrans.mapHomotopyCategory
          (coverRestrict w : (lim : (I ⥤ ModuleCat.{1} R) ⥤ _) ⟶ _)
          (.up ℤ)).app Y) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl (pre(w) ⋙ lim)) (.up ℤ)).inv.app Y) ≫
        Qh.map (((lim : (I' ⥤ ModuleCat.{1} R) ⥤ _).mapHomotopyCategory (.up ℤ)).map
          (((pre(w)).mapHomotopyCategory (.up ℤ)).map
            ((Functor.mapHomotopyCategoryCompIso (Iso.refl (Pf ⋙ SJ)) (.up ℤ)).hom.app X) ≫
          (Functor.mapHomotopyCategoryCompIso (Iso.refl ((Pf ⋙ SJ) ⋙ pre(w))) (.up ℤ)).hom.app X ≫
          (NatTrans.mapHomotopyCategory (coverPushSections J K A φ uJ uK w θ ψ)
            (.up ℤ)).app X)) := by
      rw [coverDescent_push_homotopy J K A φ uJ uK w θ ψ hlimJ hlimK X]
      simp only [Functor.map_comp, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        Functor.map_comp]
      rfl
    erw [reassoc_of% hQ]
    rfl
  have h := NatTrans.congr_app hτ N
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, τ₁, τ₂] at h
  exact (cancel_epi _).1 h

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Cover descent turns the global sections
map of a coefficient map into a direct image into the derived limit of the
reindexed sections map followed by restriction of sections. -/
theorem coverDescent_sectionsMap
    (hlanJ : PreservesFiniteLimits (uJ.lan : (I ⥤ (ModuleCat.{1} A)) ⥤ (Cᵒᵖ ⥤ (ModuleCat.{1} A))))
    (hlimJ : ∀ P : Sheaf J (ModuleCat.{1} A), IsIso (limit.pre P.obj uJ))
    (hlanK : PreservesFiniteLimits (uK.lan : (I' ⥤ (ModuleCat.{1} A)) ⥤ (Bᵒᵖ ⥤ (ModuleCat.{1} A))))
    (hlimK : ∀ P : Sheaf K (ModuleCat.{1} A), IsIso (limit.pre P.obj uK))
    {M : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (t : M ⟶ (derivedPush J K A φ).obj N) :
    (ModuleCat.restrictScalars.{1} ψ.toRingHom).mapDerivedCategory.map
        (PullbackFinal.sectionsMap J K A φ t) ≫ (coverDescent K A uK ψ hlanK hlimK).hom.app N =
      (coverDescent J A uJ ψ hlanJ hlimJ).hom.app M ≫
        (coverDerivedLimitPull R w).app ((coverDerivedSections J A uJ ψ).obj M) ≫
        (coverDerivedLimit I' R).map ((pre(w)).mapDerivedCategory.map
          ((coverDerivedSections J A uJ ψ).map t) ≫ (coverPushMap J K A φ uJ uK w θ ψ).app N) := by
  rw [coverDescent_push J K A φ uJ uK w θ ψ hlanJ hlimJ hlanK hlimK N]
  simp only [PullbackFinal.sectionsMap, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (ModuleCat.restrictScalars.{1} ψ.toRingHom).mapDerivedCategory
    ((PullbackFinal.sectionsPush J K A φ).inv.app N), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  erw [reassoc_of% ((coverDescent J A uJ ψ hlanJ hlimJ).hom.naturality t)]
  erw [reassoc_of% ((coverDerivedLimitPull R w).naturality ((coverDerivedSections J A uJ ψ).map t))]

end Generic

end Masullo.Foundations.PrismaticSite

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

section Units

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]

/-- The derived inverse image of a representably flat site map is the functor
induced by the exact sheaf pullback. -/
theorem derivedPullEq_of_flat : DerivedPullEq J K A u :=
  derivedPull_eq J K A u

/-- The unit equation of the derived site adjunction holds. -/
theorem siteAdjunctionUnit_of_flat :
    SiteAdjunctionUnit J K A u (derivedPullEq_of_flat J K A u) :=
  fun X => siteAdjunction_unit_app J K A u X

/-- The unit equation of the pullback of derived sections holds. -/
theorem pullSectionsUnit_of_flat :
    PullSectionsUnit J K A u (derivedPullEq_of_flat J K A u) :=
  fun X => pullSections_unit_app J K A u X

/-- The unit equation of the direct-image comparison of derived sections holds. -/
theorem sectionsPushUnit_of_flat : SectionsPushUnit J K A u :=
  fun X => PullbackFinal.sectionsPush_unit_app J K A u X

end Units

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.DerivedFunctor
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.PrismaticSite PullbackClosure
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory


/-- Paper: Complete Theorem I.3.5.3.2 c3–c4, pp. 103–104; BS Theorem 17.2. The
pullback on formal sections is compatible with descent along the coherent cover
diagrams. -/
theorem formalCoverPullbackCompatibility {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    FormalCoverPullbackCompatibility c := by
  intro X Y f V U r D E v ha hπ
  have h : (formalPullSections (ULift.{1} (Ainf c)) v ha).app (AΩ_formal c E.atlas) =
      PullbackFinal.sectionsMap (formalZariski E.a) (formalZariski D.a) (ULift.{1} (Ainf c))
        (formalOpenMap v ha)
        ((formalPullAdjunction (ULift.{1} (Ainf c)) v ha).unit.app (AΩ_formal c E.atlas)) := by
    rw [formalPullSections_eq, formalPullAdjunction_eq]
    exact ProperPullback.pullSections_eq_sectionsMap_unit _ _ _ _
      (ProperPullback.derivedPullEq_of_flat _ _ _ _)
      (ProperPullback.siteAdjunctionUnit_of_flat _ _ _ _)
      (ProperPullback.pullSectionsUnit_of_flat _ _ _ _)
      (ProperPullback.sectionsPushUnit_of_flat _ _ _ _) _
  rw [PullbackFinal.formalSections_pullback_eq c D.atlas E.atlas v ha h,
    formalCoverDescent_eq, formalCoverDescent_eq]
  exact coverDescent_sectionsMap (formalZariski E.a) (formalZariski D.a) (ULift.{1} (Ainf c))
    (formalOpenMap v ha) (formalCoverFun c Y U E) (formalCoverFun c X V D) r.reindex
    (formalCoverRefinement c f r D E v ha hπ) (ULift.ringEquiv (R := Ainf c)).symm
    (formalCover_exactLan c Y U E) (fun P => limit_formal c Y U E P)
    (formalCover_exactLan c X V D) (fun P => limit_formal c X V D P) _

end Masullo.Foundations.PrismaticSite.AOmega
