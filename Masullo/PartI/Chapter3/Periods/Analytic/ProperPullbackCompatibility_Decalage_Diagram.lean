module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Completion_Adj
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback
public import StacksFrontier.Algebra.Homology.DerivedCategory.PostcomposedTotalRightDerivedOfIso
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactDerivedHomologyComposition

/-!
# Diagram localization, retraction, and reindexing mirrors (Strip 1a-i)

Provides:
1. Unit and counit factorizations for `exactLeftAdjunctionModel`, equality of `siteAdjunction`
   with `exactLeftAdjunctionModel` from `SiteAdjunctionUnit`, and `retractionModel_eq_counit`.
2. Public mirrors of `InvertMu.diagramIso`, `InvertMu.sheafIso`, `derivedEtaReindex`,
   `sectionsReindex`, and `presheafEtaReindex`, together with their exposure predicates.
3. Compatibility of `diagramIsoModel` with `derivedEtaReindexModel` (`diagramIsoModel_reindex`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.DerivedFunctor Stacks.Cohomology.SiteCohomologyPresheaf
open Masullo.ADI.Scholze

attribute [local instance] HasDerivedCategory.standard

/-! ### Section 1: `exactLeftAdjunctionModel` unit/counit, `derivedNatTrans`, `retractionModel` -/

section ExactAdjUnb

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]

/-- Unit factorization of `exactLeftAdjunctionModel` on `DerivedCategory.Qh.obj K`. -/
theorem exactLeftAdjunctionModel_unit_app_Qh [IsGrothendieckAbelian.{1} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (a : L ⊣ R)
    (K : HomotopyCategory C (.up ℤ)) :
    (exactLeftAdjunctionModel L R a).unit.app (DerivedCategory.Qh.obj K) ≫
        (totalRightDerived R).map (L.mapDerivedCategoryFactorsh.hom.app K) =
      DerivedCategory.Qh.map ((a.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app K) ≫
        ((homotopyMap R).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso D (.up ℤ))).app ((L.mapHomotopyCategory (.up ℤ)).obj K) := by
  let H := homotopyMap R
  let V := HomotopyCategory.quasiIso C (.up ℤ)
  let W := HomotopyCategory.quasiIso D (.up ℤ)
  let α := L.mapDerivedCategoryFactorsh
  let β := H.totalRightDerivedUnit DerivedCategory.Qh W
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
  have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
    isRightDerivedFunctor_totalRightDerived_comp H L.mapDerivedCategory
  exact Adjunction.derivedη_fac_app (a.mapHomotopyCategoryAdjunction (.up ℤ)) V α.hom β K

/-- Counit factorization of `exactLeftAdjunctionModel` on `DerivedCategory.Qh.obj K`. -/
theorem exactLeftAdjunctionModel_counit_app_Qh [IsGrothendieckAbelian.{1} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (a : L ⊣ R)
    (K : HomotopyCategory D (.up ℤ)) :
    L.mapDerivedCategory.map (((homotopyMap R).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso D (.up ℤ))).app K) ≫
        (exactLeftAdjunctionModel L R a).counit.app (DerivedCategory.Qh.obj K) =
      L.mapDerivedCategoryFactorsh.hom.app ((R.mapHomotopyCategory (.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((a.mapHomotopyCategoryAdjunction (.up ℤ)).counit.app K) := by
  let H := homotopyMap R
  let V := HomotopyCategory.quasiIso C (.up ℤ)
  let W := HomotopyCategory.quasiIso D (.up ℤ)
  let α := L.mapDerivedCategoryFactorsh
  let β := H.totalRightDerivedUnit DerivedCategory.Qh W
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
  have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
    isRightDerivedFunctor_totalRightDerived_comp H L.mapDerivedCategory
  exact Adjunction.derivedε_fac_app (a.mapHomotopyCategoryAdjunction (.up ℤ)) W α.hom β K

/-- A natural transformation between exact functors induces one on unbounded derived categories. -/
@[expose] def derivedNatTrans (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G) :
    F.mapDerivedCategory ⟶ G.mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    (DerivedCategory.Q ⋙ F.mapDerivedCategory) (DerivedCategory.Q ⋙ G.mapDerivedCategory) _ _
    (F.mapDerivedCategoryFactors.hom ≫
      Functor.whiskerRight (NatTrans.mapHomologicalComplex τ (.up ℤ)) DerivedCategory.Q ≫
      G.mapDerivedCategoryFactors.inv)

/-- Evaluation of `derivedNatTrans` on `DerivedCategory.Q.obj K`. -/
theorem derivedNatTrans_app_Q (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G)
    (K : CochainComplex C ℤ) :
    (derivedNatTrans F G τ).app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) ≫
        G.mapDerivedCategoryFactors.inv.app K := by
  dsimp only [derivedNatTrans]
  rw [Localization.liftNatTrans_app]
  simp only [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, NatTrans.comp_app, Functor.whiskerRight_app]

private theorem mapDerivedCategoryFactorsh_hom_app_quot'
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex C ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient C (.up ℤ)).obj K) =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app K ≫
        (DerivedCategory.quotientCompQhIso D).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [Functor.mapDerivedCategoryFactorsh_hom_app]
  have hlift : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K = 𝟙 _ := by
    rw [← cancel_epi ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app K),
      Iso.hom_inv_id_app, Functor.mapHomotopyCategoryFactors_hom_app, Category.id_comp]
    rfl
  rw [hlift]
  erw [DerivedCategory.Qh.map_id, Category.comp_id]

/-- Evaluation of `derivedNatTrans` on `DerivedCategory.Qh.obj K`. -/
theorem derivedNatTrans_app_Qh (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G)
    (K : HomotopyCategory C (.up ℤ)) :
    (derivedNatTrans F G τ).app (DerivedCategory.Qh.obj K) =
      F.mapDerivedCategoryFactorsh.hom.app K ≫
        DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory τ (.up ℤ)).app K) ≫
        G.mapDerivedCategoryFactorsh.inv.app K := by
  obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have hQ := derivedNatTrans_app_Q F G τ X
  have hnat := (derivedNatTrans F G τ).naturality ((DerivedCategory.quotientCompQhIso C).hom.app X)
  have hfacF := mapDerivedCategoryFactorsh_hom_app_quot' F X
  have hfacG : G.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.quotient C (.up ℤ)).obj X) =
      (DerivedCategory.quotientCompQhIso D).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj X) ≫
        G.mapDerivedCategoryFactors.inv.app X ≫
        G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).inv.app X) := by
    have h := mapDerivedCategoryFactorsh_hom_app_quot' G X
    rw [← cancel_epi (G.mapDerivedCategoryFactorsh.hom.app _), Iso.hom_inv_id_app,
      ← cancel_mono (G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app X)),
      Category.id_comp]
    simp only [Category.assoc]
    rw [← G.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, G.mapDerivedCategory.map_id]
    erw [Category.comp_id]
    rw [← Category.assoc (G.mapDerivedCategoryFactorsh.hom.app _), h]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [hfacF, hfacG]
  simp only [Category.assoc]
  erw [← DerivedCategory.quotientCompQhIso_inv_naturality_assoc, Iso.inv_hom_id_app_assoc]
  rw [← cancel_mono (G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app X))]
  simp only [Category.assoc]
  rw [← G.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, G.mapDerivedCategory.map_id]
  erw [Category.comp_id, ← hnat, hQ]

/-- Public mirror of `InvertMu.retraction`. -/
@[expose] def retractionModel [IsGrothendieckAbelian.{1} C]
    (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ⋙ G ≅ 𝟭 C) :
    totalRightDerived F ⋙ G.mapDerivedCategory ≅ 𝟭 _ := by
  let W := HomotopyCategory.quasiIso C (.up ℤ)
  let H := 𝟭 C
  have := Functor.isRightDerivedFunctor_of_inverts W H.mapDerivedCategory
    H.mapDerivedCategoryFactorsh
  exact totalRightDerivedMapDerivedCategoryIsoOfIso F G H e ≪≫
    Functor.rightDerivedUnique (totalRightDerived H) H.mapDerivedCategory
      ((homotopyMap H).totalRightDerivedUnit DerivedCategory.Qh W)
      H.mapDerivedCategoryFactorsh.inv W ≪≫ Functor.mapDerivedCategoryIdIso C

/-- When `a : L ⊣ R` has invertible counit `e : R ⋙ L ≅ 𝟭 D`, `retractionModel` recovers the
counit of `exactLeftAdjunctionModel L R a`. -/
theorem retractionModel_eq_counit [IsGrothendieckAbelian.{1} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (a : L ⊣ R) [IsIso a.counit] :
    (retractionModel R L (asIso a.counit)).hom = (exactLeftAdjunctionModel L R a).counit := by
  let W := HomotopyCategory.quasiIso D (.up ℤ)
  have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
      (totalRightDerivedCompUnit (homotopyMap R) L.mapDerivedCategory) W :=
    isRightDerivedFunctor_totalRightDerived_comp (homotopyMap R) L.mapDerivedCategory
  apply Functor.rightDerived_ext (totalRightDerived R ⋙ L.mapDerivedCategory)
    (totalRightDerivedCompUnit (homotopyMap R) L.mapDerivedCategory) W
  apply NatTrans.ext
  funext K
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, totalRightDerivedCompUnit,
    Functor.whiskerRight_app, Functor.associator_hom_app]
  rw [Category.comp_id, exactLeftAdjunctionModel_counit_app_Qh L R a K]
  dsimp only [retractionModel, Iso.trans_hom, NatTrans.comp_app]
  rw [← Category.assoc]
  have h1 : (totalRightDerivedCompUnit (homotopyMap R) L.mapDerivedCategory).app K ≫
      (totalRightDerivedMapDerivedCategoryIsoOfIso R L (𝟭 D) (asIso a.counit)).hom.app
        (DerivedCategory.Qh.obj K) =
      (mapDerivedCategorySourceIsoOfIso R L (𝟭 D) (asIso a.counit)).hom.app K ≫
        ((homotopyMap (𝟭 D)).totalRightDerivedUnit DerivedCategory.Qh W).app K := by
    dsimp only [totalRightDerivedMapDerivedCategoryIsoOfIso]
    rw [Functor.rightDerivedNatIso_hom]
    exact Functor.rightDerivedNatTrans_app _ _ _ _ _ _ K
  have h1' : L.mapDerivedCategory.map (((homotopyMap R).totalRightDerivedUnit DerivedCategory.Qh
          W).app K) ≫
      (totalRightDerivedMapDerivedCategoryIsoOfIso R L (𝟭 D) (asIso a.counit)).hom.app
        (DerivedCategory.Qh.obj K) =
      L.mapDerivedCategoryFactorsh.hom.app ((R.mapHomotopyCategory (.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso (asIso a.counit) (.up ℤ)).hom.app K) ≫
        ((homotopyMap (𝟭 D)).totalRightDerivedUnit DerivedCategory.Qh W).app K := by
    simpa only [totalRightDerivedCompUnit, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Category.comp_id, mapDerivedCategorySourceIsoOfIso,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Category.assoc] using h1
  rw [← Category.assoc, h1', Category.assoc, Category.assoc]
  have : (𝟭 D).mapDerivedCategory.IsRightDerivedFunctor (𝟭 D).mapDerivedCategoryFactorsh.inv W :=
    Functor.isRightDerivedFunctor_of_inverts W (𝟭 D).mapDerivedCategory
      (𝟭 D).mapDerivedCategoryFactorsh
  have h2 : ((homotopyMap (𝟭 D)).totalRightDerivedUnit DerivedCategory.Qh W).app K ≫
      (Functor.rightDerivedUnique (totalRightDerived (𝟭 D)) (𝟭 D).mapDerivedCategory
        ((homotopyMap (𝟭 D)).totalRightDerivedUnit DerivedCategory.Qh W)
        (𝟭 D).mapDerivedCategoryFactorsh.inv W).hom.app (DerivedCategory.Qh.obj K) =
      (𝟭 D).mapDerivedCategoryFactorsh.inv.app K := by
    rw [Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom]
    simpa only [Iso.refl_hom, NatTrans.id_app, Category.id_comp] using
      Functor.rightDerivedNatTrans_app (totalRightDerived (𝟭 D)) (𝟭 D).mapDerivedCategory
        ((homotopyMap (𝟭 D)).totalRightDerivedUnit DerivedCategory.Qh W)
        (𝟭 D).mapDerivedCategoryFactorsh.inv W (𝟙 _) K
  simp only [Category.assoc]
  rw [reassoc_of% h2]
  obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have h3 : (𝟭 D).mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.quotient D (.up ℤ)).obj X) ≫
      (Functor.mapDerivedCategoryIdIso D).hom.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient D (.up ℤ)).obj X)) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
        ((Functor.mapHomologicalComplexIdIso D (.up ℤ)).hom.app X)) := by
    have hfac := mapDerivedCategoryFactorsh_hom_app_quot' (𝟭 D) X
    have hid := Functor.mapDerivedCategoryIdIso_hom_app X
    rw [← cancel_epi ((𝟭 D).mapDerivedCategoryFactorsh.hom.app _), Iso.hom_inv_id_app_assoc]
    have hnat := (Functor.mapDerivedCategoryIdIso D).hom.naturality
      ((DerivedCategory.quotientCompQhIso D).hom.app X)
    have hqnat := (DerivedCategory.quotientCompQhIso D).hom.naturality
      ((Functor.mapHomologicalComplexIdIso D (.up ℤ)).hom.app X)
    rw [← cancel_mono ((DerivedCategory.quotientCompQhIso D).hom.app X), Category.assoc]
    erw [← hnat]
    rw [← Category.assoc ((𝟭 D).mapDerivedCategoryFactorsh.hom.app _), hfac]
    simp only [Category.assoc]
    erw [hqnat, Iso.inv_hom_id_app_assoc, hid]
  rw [h3, ← DerivedCategory.Qh.map_comp]
  apply congrArg (L.mapDerivedCategoryFactorsh.hom.app
    ((R.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient D (.up ℤ)).obj X)) ≫ ·)
  apply congrArg DerivedCategory.Qh.map
  apply HomotopyCategory.eq_of_homotopy
  exact Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext; funext n
    change a.counit.app (X.X n) ≫ 𝟙 (X.X n) = a.counit.app (X.X n)
    exact Category.comp_id _)

end ExactAdjUnb

/-! ### Section 2: Public mirrors and exposure predicates for Strip 1a -/

section DiagramMirrors

variable (D : Type 1) [SmallCategory D] {R : Type 1} [CommRing R]
  (c : R) (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

/-- Public mirror of `InvertMu.resolve`. -/
@[expose] def resolveModel :
    CochainComplex (D ⥤ ModuleCat.{1} R) ℤ ⥤ CochainComplex (D ⥤ ModuleCat.{1} R) ℤ :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    (Functor.whiskeringRight _ _ _).obj freeResolve ⋙ assembleComplex D

/-- Public mirror of `InvertMu.augment`. -/
@[expose] def augmentModel : resolveModel D (R := R) ⟶ 𝟭 _ where
  app K := (assembleComplex D).map (Functor.whiskerLeft
    (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K) freeCounit)
  naturality K K' f := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply NatTrans.ext
    funext d
    exact congrArg (fun g => HomologicalComplex.Hom.f g i)
      (freeCounit.naturality
        ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f).app d))

/-- Public mirror of `InvertMu.resolveIso`. -/
@[expose] def resolveIsoModel :
    resolveModel D (R := R) ⋙ DerivedCategory.Q ≅ DerivedCategory.Q :=
  NatIso.ofComponents (fun K => by
    have : QuasiIso ((augmentModel D).app K) :=
      (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun d =>
        freeCounit_quasiIso
          ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K).obj d)
    exact asIso (DerivedCategory.Q.map ((augmentModel D).app K))) (by
      intro K K' f
      exact (DerivedCategory.Q.map_comp _ _).symm.trans
        ((congrArg DerivedCategory.Q.map ((augmentModel D).naturality f)).trans
          (DerivedCategory.Q.map_comp _ _)))

/-- Public mirror of `InvertMu.strictDiagramIso`. -/
@[expose] def strictDiagramIsoModel :
    etaDiagram D c ⋙
        ((Functor.whiskeringRight D (ModuleCat.{1} R) (ModuleCat.{1} S)).obj
          (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))).mapHomologicalComplex (.up ℤ) ≅
      resolveModel D ⋙
        ((Functor.whiskeringRight D (ModuleCat.{1} R) (ModuleCat.{1} S)).obj
          (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))).mapHomologicalComplex (.up ℤ) :=
  NatIso.ofComponents (fun K =>
    (assembleComplex D).mapIso (Functor.isoWhiskerLeft
      (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K)
      (Functor.isoWhiskerLeft freeResolve (InvertMu.etaIso c S)))) (by
        intro K K' f
        apply HomologicalComplex.Hom.ext
        funext i
        apply NatTrans.ext
        funext d
        exact congrArg (fun g => HomologicalComplex.Hom.f g i)
          ((InvertMu.etaIso c S).hom.naturality (freeResolve.map
            ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f).app d))))

/-- Public mirror of `InvertMu.diagramIso`. -/
@[expose] def diagramIsoModel :
    derivedEtaDiagram D c ⋙ InvertMu.localizeDiagram D c S ≅ InvertMu.localizeDiagram D c S := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S (Submonoid.powers c)))
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  let V := (Functor.whiskeringRight D _ _).obj
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V; infer_instance⟩
  let F := V.mapDerivedCategory
  let e : DerivedCategory.Q ⋙ derivedEtaDiagram D c ≅ etaDiagram D c ⋙ DerivedCategory.Q :=
    Localization.fac _ (etaDiagram_inverts D c) DerivedCategory.Q
  refine Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (D ⥤ ModuleCat.{1} R) (.up ℤ))
    (DerivedCategory.Q ⋙ derivedEtaDiagram D c ⋙ F) (DerivedCategory.Q ⋙ F)
    (derivedEtaDiagram D c ⋙ F) F ?_
  exact Functor.isoWhiskerRight e F ≪≫
    Functor.isoWhiskerLeft (etaDiagram D c) V.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight (strictDiagramIsoModel D c S) DerivedCategory.Q ≪≫
    Functor.isoWhiskerLeft (resolveModel D) V.mapDerivedCategoryFactors.symm ≪≫
    Functor.isoWhiskerRight (resolveIsoModel D) F

/-- Characterizing equation for `InvertMu.diagramIso`. -/
@[expose] def DiagramIsoEq : Prop :=
  InvertMu.diagramIso D c S = diagramIsoModel D c S

end DiagramMirrors

section SheafIsoMirrors

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  {R : Type 1} [CommRing R] (c : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

local instance sheafIsoGroth :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

/-- Public mirror of `InvertMu.localizePresheaf`. -/
@[expose] def localizePresheafModel (B : Type 1) [Category.{0} B] :
    DerivedCategory (B ⥤ ModuleCat.{1} R) ⥤ DerivedCategory (B ⥤ ModuleCat.{1} S) := by
  have := InvertMu.localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  let V := (Functor.whiskeringRight B _ _).obj
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V; infer_instance⟩
  exact V.mapDerivedCategory

/-- Public mirror of `InvertMu.switchSheafification`. -/
@[expose] def switchSheafificationModel :
    (presheafToSheaf J (ModuleCat.{1} R)).mapDerivedCategory ⋙ InvertMu.localizeSheaf J c S ≅
      localizePresheafModel c S Cᵒᵖ ⋙ (presheafToSheaf J (ModuleCat.{1} S)).mapDerivedCategory := by
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  let V := (Functor.whiskeringRight Cᵒᵖ _ _).obj E
  have := InvertMu.localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V E; infer_instance⟩
  exact Functor.mapDerivedCategoryCompIso (presheafToSheaf J _) (Sheaf.composeAndSheafify J E) ≪≫
    InvertMu.derivedIso _ _ (presheafToSheafCompComposeAndSheafifyIso J E) ≪≫
    (Functor.mapDerivedCategoryCompIso V (presheafToSheaf J _)).symm

/-- Public mirror of `InvertMu.switchRestriction`. -/
@[expose] def switchRestrictionModel (B : Type 1) [Category.{0} B] :
    ((Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} R)).obj
      AsSmall.up).mapDerivedCategory ⋙ localizePresheafModel c S B ≅
    InvertMu.localizeDiagram (AsSmall.{1} B) c S ⋙
      ((Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} S)).obj
        AsSmall.up).mapDerivedCategory := by
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  let V := (Functor.whiskeringRight B _ _).obj E
  let W := (Functor.whiskeringRight (AsSmall.{1} B) _ _).obj E
  let i := (Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} R)).obj AsSmall.up
  let j := (Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} S)).obj AsSmall.up
  have := InvertMu.localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V E; infer_instance⟩
  have : PreservesFiniteLimits W := ⟨fun _ => by unfold W E; infer_instance⟩
  exact Functor.mapDerivedCategoryCompIso i V ≪≫ (Functor.mapDerivedCategoryCompIso W j).symm

/-- Public mirror of `InvertMu.reindexIso`. -/
@[expose] def reindexIsoModel (B : Type 1) [Category.{0} B] (A : Type 1) [CommRing A] :
    ((Functor.whiskeringLeft (AsSmall.{1} B) B (ModuleCat.{1} A)).obj
      AsSmall.down).mapDerivedCategory ⋙
      ((Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} A)).obj
        AsSmall.up).mapDerivedCategory ≅ 𝟭 _ :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryIdIso _

/-- Public mirror of `InvertMu.removeEta`. -/
@[expose] def removeEtaModel :
    let r := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj AsSmall.up
    let G := r.mapDerivedCategory ⋙ (presheafToSheaf J _).mapDerivedCategory ⋙
      InvertMu.localizeSheaf J c S
    derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) c ⋙ G ≅ G := by
  intro r G
  let t := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj AsSmall.up
  let H := t.mapDerivedCategory ⋙ (presheafToSheaf J _).mapDerivedCategory
  let e : G ≅ InvertMu.localizeDiagram (AsSmall.{1} Cᵒᵖ) c S ⋙ H :=
    Functor.isoWhiskerLeft r.mapDerivedCategory (switchSheafificationModel J c S) ≪≫
      Functor.isoWhiskerRight (switchRestrictionModel c S Cᵒᵖ)
        (presheafToSheaf J _).mapDerivedCategory
  exact Functor.isoWhiskerLeft (derivedEtaDiagram _ c) e ≪≫
    Functor.isoWhiskerRight (InvertMu.diagramIso _ c S) H ≪≫ e.symm

/-- Public mirror of `InvertMu.sheafIso`. -/
@[expose] def sheafIsoModel :
    InvertMu.sheafDecalage J c ⋙ InvertMu.localizeSheaf J c S ≅ InvertMu.localizeSheaf J c S := by
  let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let F := totalRightDerived (sheafToPresheaf J (ModuleCat.{1} R))
  let G := (presheafToSheaf J (ModuleCat.{1} R)).mapDerivedCategory
  let H := InvertMu.localizeSheaf J c S
  let e : F ⋙ G ≅ 𝟭 _ := retractionModel _ _ (asIso (sheafificationAdjunction J _).counit)
  exact Functor.isoWhiskerLeft (F ⋙ i.mapDerivedCategory) (removeEtaModel J c S) ≪≫
    Functor.isoWhiskerLeft F (Functor.isoWhiskerRight (reindexIsoModel Cᵒᵖ R) (G ⋙ H)) ≪≫
    Functor.isoWhiskerRight e H

/-- Characterizing equation for `InvertMu.sheafIso`. -/
@[expose] def SheafIsoEq : Prop :=
  InvertMu.sheafIso J c S = sheafIsoModel J c S

end SheafIsoMirrors

section ReindexMirrors

local instance reindexGroth {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (A : Type 1) [CommRing A] : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

/-- Public mirror of `FormalAOmegaPullback.derivedEtaReindex`. -/
@[expose] def derivedEtaReindexModel {S T : Type 1} [SmallCategory S] [SmallCategory T]
    (A : Type 1) [CommRing A] (x : A) (u : T ⥤ S) :
    derivedEtaDiagram S x ⋙
      ((Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u).mapDerivedCategory ⋙
        derivedEtaDiagram T x := by
  let α := Localization.fac _ (etaDiagram_inverts S x) DerivedCategory.Q
  let β := Localization.fac _ (etaDiagram_inverts T x) DerivedCategory.Q
  let R := (Functor.whiskeringLeft T S (ModuleCat.{1} A)).obj u
  let F := derivedEtaDiagram S x ⋙ R.mapDerivedCategory
  let G := R.mapDerivedCategory ⋙ derivedEtaDiagram T x
  let e : etaDiagram S x ⋙ R.mapHomologicalComplex (.up ℤ) ≅
      R.mapHomologicalComplex (.up ℤ) ⋙ etaDiagram T x := Iso.refl _
  refine Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ))
    (DerivedCategory.Q ⋙ F) (DerivedCategory.Q ⋙ G) F G ?_
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight α R.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ R.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e DerivedCategory.Q ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ β.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight R.mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _

/-- Characterizing equation for `derivedEtaReindex`. -/
@[expose] def DerivedEtaReindexEq {S T : Type 1} [SmallCategory S] [SmallCategory T]
    (A : Type 1) [CommRing A] (x : A) (u : T ⥤ S) : Prop :=
  derivedEtaReindex A x u = derivedEtaReindexModel A x u

/-- Public mirror of `FormalAOmegaPullback.derivedPostExact`. -/
@[expose] def derivedPostExactModel {M N P : Type 2} [Category.{1} M] [Category.{1} N]
    [Category.{1} P] [Abelian M] [Abelian N] [Abelian P] [IsGrothendieckAbelian.{1} M]
    (F : M ⥤ N) (V : N ⥤ P) [F.Additive] [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
    totalRightDerived (F ⋙ V) ≅ totalRightDerived F ⋙ V.mapDerivedCategory := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  refine Functor.rightDerivedNatIso _ _
    ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso M (.up ℤ)))
    (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
    (HomotopyCategory.quasiIso M (.up ℤ)) ?_
  exact Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V))
    (.up ℤ)).symm DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm

/-- Public mirror of `FormalAOmegaPullback.sectionsReindex`. -/
@[expose] def sectionsReindexModel {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u] :
    derivedPush J K A u ⋙ totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ≅
      totalRightDerived (sheafToPresheaf K (ModuleCat.{1} A)) ⋙
        ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory := by
  letI : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
  letI : IsGrothendieckAbelian.{1} (Sheaf K (ModuleCat.{1} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K _
  let U := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let R := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op
  let T := sheafToPresheaf K (ModuleCat.{1} A)
  let S := sheafToPresheaf J (ModuleCat.{1} A)
  let e : U ⋙ S ≅ T ⋙ R := Iso.refl _
  letI := inverseImageLex J K A u
  let a := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  letI := a.isLeftAdjoint
  letI := a.left_adjoint_additive
  have := derivedComposite_isIso U S (T ⋙ R) e fun I hI =>
    CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ a I
  exact (asIso (derivedComposite U S (T ⋙ R) e)).symm ≪≫ derivedPostExactModel T R

/-- Characterizing equation for `sectionsReindex`. -/
@[expose] def SectionsReindexEq {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u] : Prop :=
  sectionsReindex J K A u = sectionsReindexModel J K A u

/-- Characterizing equation for `derivedSheafificationAdj`. -/
@[expose] def DerivedSheafificationAdjEq {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Type 1) [CommRing A] : Prop :=
  have : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
  derivedSheafificationAdj J A =
    exactLeftAdjunctionModel (presheafToSheaf J (ModuleCat.{1} A))
      (sheafToPresheaf J (ModuleCat.{1} A)) (sheafificationAdjunction J (ModuleCat.{1} A))

/-- Public mirror of `FormalAOmegaPullback.pasteComparison`. -/
@[expose] def pasteComparisonModel {M N P Q : Type*} [Category* M] [Category* N]
    [Category* P] [Category* Q] {F : M ⥤ N} {G : N ⥤ P} {H : M ⥤ Q}
    {I : Q ⥤ P} {X : Type*} [Category* X] {Y : Type*} [Category* Y]
    {J : P ⥤ X} {K : Q ⥤ Y} {L : Y ⥤ X}
    (a : F ⋙ G ≅ H ⋙ I) (b : I ⋙ J ≅ K ⋙ L) :
    F ⋙ G ⋙ J ≅ (H ⋙ K) ⋙ L :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a J ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft H b ≪≫
    (Functor.associator _ _ _).symm

/-- Public mirror of `FormalAOmegaPullback.presheafEtaReindex`. -/
@[expose] def presheafEtaReindexModel {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B) :
    ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory ⋙
      presheafEta C A x ≅
      presheafEta B A x ⋙
        ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory := by
  let D := AsSmall.{1} Cᵒᵖ
  let E := AsSmall.{1} Bᵒᵖ
  let v : D ⥤ E := AsSmall.down ⋙ u.op ⋙ AsSmall.up
  let R := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op
  let S := (Functor.whiskeringLeft D E (ModuleCat.{1} A)).obj v
  let i := (Functor.whiskeringLeft D Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let j := (Functor.whiskeringLeft E Bᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ D (ModuleCat.{1} A)).obj AsSmall.up
  let s := (Functor.whiskeringLeft Bᵒᵖ E (ModuleCat.{1} A)).obj AsSmall.up
  let a : R.mapDerivedCategory ⋙ i.mapDerivedCategory ≅
      j.mapDerivedCategory ⋙ S.mapDerivedCategory :=
    (Functor.mapDerivedCategoryCompIso R i).trans (Functor.mapDerivedCategoryCompIso j S).symm
  let b : S.mapDerivedCategory ⋙ r.mapDerivedCategory ≅
      s.mapDerivedCategory ⋙ R.mapDerivedCategory :=
    (Functor.mapDerivedCategoryCompIso S r).trans (Functor.mapDerivedCategoryCompIso s R).symm
  exact pasteComparisonModel a (pasteComparisonModel (derivedEtaReindex A x v).symm b)

/-- Characterizing equation for `presheafEtaReindex`. -/
@[expose] def PresheafEtaReindexEq {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B) : Prop :=
  presheafEtaReindex A x u = presheafEtaReindexModel A x u

end ReindexMirrors

/-! ### Section 3: Compatibility of `diagramIsoModel` with `derivedEtaReindexModel` -/

section DiagramReindex

variable {S T : Type 1} [SmallCategory S] [SmallCategory T]
  {R : Type 1} [CommRing R] (c : R)
  (Q_R : Type 1) [CommRing Q_R] [Algebra R Q_R] [IsLocalization.Away c Q_R]
  (v : T ⥤ S)

/-- Commuting diagram reindexing along `v : T ⥤ S` with scalar extension to `Q_R`. -/
@[expose] def switchDiagramModel :
    ((Functor.whiskeringLeft T S (ModuleCat.{1} R)).obj v).mapDerivedCategory ⋙
        InvertMu.localizeDiagram T c Q_R ≅
      InvertMu.localizeDiagram S c Q_R ⋙
        ((Functor.whiskeringLeft T S (ModuleCat.{1} Q_R)).obj v).mapDerivedCategory := by
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R Q_R)
  have := InvertMu.localizationLex c Q_R
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R Q_R)).isLeftAdjoint
  let VS := (Functor.whiskeringRight S _ _).obj E
  let VT := (Functor.whiskeringRight T _ _).obj E
  let WR := (Functor.whiskeringLeft T S (ModuleCat.{1} R)).obj v
  let WQ := (Functor.whiskeringLeft T S (ModuleCat.{1} Q_R)).obj v
  have : PreservesFiniteLimits VS := ⟨fun _ => by unfold VS E; infer_instance⟩
  have : PreservesFiniteLimits VT := ⟨fun _ => by unfold VT E; infer_instance⟩
  exact Functor.mapDerivedCategoryCompIso WR VT ≪≫ (Functor.mapDerivedCategoryCompIso VS WQ).symm

private theorem mapDerivedCategoryCompIso_hom_app_Q_aux
    {A B C : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C]
    [Abelian A] [Abelian B] [Abelian C] (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (X : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso F G).hom.app (DerivedCategory.Q.obj X) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj X) ≫
        (F ⋙ G).mapDerivedCategoryFactors.inv.app X := by
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  have hid : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app X =
      𝟙 _ := by
    apply HomologicalComplex.Hom.ext; funext i; rfl
  rw [hid]
  erw [DerivedCategory.Q.map_id, Category.id_comp]

private theorem mapDerivedCategoryCompIso_inv_app_Q_aux
    {A B C : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C]
    [Abelian A] [Abelian B] [Abelian C] (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (X : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso F G).inv.app (DerivedCategory.Q.obj X) =
      (F ⋙ G).mapDerivedCategoryFactors.hom.app X ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj X) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app X) := by
  rw [← cancel_mono ((Functor.mapDerivedCategoryCompIso F G).hom.app (DerivedCategory.Q.obj X)),
    Iso.inv_hom_id_app, mapDerivedCategoryCompIso_hom_app_Q_aux F G X]
  simp only [Category.assoc, ← G.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app]
  erw [G.mapDerivedCategory.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app]
  rfl

private theorem diagramIsoModel_hom_app_Q_aux (D : Type 1) [SmallCategory D]
    {R : Type 1} [CommRing R] (c : R)
    (Q_R : Type 1) [CommRing Q_R] [Algebra R Q_R] [IsLocalization.Away c Q_R]
    (K : CochainComplex (D ⥤ ModuleCat.{1} R) ℤ) :
    let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R Q_R)
    have := InvertMu.localizationLex c Q_R
    have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R Q_R)).isLeftAdjoint
    let V := (Functor.whiskeringRight D _ _).obj E
    have : PreservesFiniteLimits V := ⟨fun _ => by unfold V E; infer_instance⟩
    let dD : derivedEtaDiagram D c ⋙ V.mapDerivedCategory ≅ V.mapDerivedCategory :=
      diagramIsoModel D c Q_R
    let eD : DerivedCategory.Q ⋙ derivedEtaDiagram D c ≅ etaDiagram D c ⋙ DerivedCategory.Q :=
      Localization.fac _ (etaDiagram_inverts D c) DerivedCategory.Q
    dD.hom.app (DerivedCategory.Q.obj K) =
      V.mapDerivedCategory.map (eD.hom.app K) ≫
        V.mapDerivedCategoryFactors.hom.app ((etaDiagram D c).obj K) ≫
        DerivedCategory.Q.map ((strictDiagramIsoModel D c Q_R).hom.app K) ≫
        V.mapDerivedCategoryFactors.inv.app ((resolveModel D).obj K) ≫
        V.mapDerivedCategory.map ((resolveIsoModel D).hom.app K) := by
  intro E _ _ V _ dD eD
  dsimp only [dD, diagramIsoModel]
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  erw [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  rfl

private theorem derivedEtaReindexModel_hom_app_Q_aux
    (K : CochainComplex (S ⥤ ModuleCat.{1} R) ℤ) :
    let WR₀ := (Functor.whiskeringLeft T S (ModuleCat.{1} R)).obj v
    let WR := WR₀.mapDerivedCategory
    let eS : DerivedCategory.Q ⋙ derivedEtaDiagram S c ≅ etaDiagram S c ⋙ DerivedCategory.Q :=
      Localization.fac _ (etaDiagram_inverts S c) DerivedCategory.Q
    let eT : DerivedCategory.Q ⋙ derivedEtaDiagram T c ≅ etaDiagram T c ⋙ DerivedCategory.Q :=
      Localization.fac _ (etaDiagram_inverts T c) DerivedCategory.Q
    (derivedEtaReindexModel R c v).hom.app (DerivedCategory.Q.obj K) =
      WR.map (eS.hom.app K) ≫
        WR₀.mapDerivedCategoryFactors.hom.app ((etaDiagram S c).obj K) ≫
        eT.inv.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (derivedEtaDiagram T c).map (WR₀.mapDerivedCategoryFactors.inv.app K) := by
  intro WR₀ WR eS eT
  dsimp only [derivedEtaReindexModel]
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  erw [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  change (𝟙 _ ≫ WR.map (eS.hom.app K) ≫ 𝟙 _ ≫
      WR₀.mapDerivedCategoryFactors.hom.app ((etaDiagram S c).obj K) ≫ 𝟙 _ ≫
      DerivedCategory.Q.map (𝟙 _) ≫ 𝟙 _ ≫
      eT.inv.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K) ≫ 𝟙 _ ≫
      (derivedEtaDiagram T c).map (WR₀.mapDerivedCategoryFactors.inv.app K) ≫ 𝟙 _) = _
  rw [DerivedCategory.Q.map_id]
  simp only [Category.id_comp, Category.comp_id]
  erw [Category.id_comp]

/-- The strict décalage isomorphism followed by the free-resolution augmentation commutes
with reindexing along `v`; componentwise both sides are the same map. -/
private theorem strictDiagramIsoModel_reindex_aux (K : CochainComplex (S ⥤ ModuleCat.{1} R) ℤ) :
    (strictDiagramIsoModel T c Q_R).hom.app
        ((((Functor.whiskeringLeft T S (ModuleCat.{1} R)).obj v).mapHomologicalComplex (.up ℤ)).obj K) ≫
      (((Functor.whiskeringRight T _ _).obj
          (ModuleCat.extendScalars.{1,1,1} (algebraMap R Q_R))).mapHomologicalComplex (.up ℤ)).map
        ((augmentModel T).app
          ((((Functor.whiskeringLeft T S (ModuleCat.{1} R)).obj v).mapHomologicalComplex (.up ℤ)).obj K)) =
    (((Functor.whiskeringLeft T S (ModuleCat.{1} Q_R)).obj v).mapHomologicalComplex (.up ℤ)).map
        ((strictDiagramIsoModel S c Q_R).hom.app K) ≫
      (((Functor.whiskeringLeft T S (ModuleCat.{1} Q_R)).obj v).mapHomologicalComplex (.up ℤ)).map
        ((((Functor.whiskeringRight S _ _).obj
          (ModuleCat.extendScalars.{1,1,1} (algebraMap R Q_R))).mapHomologicalComplex (.up ℤ)).map
          ((augmentModel S).app K)) := by
  apply HomologicalComplex.Hom.ext; funext i
  apply NatTrans.ext; funext t
  exact rfl

/-- Bridge for the final step of `diagramIsoModel_reindex`: after the strict reindexing
identity the two sides agree up to the definitional identification
`etaDiagram T c ∘ (· ∘ v) = (· ∘ v) ∘ etaDiagram S c`. -/
private theorem strictDiagramIsoModel_reindex_bridge (K : CochainComplex (S ⥤ ModuleCat.{1} R) ℤ) :
    let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R Q_R)
    have := InvertMu.localizationLex c Q_R
    have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R Q_R)).isLeftAdjoint
    let VS := (Functor.whiskeringRight S _ _).obj E
    let VT := (Functor.whiskeringRight T _ _).obj E
    have : PreservesFiniteLimits VT := ⟨fun _ => by unfold VT E; infer_instance⟩
    let WR₀ := (Functor.whiskeringLeft T S (ModuleCat.{1} R)).obj v
    let WQ₀ := (Functor.whiskeringLeft T S (ModuleCat.{1} Q_R)).obj v
    VT.mapDerivedCategoryFactors.hom.app
        ((etaDiagram T c).obj ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      DerivedCategory.Q.map ((strictDiagramIsoModel T c Q_R).hom.app
          ((WR₀.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (VT.mapHomologicalComplex (.up ℤ)).map
          ((augmentModel T).app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K))) ≫
      VT.mapDerivedCategoryFactors.inv.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K) ≫
      VT.mapDerivedCategory.map (WR₀.mapDerivedCategoryFactors.inv.app K) =
    VT.mapDerivedCategoryFactors.hom.app
        ((WR₀.mapHomologicalComplex (.up ℤ)).obj ((etaDiagram S c).obj K)) ≫
      DerivedCategory.Q.map
        ((WQ₀.mapHomologicalComplex (.up ℤ)).map ((strictDiagramIsoModel S c Q_R).hom.app K) ≫
          (WQ₀.mapHomologicalComplex (.up ℤ)).map
            ((VS.mapHomologicalComplex (.up ℤ)).map ((augmentModel S).app K))) ≫
      VT.mapDerivedCategoryFactors.inv.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K) ≫
      VT.mapDerivedCategory.map (WR₀.mapDerivedCategoryFactors.inv.app K) := by
  intro E _ _ VS VT _ WR₀ WQ₀
  rw [strictDiagramIsoModel_reindex_aux c Q_R v K]
  rfl

/-- `diagramIsoModel` commutes with `derivedEtaReindexModel` across `switchDiagramModel`. -/
theorem diagramIsoModel_reindex :
    let WR := ((Functor.whiskeringLeft T S (ModuleCat.{1} R)).obj v).mapDerivedCategory
    let WQ := ((Functor.whiskeringLeft T S (ModuleCat.{1} Q_R)).obj v).mapDerivedCategory
    Functor.whiskerRight (derivedEtaReindexModel R c v).hom (InvertMu.localizeDiagram T c Q_R) ≫
        Functor.whiskerLeft WR (diagramIsoModel T c Q_R).hom =
      Functor.whiskerLeft (derivedEtaDiagram S c) (switchDiagramModel c Q_R v).hom ≫
        Functor.whiskerRight (diagramIsoModel S c Q_R).hom WQ ≫
        (switchDiagramModel c Q_R v).inv := by
  intro WR WQ
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R Q_R)
  have := InvertMu.localizationLex c Q_R
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R Q_R)).isLeftAdjoint
  let VS := (Functor.whiskeringRight S _ _).obj E
  let VT := (Functor.whiskeringRight T _ _).obj E
  let WR₀ := (Functor.whiskeringLeft T S (ModuleCat.{1} R)).obj v
  let WQ₀ := (Functor.whiskeringLeft T S (ModuleCat.{1} Q_R)).obj v
  have : PreservesFiniteLimits VS := ⟨fun _ => by unfold VS E; infer_instance⟩
  have : PreservesFiniteLimits VT := ⟨fun _ => by unfold VT E; infer_instance⟩
  let eS : DerivedCategory.Q ⋙ derivedEtaDiagram S c ≅ etaDiagram S c ⋙ DerivedCategory.Q :=
    Localization.fac _ (etaDiagram_inverts S c) DerivedCategory.Q
  let eT : DerivedCategory.Q ⋙ derivedEtaDiagram T c ≅ etaDiagram T c ⋙ DerivedCategory.Q :=
    Localization.fac _ (etaDiagram_inverts T c) DerivedCategory.Q
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} R) (.up ℤ))
  intro K
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  let dT : derivedEtaDiagram T c ⋙ VT.mapDerivedCategory ≅ VT.mapDerivedCategory :=
    diagramIsoModel T c Q_R
  let dS : derivedEtaDiagram S c ⋙ VS.mapDerivedCategory ≅ VS.mapDerivedCategory :=
    diagramIsoModel S c Q_R
  let sw : WR ⋙ VT.mapDerivedCategory ≅ VS.mapDerivedCategory ⋙ WQ :=
    switchDiagramModel c Q_R v
  have hsw_hom : ∀ X : CochainComplex (S ⥤ ModuleCat.{1} R) ℤ,
      sw.hom.app (DerivedCategory.Q.obj X) =
        VT.mapDerivedCategory.map (WR₀.mapDerivedCategoryFactors.hom.app X) ≫
          VT.mapDerivedCategoryFactors.hom.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj X) ≫
          WQ₀.mapDerivedCategoryFactors.inv.app ((VS.mapHomologicalComplex (.up ℤ)).obj X) ≫
          WQ.map (VS.mapDerivedCategoryFactors.inv.app X) := by
    intro X
    change (Functor.mapDerivedCategoryCompIso WR₀ VT).hom.app (DerivedCategory.Q.obj X) ≫
      (Functor.mapDerivedCategoryCompIso VS WQ₀).inv.app (DerivedCategory.Q.obj X) = _
    rw [mapDerivedCategoryCompIso_hom_app_Q_aux WR₀ VT X,
      mapDerivedCategoryCompIso_inv_app_Q_aux VS WQ₀ X]
    simp only [Category.assoc]
    have hmid : (WR₀ ⋙ VT).mapDerivedCategoryFactors.inv.app X ≫
        (VS ⋙ WQ₀).mapDerivedCategoryFactors.hom.app X = 𝟙 _ :=
      (WR₀ ⋙ VT).mapDerivedCategoryFactors.inv_hom_id_app X
    rw [reassoc_of% hmid]
  have hsw_inv : ∀ X : CochainComplex (S ⥤ ModuleCat.{1} R) ℤ,
      sw.inv.app (DerivedCategory.Q.obj X) =
        WQ.map (VS.mapDerivedCategoryFactors.hom.app X) ≫
          WQ₀.mapDerivedCategoryFactors.hom.app ((VS.mapHomologicalComplex (.up ℤ)).obj X) ≫
          VT.mapDerivedCategoryFactors.inv.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj X) ≫
          VT.mapDerivedCategory.map (WR₀.mapDerivedCategoryFactors.inv.app X) := by
    intro X
    change (Functor.mapDerivedCategoryCompIso VS WQ₀).hom.app (DerivedCategory.Q.obj X) ≫
      (Functor.mapDerivedCategoryCompIso WR₀ VT).inv.app (DerivedCategory.Q.obj X) = _
    rw [mapDerivedCategoryCompIso_hom_app_Q_aux VS WQ₀ X,
      mapDerivedCategoryCompIso_inv_app_Q_aux WR₀ VT X]
    simp only [Category.assoc]
    have hmid : (VS ⋙ WQ₀).mapDerivedCategoryFactors.inv.app X ≫
        (WR₀ ⋙ VT).mapDerivedCategoryFactors.hom.app X = 𝟙 _ :=
      (VS ⋙ WQ₀).mapDerivedCategoryFactors.inv_hom_id_app X
    rw [reassoc_of% hmid]
  have hdiagS : dS.hom.app (DerivedCategory.Q.obj K) =
      VS.mapDerivedCategory.map (eS.hom.app K) ≫
        VS.mapDerivedCategoryFactors.hom.app ((etaDiagram S c).obj K) ≫
        DerivedCategory.Q.map ((strictDiagramIsoModel S c Q_R).hom.app K) ≫
        VS.mapDerivedCategoryFactors.inv.app ((resolveModel S).obj K) ≫
        VS.mapDerivedCategory.map ((resolveIsoModel S).hom.app K) :=
    diagramIsoModel_hom_app_Q_aux S c Q_R K
  have hdiagT : dT.hom.app (DerivedCategory.Q.obj ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) =
      VT.mapDerivedCategory.map (eT.hom.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        VT.mapDerivedCategoryFactors.hom.app
          ((etaDiagram T c).obj ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        DerivedCategory.Q.map
          ((strictDiagramIsoModel T c Q_R).hom.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        VT.mapDerivedCategoryFactors.inv.app
          ((resolveModel T).obj ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        VT.mapDerivedCategory.map
          ((resolveIsoModel T).hom.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) :=
    diagramIsoModel_hom_app_Q_aux T c Q_R ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)
  have hreidx : (derivedEtaReindexModel R c v).hom.app (DerivedCategory.Q.obj K) =
      WR.map (eS.hom.app K) ≫
        WR₀.mapDerivedCategoryFactors.hom.app ((etaDiagram S c).obj K) ≫
        eT.inv.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (derivedEtaDiagram T c).map (WR₀.mapDerivedCategoryFactors.inv.app K) :=
    derivedEtaReindexModel_hom_app_Q_aux c v K
  change VT.mapDerivedCategory.map ((derivedEtaReindexModel R c v).hom.app (DerivedCategory.Q.obj K)) ≫
      dT.hom.app (WR.obj (DerivedCategory.Q.obj K)) =
    sw.hom.app ((derivedEtaDiagram S c).obj (DerivedCategory.Q.obj K)) ≫
      WQ.map (dS.hom.app (DerivedCategory.Q.obj K)) ≫
      sw.inv.app (DerivedCategory.Q.obj K)
  rw [hreidx]
  have hnatT : VT.mapDerivedCategory.map
        ((derivedEtaDiagram T c).map (WR₀.mapDerivedCategoryFactors.inv.app K)) ≫
      dT.hom.app (WR.obj (DerivedCategory.Q.obj K)) =
      dT.hom.app (DerivedCategory.Q.obj ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      VT.mapDerivedCategory.map (WR₀.mapDerivedCategoryFactors.inv.app K) :=
    dT.hom.naturality (WR₀.mapDerivedCategoryFactors.inv.app K)
  rw [VT.mapDerivedCategory.map_comp, VT.mapDerivedCategory.map_comp]
  erw [VT.mapDerivedCategory.map_comp]
  rw [Category.assoc, Category.assoc, Category.assoc, hnatT]
  rw [hdiagT, hdiagS, hsw_inv K]
  have hsw_eta : sw.hom.app ((derivedEtaDiagram S c).obj (DerivedCategory.Q.obj K)) =
      VT.mapDerivedCategory.map (WR.map (eS.hom.app K)) ≫
        sw.hom.app (DerivedCategory.Q.obj ((etaDiagram S c).obj K)) ≫
        WQ.map (VS.mapDerivedCategory.map (eS.inv.app K)) := by
    have hn : VT.mapDerivedCategory.map (WR.map (eS.hom.app K)) ≫
        sw.hom.app (DerivedCategory.Q.obj ((etaDiagram S c).obj K)) =
        sw.hom.app ((derivedEtaDiagram S c).obj (DerivedCategory.Q.obj K)) ≫
        WQ.map (VS.mapDerivedCategory.map (eS.hom.app K)) :=
      sw.hom.naturality (eS.hom.app K)
    rw [← cancel_mono (WQ.map (VS.mapDerivedCategory.map (eS.hom.app K))), Category.assoc,
      Category.assoc, ← WQ.map_comp, ← VS.mapDerivedCategory.map_comp, eS.inv_hom_id_app K]
    erw [VS.mapDerivedCategory.map_id, WQ.map_id, Category.comp_id]
    exact hn.symm
  rw [hsw_eta, hsw_hom ((etaDiagram S c).obj K)]
  simp only [Category.assoc, WQ.map_comp]
  have heS_cancel : WQ.map (VS.mapDerivedCategory.map (eS.inv.app K)) ≫
      WQ.map (VS.mapDerivedCategory.map (eS.hom.app K)) = 𝟙 _ := by
    rw [← WQ.map_comp, ← VS.mapDerivedCategory.map_comp, eS.inv_hom_id_app K,
      VS.mapDerivedCategory.map_id, WQ.map_id]
  have hVS_cancel : WQ.map (VS.mapDerivedCategoryFactors.inv.app ((etaDiagram S c).obj K)) ≫
      WQ.map (VS.mapDerivedCategoryFactors.hom.app ((etaDiagram S c).obj K)) = 𝟙 _ := by
    rw [← WQ.map_comp, VS.mapDerivedCategoryFactors.inv_hom_id_app ((etaDiagram S c).obj K),
      WQ.map_id]
  rw [reassoc_of% heS_cancel, reassoc_of% hVS_cancel]
  have hnat_WQ : WQ₀.mapDerivedCategoryFactors.inv.app ((VS.mapHomologicalComplex (.up ℤ)).obj ((etaDiagram S c).obj K)) ≫
      WQ.map (DerivedCategory.Q.map ((strictDiagramIsoModel S c Q_R).hom.app K)) =
      DerivedCategory.Q.map ((WQ₀.mapHomologicalComplex (.up ℤ)).map ((strictDiagramIsoModel S c Q_R).hom.app K)) ≫
        WQ₀.mapDerivedCategoryFactors.inv.app ((VS.mapHomologicalComplex (.up ℤ)).obj ((resolveModel S).obj K)) := by
    have hn := WQ₀.mapDerivedCategoryFactors.inv.naturality ((strictDiagramIsoModel S c Q_R).hom.app K)
    dsimp only [Functor.comp_map] at hn
    exact hn.symm
  rw [← Category.assoc (WQ₀.mapDerivedCategoryFactors.inv.app _), hnat_WQ, Category.assoc]
  have hnat_res : WQ.map (VS.mapDerivedCategoryFactors.inv.app ((resolveModel S).obj K)) ≫
      WQ.map (VS.mapDerivedCategory.map ((resolveIsoModel S).hom.app K)) ≫
      WQ.map (VS.mapDerivedCategoryFactors.hom.app K) =
      WQ.map (DerivedCategory.Q.map ((VS.mapHomologicalComplex (.up ℤ)).map ((augmentModel S).app K))) := by
    rw [← WQ.map_comp, ← WQ.map_comp]
    apply congrArg WQ.map
    have hn := VS.mapDerivedCategoryFactors.inv.naturality ((augmentModel S).app K)
    dsimp only [Functor.comp_map] at hn
    change VS.mapDerivedCategoryFactors.inv.app ((resolveModel S).obj K) ≫
        VS.mapDerivedCategory.map (DerivedCategory.Q.map ((augmentModel S).app K)) ≫
        VS.mapDerivedCategoryFactors.hom.app K = _
    rw [← Category.assoc, ← hn, Category.assoc]
    erw [VS.mapDerivedCategoryFactors.inv_hom_id_app K, Category.comp_id]
  rw [reassoc_of% hnat_res]
  have hnat_WQ2 := WQ₀.mapDerivedCategoryFactors.inv.naturality
    ((VS.mapHomologicalComplex (.up ℤ)).map ((augmentModel S).app K))
  dsimp only [Functor.comp_map] at hnat_WQ2
  rw [← Category.assoc (WQ₀.mapDerivedCategoryFactors.inv.app _), ← hnat_WQ2, Category.assoc]
  erw [WQ₀.mapDerivedCategoryFactors.inv_hom_id_app_assoc ((VS.mapHomologicalComplex (.up ℤ)).obj K)]
  have hLHS_res : VT.mapDerivedCategoryFactors.inv.app
        ((resolveModel T).obj ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      VT.mapDerivedCategory.map ((resolveIsoModel T).hom.app
        ((WR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      VT.mapDerivedCategory.map (WR₀.mapDerivedCategoryFactors.inv.app K) =
      DerivedCategory.Q.map ((VT.mapHomologicalComplex (.up ℤ)).map
        ((augmentModel T).app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K))) ≫
      VT.mapDerivedCategoryFactors.inv.app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K) ≫
      VT.mapDerivedCategory.map (WR₀.mapDerivedCategoryFactors.inv.app K) := by
    have hn := VT.mapDerivedCategoryFactors.inv.naturality
      ((augmentModel T).app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K))
    dsimp only [Functor.comp_map] at hn
    change VT.mapDerivedCategoryFactors.inv.app _ ≫
      VT.mapDerivedCategory.map (DerivedCategory.Q.map
        ((augmentModel T).app ((WR₀.mapHomologicalComplex (.up ℤ)).obj K))) ≫ _ = _
    rw [← Category.assoc, ← hn, Category.assoc]
    rfl
  erw [← VT.mapDerivedCategory.map_comp_assoc (eT.inv.app _), eT.inv_hom_id_app,
    VT.mapDerivedCategory.map_id, Category.id_comp]
  rw [hLHS_res]
  simp only [← DerivedCategory.Q.map_comp_assoc]
  exact congrArg (fun z => VT.mapDerivedCategory.map (WR.map (eS.hom.app K)) ≫
      VT.mapDerivedCategory.map (WR₀.mapDerivedCategoryFactors.hom.app ((etaDiagram S c).obj K)) ≫ z)
    (strictDiagramIsoModel_reindex_bridge c Q_R v K)

end DiagramReindex

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
