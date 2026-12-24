module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sections
public import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints

/-!
# Derived global-sections compatibility for site morphisms (Strip 2)

Relates `pullSections` to `sectionsMap` on the unit of `siteAdjunction`, identifies
`InvertMu.pushSections` with `PullbackFinal.sectionsPush.symm`, and cancels the
formal Zariski layer `RνFormal` / `formalOpenMap` across `RνFormalChangeIso`.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory Stacks.DerivedFunctor
open Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
open Masullo.Foundations.PrismaticSite.AOmega.PullbackFinal

attribute [local instance] HasDerivedCategory.standard

section SiteUnits

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A]

local instance derivedGrothendieck (D : Type 1) [Category.{0} D] (T : GrothendieckTopology D) :
    IsGrothendieckAbelian.{1} (Sheaf T (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} T (ModuleCat.{1} A)

local instance derivedLimits (D : Type 1) [Category.{0} D] :
    HasLimitsOfShape Dᵒᵖ (ModuleCat.{1} A) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance derivedLimAdditive (D : Type 1) [Category.{0} D] :
    (lim : (Dᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local notation "Γ" T:max => (sheafToPresheaf T (ModuleCat A) ⋙ lim)

variable (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]

/-- Characterizing equation of `derivedPull` as the exact derived pullback functor. -/
@[expose] def DerivedPullEq : Prop :=
  have := inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  derivedPull J K A u = (u.sheafPullback (ModuleCat.{1} A) J K).mapDerivedCategory

/-- Characterizing unit equation for `siteAdjunction` on the homotopy category. -/
@[expose] def SiteAdjunctionUnit (hpull : DerivedPullEq J K A u) : Prop :=
  letI := inverseImageLex J K A u
  letI : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  ∀ X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ),
    (siteAdjunction J K A u).unit.app (Qh.obj X) ≫
      (derivedPush J K A u).map ((eqToIso hpull).hom.app (Qh.obj X) ≫
        L.mapDerivedCategoryFactorsh.hom.app X) =
    Qh.map ((adj.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app X) ≫
      ((homotopyMap R).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app ((L.mapHomotopyCategory (.up ℤ)).obj X)

/-- Underived sections isomorphism for a representably flat site morphism. -/
@[expose] def underivedSectionsIso :
    u.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ Γ J ≅ Γ K := by
  have : u.op.Initial := initial_of_representablyCoflat _
  exact Functor.isoWhiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso u.op)

/-- Characterizing unit equation for `pullSections` on the homotopy category. -/
@[expose] def PullSectionsUnit (hpull : DerivedPullEq J K A u) : Prop :=
  letI := inverseImageLex J K A u
  letI : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  let t := underivedSectionsIso J K A u
  let s : Γ J ⟶ L ⋙ Γ K :=
    (Functor.leftUnitor _).inv ≫ Functor.whiskerRight adj.unit (Γ J) ≫
      (Functor.associator L R (Γ J)).hom ≫ Functor.whiskerLeft L t.hom
  ∀ X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ),
    ((homotopyMap (Γ J)).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
      (eqToIso (RΓ_def J A)).inv.app (Qh.obj X) ≫
      (pullSections J K A u).app (Qh.obj X) ≫
      (eqToIso (RΓ_def K A)).hom.app ((derivedPull J K A u).obj (Qh.obj X)) ≫
      (totalRightDerived (Γ K)).map ((eqToIso hpull).hom.app (Qh.obj X) ≫
        L.mapDerivedCategoryFactorsh.hom.app X) =
    Qh.map ((NatTrans.mapHomotopyCategory s (.up ℤ)).app X ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (L ⋙ Γ K)) (.up ℤ)).inv.app X) ≫
      ((homotopyMap (Γ K)).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app ((L.mapHomotopyCategory (.up ℤ)).obj X)

/-- Characterizing unit equation for `PullbackFinal.sectionsPush` on the homotopy category. -/
@[expose] def SectionsPushUnit : Prop :=
  let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let t := underivedSectionsIso J K A u
  ∀ X : HomotopyCategory (Sheaf K (ModuleCat.{1} A)) (.up ℤ),
    ((homotopyMap (Γ K)).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
      (eqToIso (RΓ_def K A)).inv.app (Qh.obj X) ≫
      (sectionsPush J K A u).hom.app (Qh.obj X) ≫
      (eqToIso (RΓ_def J A)).hom.app ((derivedPush J K A u).obj (Qh.obj X)) =
    Qh.map ((Functor.mapHomotopyCategoryCompIso t (.up ℤ)).inv.app X) ≫
      ((homotopyMap (Γ J)).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app ((R.mapHomotopyCategory (.up ℤ)).obj X) ≫
      (totalRightDerived (Γ J)).map (((homotopyMap R).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X)

/-- Characterizing unit equation for `InvertMu.pushSections` on the homotopy category. -/
@[expose] def PushSectionsUnit : Prop :=
  let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let t := underivedSectionsIso J K A u
  ∀ X : HomotopyCategory (Sheaf K (ModuleCat.{1} A)) (.up ℤ),
    ((homotopyMap (Γ K)).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
      (InvertMu.pushSections J K A u).inv.app (Qh.obj X) =
    Qh.map ((Functor.mapHomotopyCategoryCompIso t (.up ℤ)).inv.app X) ≫
      ((homotopyMap (Γ J)).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app ((R.mapHomotopyCategory (.up ℤ)).obj X) ≫
      (totalRightDerived (Γ J)).map (((homotopyMap R).totalRightDerivedUnit Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X)

/-- `InvertMu.pushSections` agrees with `(PullbackFinal.sectionsPush).symm` under `RΓ_def`. -/
theorem pushSections_inv_eq_sectionsPush
    (hs : SectionsPushUnit J K A u) (hp : PushSectionsUnit J K A u) :
    (InvertMu.pushSections J K A u).inv =
      (eqToIso (RΓ_def K A)).inv ≫ (sectionsPush J K A u).hom ≫
        Functor.whiskerLeft (derivedPush J K A u) (eqToIso (RΓ_def J A)).hom := by
  apply Functor.rightDerived_ext (totalRightDerived (Γ K))
    ((homotopyMap (Γ K)).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ)))
    (HomotopyCategory.quasiIso _ (.up ℤ))
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app]
  exact (hp X).trans (hs X).symm

/-- Forward direction: `InvertMu.pushSections.hom` agrees with `(sectionsPush).inv` under `RΓ_def`. -/
theorem pushSections_hom_eq_sectionsPush_inv
    (hs : SectionsPushUnit J K A u) (hp : PushSectionsUnit J K A u)
    (X : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    (eqToIso (RΓ_def J A)).hom.app ((derivedPush J K A u).obj X) ≫
      (InvertMu.pushSections J K A u).hom.app X ≫ (eqToIso (RΓ_def K A)).inv.app X =
    (sectionsPush J K A u).inv.app X := by
  let eJ := eqToIso (RΓ_def J A)
  let eK := eqToIso (RΓ_def K A)
  have heq : (InvertMu.pushSections J K A u).inv.app X =
      eK.inv.app X ≫ (sectionsPush J K A u).hom.app X ≫ eJ.hom.app ((derivedPush J K A u).obj X) :=
    NatTrans.congr_app (pushSections_inv_eq_sectionsPush J K A u hs hp) X
  rw [← cancel_epi ((sectionsPush J K A u).hom.app X)]
  have h1 : (sectionsPush J K A u).hom.app X ≫
      eJ.hom.app ((derivedPush J K A u).obj X) =
      eK.hom.app X ≫ (InvertMu.pushSections J K A u).inv.app X := by
    rw [heq]
    erw [Iso.hom_inv_id_app_assoc]
  erw [Iso.hom_inv_id_app, ← Category.assoc, h1, Category.assoc]
  erw [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]

/-- Homotopy-category compatibility between `sectionsUnit` and `underivedSectionsIso`. -/
private theorem homotopySectionsCancel (X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ)) :
    letI := inverseImageLex J K A u
    letI : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
      Functor.additive_of_preserves_binary_products _
    let L := u.sheafPullback (ModuleCat.{1} A) J K
    let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
    let t := underivedSectionsIso J K A u
    let s : Γ J ⟶ L ⋙ Γ K :=
      (Functor.leftUnitor _).inv ≫ Functor.whiskerRight adj.unit (Γ J) ≫
        (Functor.associator L R (Γ J)).hom ≫ Functor.whiskerLeft L t.hom
    (NatTrans.mapHomotopyCategory s (.up ℤ)).app X ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (L ⋙ Γ K)) (.up ℤ)).inv.app X ≫
      (Functor.mapHomotopyCategoryCompIso t (.up ℤ)).inv.app
        ((L.mapHomotopyCategory (.up ℤ)).obj X) =
    ((Γ J).mapHomotopyCategory (.up ℤ)).map
      ((adj.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app X) := by
  intro L R adj t s
  obtain ⟨X⟩ := X
  let Q := HomotopyCategory.quotient (ModuleCat.{1} A) (.up ℤ)
  change Q.map _ ≫ Q.map _ ≫ Q.map _ = Q.map _
  rw [← Q.map_comp, ← Q.map_comp]
  apply congrArg Q.map
  apply HomologicalComplex.Hom.ext
  funext i
  change ((Γ J).map (adj.unit.app (X.X i)) ≫ t.hom.app (L.obj (X.X i))) ≫
      𝟙 _ ≫ t.inv.app (L.obj (X.X i)) = (Γ J).map (adj.unit.app (X.X i))
  simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

/-- `pullSections` agrees with `sectionsMap` applied to the derived adjunction unit. -/
theorem pullSections_eq_sectionsMap_unit
    (hpull : DerivedPullEq J K A u)
    (hadj : SiteAdjunctionUnit J K A u hpull)
    (hpsec : PullSectionsUnit J K A u hpull)
    (hspush : SectionsPushUnit J K A u)
    (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    (pullSections J K A u).app X =
      sectionsMap J K A u ((siteAdjunction J K A u).unit.app X) := by
  suffices hnat :
      pullSections J K A u ≫ Functor.whiskerLeft (derivedPull J K A u) (sectionsPush J K A u).hom =
        Functor.whiskerRight (siteAdjunction J K A u).unit (RΓ J A) by
    have hX := NatTrans.congr_app hnat X
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hX
    unfold sectionsMap
    rw [← hX, Category.assoc]
    erw [Iso.hom_inv_id_app, Category.comp_id]
  let eJ := eqToIso (RΓ_def J A)
  let eK := eqToIso (RΓ_def K A)
  have := inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  let t := underivedSectionsIso J K A u
  let αJ := (homotopyMap (Γ J)).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))
  let αK := (homotopyMap (Γ K)).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))
  let αR := (homotopyMap R).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso _ (.up ℤ))
  have htr : eJ.inv ≫ pullSections J K A u ≫
        Functor.whiskerLeft (derivedPull J K A u) (sectionsPush J K A u).hom ≫
        Functor.whiskerLeft (derivedPull J K A u ⋙ derivedPush J K A u) eJ.hom =
      eJ.inv ≫ Functor.whiskerRight (siteAdjunction J K A u).unit (RΓ J A) ≫
        Functor.whiskerLeft (derivedPull J K A u ⋙ derivedPush J K A u) eJ.hom := by
    apply Functor.rightDerived_ext (totalRightDerived (Γ J)) αJ
      (HomotopyCategory.quasiIso _ (.up ℤ))
    apply NatTrans.ext
    funext Y
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj]
    let fY : (derivedPull J K A u).obj (Qh.obj Y) ⟶ Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y) :=
      (eqToIso hpull).hom.app (Qh.obj Y) ≫ L.mapDerivedCategoryFactorsh.hom.app Y
    have : IsIso fY := by unfold fY; infer_instance
    rw [← cancel_mono ((totalRightDerived (Γ J)).map ((derivedPush J K A u).map fY))]
    simp only [Category.assoc]
    have hnat_sp : (sectionsPush J K A u).hom.app ((derivedPull J K A u).obj (Qh.obj Y)) ≫
        (RΓ J A).map ((derivedPush J K A u).map fY) =
      (RΓ K A).map fY ≫ (sectionsPush J K A u).hom.app (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) :=
      ((sectionsPush J K A u).hom.naturality fY).symm
    have hnat_eJ (Z₁ Z₂ : DerivedCategory (Sheaf J (ModuleCat.{1} A))) (g : Z₁ ⟶ Z₂) :
        eJ.hom.app Z₁ ≫ (totalRightDerived (Γ J)).map g = (RΓ J A).map g ≫ eJ.hom.app Z₂ :=
      (eJ.hom.naturality g).symm
    have hnat_eJinv (Z₁ Z₂ : DerivedCategory (Sheaf J (ModuleCat.{1} A))) (g : Z₁ ⟶ Z₂) :
        eJ.inv.app Z₁ ≫ (RΓ J A).map g = (totalRightDerived (Γ J)).map g ≫ eJ.inv.app Z₂ :=
      (eJ.inv.naturality g).symm
    have hnat_eK (Z₁ Z₂ : DerivedCategory (Sheaf K (ModuleCat.{1} A))) (g : Z₁ ⟶ Z₂) :
        eK.inv.app Z₁ ≫ (RΓ K A).map g = (totalRightDerived (Γ K)).map g ≫ eK.inv.app Z₂ :=
      (eK.inv.naturality g).symm
    have hL :
        αJ.app Y ≫ eJ.inv.app (Qh.obj Y) ≫ (pullSections J K A u).app (Qh.obj Y) ≫
          (sectionsPush J K A u).hom.app ((derivedPull J K A u).obj (Qh.obj Y)) ≫
          eJ.hom.app ((derivedPush J K A u).obj ((derivedPull J K A u).obj (Qh.obj Y))) ≫
          (totalRightDerived (Γ J)).map ((derivedPush J K A u).map fY) =
        Qh.map (((Γ J).mapHomotopyCategory (.up ℤ)).map
          ((adj.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app Y)) ≫
          αJ.app ((R.mapHomotopyCategory (.up ℤ)).obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
          (totalRightDerived (Γ J)).map (αR.app ((L.mapHomotopyCategory (.up ℤ)).obj Y)) := by
      have hstep1 :
          (sectionsPush J K A u).hom.app ((derivedPull J K A u).obj (Qh.obj Y)) ≫
            eJ.hom.app ((derivedPush J K A u).obj ((derivedPull J K A u).obj (Qh.obj Y))) ≫
            (totalRightDerived (Γ J)).map ((derivedPush J K A u).map fY) =
          (RΓ K A).map fY ≫
            (sectionsPush J K A u).hom.app (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
            eJ.hom.app ((derivedPush J K A u).obj (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y))) := by
        rw [hnat_eJ, ← Category.assoc, hnat_sp, Category.assoc]
      have hstep2 :
          (RΓ K A).map fY =
            eK.hom.app ((derivedPull J K A u).obj (Qh.obj Y)) ≫
            (totalRightDerived (Γ K)).map fY ≫
            eK.inv.app (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) := by
        rw [← hnat_eK, Iso.hom_inv_id_app_assoc]
      have h1_step :
          αJ.app Y ≫ eJ.inv.app (Qh.obj Y) ≫ (pullSections J K A u).app (Qh.obj Y) ≫
            eK.hom.app ((derivedPull J K A u).obj (Qh.obj Y)) ≫
            (totalRightDerived (Γ K)).map fY =
          Qh.map ((NatTrans.mapHomotopyCategory
              ((Functor.leftUnitor _).inv ≫ Functor.whiskerRight adj.unit (Γ J) ≫
                (Functor.associator L R (Γ J)).hom ≫ Functor.whiskerLeft L t.hom) (.up ℤ)).app Y ≫
            (Functor.mapHomotopyCategoryCompIso (Iso.refl (L ⋙ Γ K)) (.up ℤ)).inv.app Y) ≫
            αK.app ((L.mapHomotopyCategory (.up ℤ)).obj Y) := hpsec Y
      have h1_r := congrArg
        (· ≫ eK.inv.app (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
          (sectionsPush J K A u).hom.app (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
          eJ.hom.app ((derivedPush J K A u).obj (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y))))
        h1_step
      have h2_r :
          αK.app ((L.mapHomotopyCategory (.up ℤ)).obj Y) ≫
            eK.inv.app (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
            (sectionsPush J K A u).hom.app (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
            eJ.hom.app ((derivedPush J K A u).obj (Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj Y))) =
          Qh.map ((Functor.mapHomotopyCategoryCompIso t (.up ℤ)).inv.app
              ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
            αJ.app ((R.mapHomotopyCategory (.up ℤ)).obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
            (totalRightDerived (Γ J)).map (αR.app ((L.mapHomotopyCategory (.up ℤ)).obj Y)) :=
        hspush ((L.mapHomotopyCategory (.up ℤ)).obj Y)
      rw [hstep1, hstep2]
      simp only [Category.assoc] at h1_r ⊢
      rw [h1_r, h2_r]
      dsimp only [Functor.comp_obj, derivedPush]
      rw [← Qh.map_comp_assoc, Category.assoc (NatTrans.mapHomotopyCategory _ _ |>.app Y),
        homotopySectionsCancel J K A u Y]
    have hR :
        αJ.app Y ≫ eJ.inv.app (Qh.obj Y) ≫ (RΓ J A).map ((siteAdjunction J K A u).unit.app (Qh.obj Y)) ≫
          eJ.hom.app ((derivedPush J K A u).obj ((derivedPull J K A u).obj (Qh.obj Y))) ≫
          (totalRightDerived (Γ J)).map ((derivedPush J K A u).map fY) =
        Qh.map (((Γ J).mapHomotopyCategory (.up ℤ)).map
          ((adj.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app Y)) ≫
          αJ.app ((R.mapHomotopyCategory (.up ℤ)).obj ((L.mapHomotopyCategory (.up ℤ)).obj Y)) ≫
          (totalRightDerived (Γ J)).map (αR.app ((L.mapHomotopyCategory (.up ℤ)).obj Y)) := by
      have hnat_u := αJ.naturality ((adj.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app Y)
      rw [← Category.assoc (eJ.inv.app _), hnat_eJinv, Category.assoc]
      dsimp only [Functor.comp_obj]
      rw [Iso.inv_hom_id_app_assoc, ← (totalRightDerived (Γ J)).map_comp]
      erw [hadj Y]
      dsimp only [derivedPush, Functor.comp_obj, Functor.id_obj]
      rw [(totalRightDerived (Γ J)).map_comp, ← Category.assoc]
      erw [← hnat_u]
      simp only [Category.assoc]
      rfl
    exact hL.trans hR.symm
  have htr' := congrArg (fun a => eJ.hom ≫ a ≫
    Functor.whiskerLeft (derivedPull J K A u ⋙ derivedPush J K A u) eJ.inv) htr
  apply NatTrans.ext
  funext Y
  have hY := NatTrans.congr_app htr' Y
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app,
    Category.comp_id] at hY
  exact hY

/-- Evaluating `pullSections` followed by `RΓ.map g` equals `sectionsMap` on the transpose of `g`. -/
theorem pullSections_comp_map_eq_sectionsMap
    (hpull : DerivedPullEq J K A u)
    (hadj : SiteAdjunctionUnit J K A u hpull)
    (hpsec : PullSectionsUnit J K A u hpull)
    (hspush : SectionsPushUnit J K A u)
    {M : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (g : (derivedPull J K A u).obj M ⟶ N) :
    (pullSections J K A u).app M ≫ (RΓ K A).map g =
      sectionsMap J K A u ((siteAdjunction J K A u).homEquiv _ _ g) := by
  rw [pullSections_eq_sectionsMap_unit J K A u hpull hadj hpsec hspush M]
  unfold sectionsMap
  rw [Adjunction.homEquiv_unit, (RΓ J A).map_comp, Category.assoc]
  have hnat : (sectionsPush J K A u).inv.app ((derivedPull J K A u).obj M) ≫ (RΓ K A).map g =
      (RΓ J A).map ((derivedPush J K A u).map g) ≫ (sectionsPush J K A u).inv.app N :=
    ((sectionsPush J K A u).inv.naturality g).symm
  rw [hnat, Category.assoc]

end SiteUnits

section

private theorem strip2_diagram {C : Type*} [Category* C]
    {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : C}
    (gZE : A₁ ≅ A₂) (gZD : B₁ ≅ B₂) (gTE : C₁ ≅ C₂) (gTD : D₁ ≅ D₂)
    (pE : A₂ ≅ C₂) (pD : B₂ ≅ D₂) (sE : C₁ ≅ A₁) (sD : D₁ ≅ B₁)
    (mF : A₁ ⟶ B₁) (mP : C₁ ⟶ D₁)
    (hD : gZD.hom ≫ pD.hom ≫ gTD.inv = sD.inv)
    (hE : gZE.hom ≫ pE.hom ≫ gTE.inv = sE.inv)
    (hmid : sE.hom ≫ mF ≫ sD.inv = mP) :
    gZE.inv ≫ mF ≫ gZD.hom ≫ pD.hom = pE.hom ≫ gTE.inv ≫ mP ≫ gTD.hom := by
  have h1 : pE.hom ≫ gTE.inv ≫ sE.hom = gZE.inv := by
    rw [← cancel_epi gZE.hom, Iso.hom_inv_id, ← Category.assoc, ← Category.assoc,
      Category.assoc gZE.hom, hE, Iso.inv_hom_id]
  have h2 : sD.inv ≫ gTD.hom = gZD.hom ≫ pD.hom := by
    rw [← hD, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hmid, ← h1, ← h2]
  simp only [Category.assoc]

end

section Strip2

open Analytification ProEtale
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}}
    {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "ZD" => formalZariski p
local notation "ZE" => formalZariski q
local notation "TD" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "TE" => ProEtale.analyticTopology E.rigid (rigid_analytic E)
local notation "u" f:max hf:max => formalOpenMap f hf
local notation "v" f:max hf:max => proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)

/-- Cancellation across the specialization square `RνFormalChangeIso`:
global sections of `beforeEtaPush` intertwine `sectionsPush` with `sectionsMap` on pro-étale sites. -/
theorem sectionsMap_beforeEtaPush (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (sectionsPush ZE TE A (ν_formal E)).hom.app (formalPeriodComplex c E) ≫
      sectionsMap ZE ZD A (u f hf) (beforeEtaPush c D E f hf) ≫
      (sectionsPush ZD TD A (ν_formal D)).inv.app (formalPeriodComplex c D) =
    sectionsMap TE TD A (v f hf) (formalPeriodComplex_pullback c D E f hf) := by
  have : (ν_formal E ⋙ v f hf).IsContinuous ZE TD :=
    Functor.isContinuous_comp (ν_formal E) (v f hf) ZE TE TD
  let w := ν_formal E ⋙ v f hf
  have : RepresentablyFlat w := inferInstanceAs (RepresentablyFlat (ν_formal E ⋙ v f hf))
  let tri₁ := derivedPushTriangle ZE ZD TD A (u f hf) (ν_formal D) w (formalMap_νChange D E f hf).symm
  let tri₂ := derivedPushTriangle ZE TE TD A (ν_formal E) (v f hf) w (Iso.refl w)
  have hcomp₁ := sectionsPush_comp ZE ZD TD A (u f hf) (ν_formal D) w
    (formalMap_νChange D E f hf).symm (formalPeriodComplex c D)
  have hcomp₂ := sectionsPush_comp ZE TE TD A (ν_formal E) (v f hf) w
    (Iso.refl w) (formalPeriodComplex c D)
  have hRν : (PullbackClosure.RνFormalChangeIso A D E f hf).inv.app (formalPeriodComplex c D) =
      tri₂.inv.app (formalPeriodComplex c D) ≫ tri₁.hom.app (formalPeriodComplex c D) := rfl
  unfold sectionsMap beforeEtaPush
  dsimp only [RνFormal] at hRν ⊢
  have hnatE : (sectionsPush ZE TE A (ν_formal E)).hom.app (formalPeriodComplex c E) ≫
      (RΓ ZE A).map ((derivedPush ZE TE A (ν_formal E)).map (formalPeriodComplex_pullback c D E f hf)) =
    (RΓ TE A).map (formalPeriodComplex_pullback c D E f hf) ≫
      (sectionsPush ZE TE A (ν_formal E)).hom.app
        ((derivedPush TE TD A (v f hf)).obj (formalPeriodComplex c D)) :=
    ((sectionsPush ZE TE A (ν_formal E)).hom.naturality (formalPeriodComplex_pullback c D E f hf)).symm
  rw [(RΓ ZE A).map_comp, hRν, (RΓ ZE A).map_comp,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, hnatE]
  simp only [Category.assoc]
  apply congrArg ((RΓ TE A).map (formalPeriodComplex_pullback c D E f hf) ≫ ·)
  rw [← cancel_epi ((sectionsPush TE TD A (v f hf)).hom.app (formalPeriodComplex c D))]
  erw [Iso.hom_inv_id_app]
  calc (sectionsPush TE TD A (v f hf)).hom.app (formalPeriodComplex c D) ≫
        (sectionsPush ZE TE A (ν_formal E)).hom.app
          ((derivedPush TE TD A (v f hf)).obj (formalPeriodComplex c D)) ≫
        (RΓ ZE A).map (tri₂.inv.app (formalPeriodComplex c D)) ≫
        (RΓ ZE A).map (tri₁.hom.app (formalPeriodComplex c D)) ≫
        (sectionsPush ZE ZD A (u f hf)).inv.app ((derivedPush ZD TD A (ν_formal D)).obj (formalPeriodComplex c D)) ≫
        (sectionsPush ZD TD A (ν_formal D)).inv.app (formalPeriodComplex c D)
      = ((sectionsPush ZE TD A w).hom.app (formalPeriodComplex c D) ≫
          (RΓ ZE A).map (tri₂.hom.app (formalPeriodComplex c D))) ≫
        (RΓ ZE A).map (tri₂.inv.app (formalPeriodComplex c D)) ≫
        (RΓ ZE A).map (tri₁.hom.app (formalPeriodComplex c D)) ≫
        (sectionsPush ZE ZD A (u f hf)).inv.app ((derivedPush ZD TD A (ν_formal D)).obj (formalPeriodComplex c D)) ≫
        (sectionsPush ZD TD A (ν_formal D)).inv.app (formalPeriodComplex c D) := by
          rw [← Category.assoc, ← hcomp₂]
    _ = ((sectionsPush ZE TD A w).hom.app (formalPeriodComplex c D) ≫
          (RΓ ZE A).map (tri₁.hom.app (formalPeriodComplex c D))) ≫
        (sectionsPush ZE ZD A (u f hf)).inv.app ((derivedPush ZD TD A (ν_formal D)).obj (formalPeriodComplex c D)) ≫
        (sectionsPush ZD TD A (ν_formal D)).inv.app (formalPeriodComplex c D) := by
          simp only [Category.assoc, ← (RΓ ZE A).map_comp_assoc, Iso.hom_inv_id_app_assoc]
    _ = ((sectionsPush ZD TD A (ν_formal D)).hom.app (formalPeriodComplex c D) ≫
          (sectionsPush ZE ZD A (u f hf)).hom.app ((derivedPush ZD TD A (ν_formal D)).obj (formalPeriodComplex c D))) ≫
        (sectionsPush ZE ZD A (u f hf)).inv.app ((derivedPush ZD TD A (ν_formal D)).obj (formalPeriodComplex c D)) ≫
        (sectionsPush ZD TD A (ν_formal D)).inv.app (formalPeriodComplex c D) := by
          rw [hcomp₁]
    _ = 𝟙 _ := by
          simp only [Category.assoc]
          erw [Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]

/-- Strip 2: the pre-décalage pullback on formal global sections matches
`sectionsMap` on `formalPeriodComplex_pullback` across `formalPushSections`. -/
theorem strip2_formalPushSections (f : Y ⟶ Z) (hf : f ≫ q = p)
    (hpull : DerivedPullEq ZE ZD A (u f hf))
    (hadj : SiteAdjunctionUnit ZE ZD A (u f hf) hpull)
    (hpsec : PullSectionsUnit ZE ZD A (u f hf) hpull)
    (hspush_u : SectionsPushUnit ZE ZD A (u f hf))
    (hspush_D : SectionsPushUnit ZD TD A (ν_formal D))
    (hspush_E : SectionsPushUnit ZE TE A (ν_formal E))
    (hpush_D : PushSectionsUnit ZD TD A (ν_formal D))
    (hpush_E : PushSectionsUnit ZE TE A (ν_formal E))
    (hfp_D : InvertMu.formalPushSections A D = InvertMu.pushSections ZD TD A (ν_formal D))
    (hfp_E : InvertMu.formalPushSections A E = InvertMu.pushSections ZE TE A (ν_formal E)) :
    (eqToIso (RΓ_def ZE A : RΓ ZE A = InvertMu.globalSections ZE A)).inv.app
        ((RνFormal A E).obj (formalPeriodComplex c E)) ≫
      ((formalPullSections A f hf).app ((RνFormal A E).obj (formalPeriodComplex c E)) ≫
        (RΓ ZD A).map (formalBeforeEta c D E f hf)) ≫
      (eqToIso (RΓ_def ZD A : RΓ ZD A = InvertMu.globalSections ZD A)).hom.app
        ((RνFormal A D).obj (formalPeriodComplex c D)) ≫
      (InvertMu.formalPushSections A D).hom.app (formalPeriodComplex c D) =
    (InvertMu.formalPushSections A E).hom.app (formalPeriodComplex c E) ≫
      (eqToIso (RΓ_def TE A : RΓ TE A = InvertMu.globalSections TE A)).inv.app
        (formalPeriodComplex c E) ≫
      sectionsMap TE TD A (v f hf) (formalPeriodComplex_pullback c D E f hf) ≫
      (eqToIso (RΓ_def TD A : RΓ TD A = InvertMu.globalSections TD A)).hom.app
        (formalPeriodComplex c D) := by
  let gZE : RΓ ZE A ≅ InvertMu.globalSections ZE A := eqToIso (RΓ_def ZE A)
  let gZD : RΓ ZD A ≅ InvertMu.globalSections ZD A := eqToIso (RΓ_def ZD A)
  let gTE : RΓ TE A ≅ InvertMu.globalSections TE A := eqToIso (RΓ_def TE A)
  let gTD : RΓ TD A ≅ InvertMu.globalSections TD A := eqToIso (RΓ_def TD A)
  change gZE.inv.app ((RνFormal A E).obj (formalPeriodComplex c E)) ≫
      ((formalPullSections A f hf).app ((RνFormal A E).obj (formalPeriodComplex c E)) ≫
        (RΓ ZD A).map (formalBeforeEta c D E f hf)) ≫
      gZD.hom.app ((RνFormal A D).obj (formalPeriodComplex c D)) ≫
      (InvertMu.formalPushSections A D).hom.app (formalPeriodComplex c D) =
    (InvertMu.formalPushSections A E).hom.app (formalPeriodComplex c E) ≫
      gTE.inv.app (formalPeriodComplex c E) ≫
      sectionsMap TE TD A (v f hf) (formalPeriodComplex_pullback c D E f hf) ≫
      gTD.hom.app (formalPeriodComplex c D)
  have h1 : (formalPullSections A f hf).app ((RνFormal A E).obj (formalPeriodComplex c E)) ≫
      (RΓ ZD A).map (formalBeforeEta c D E f hf) =
      sectionsMap ZE ZD A (u f hf) (beforeEtaPush c D E f hf) := by
    rw [formalPullSections_eq]
    have h2 := pullSections_comp_map_eq_sectionsMap ZE ZD A (u f hf) hpull hadj hpsec hspush_u
      (formalBeforeEta c D E f hf)
    have h3 : (siteAdjunction ZE ZD A (u f hf)).homEquiv _ _ (formalBeforeEta c D E f hf) =
        beforeEtaPush c D E f hf := by
      have h := formalBeforeEta_adj c D E f hf
      rw [formalPullAdjunction_eq] at h
      exact h
    exact h2.trans (congrArg (sectionsMap ZE ZD A (u f hf)) h3)
  rw [h1]
  have hD : gZD.hom.app ((RνFormal A D).obj (formalPeriodComplex c D)) ≫
      (InvertMu.formalPushSections A D).hom.app (formalPeriodComplex c D) ≫
      gTD.inv.app (formalPeriodComplex c D) =
      (sectionsPush ZD TD A (ν_formal D)).inv.app (formalPeriodComplex c D) := by
    have h := pushSections_hom_eq_sectionsPush_inv ZD TD A (ν_formal D) hspush_D hpush_D
      (formalPeriodComplex c D)
    have hfp := congrArg (fun e => e.hom.app (formalPeriodComplex c D)) hfp_D
    exact (congrArg (fun k => gZD.hom.app _ ≫ k ≫ gTD.inv.app _) hfp).trans h
  have hE : gZE.hom.app ((RνFormal A E).obj (formalPeriodComplex c E)) ≫
      (InvertMu.formalPushSections A E).hom.app (formalPeriodComplex c E) ≫
      gTE.inv.app (formalPeriodComplex c E) =
      (sectionsPush ZE TE A (ν_formal E)).inv.app (formalPeriodComplex c E) := by
    have h := pushSections_hom_eq_sectionsPush_inv ZE TE A (ν_formal E) hspush_E hpush_E
      (formalPeriodComplex c E)
    have hfp := congrArg (fun e => e.hom.app (formalPeriodComplex c E)) hfp_E
    exact (congrArg (fun k => gZE.hom.app _ ≫ k ≫ gTE.inv.app _) hfp).trans h
  exact strip2_diagram
    (gZE.app ((RνFormal A E).obj (formalPeriodComplex c E)))
    (gZD.app ((RνFormal A D).obj (formalPeriodComplex c D)))
    (gTE.app (formalPeriodComplex c E))
    (gTD.app (formalPeriodComplex c D))
    ((InvertMu.formalPushSections A E).app (formalPeriodComplex c E))
    ((InvertMu.formalPushSections A D).app (formalPeriodComplex c D))
    ((sectionsPush ZE TE A (ν_formal E)).app (formalPeriodComplex c E))
    ((sectionsPush ZD TD A (ν_formal D)).app (formalPeriodComplex c D))
    (sectionsMap ZE ZD A (u f hf) (beforeEtaPush c D E f hf))
    (sectionsMap TE TD A (v f hf) (formalPeriodComplex_pullback c D E f hf))
    hD hE (sectionsMap_beforeEtaPush c D E f hf)

end Strip2

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
