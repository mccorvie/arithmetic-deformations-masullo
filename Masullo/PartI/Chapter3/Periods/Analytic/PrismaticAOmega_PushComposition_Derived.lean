module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Decalage_Diagram
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactCompositionQhComparison

/-!
# Sections of derived direct images and exact reindexing

Paper: Complete, Theorem I.3.5.3.1, p. 102. For a left exact functor followed by an exact one,
the comparison of derived composites is computed on K-injective complexes by derived units. We use
this to compose two such comparisons.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf ProperPullback
attribute [local instance] HasDerivedCategory.standard

local notation "R" F:max => totalRightDerived F
local notation "M" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "δ" e:max => derivedComposite _ _ _ e
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "κ" e:max => Iso.inv (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactorsh F

section

variable {C B E : Type 2} [Category.{1} C] [Category.{1} B] [Category.{1} E]
    [Abelian C] [Abelian B] [Abelian E] [IsGrothendieckAbelian.{1} C]
    [IsGrothendieckAbelian.{1} B]

/-- The defining equation of the comparison of derived composites, on one complex. -/
theorem composite_unit (F : C ⥤ B) (G : B ⥤ E) (K : C ⥤ E) [F.Additive] [G.Additive] [K.Additive]
    (f : F ⋙ G ≅ K) (X : HomotopyCategory C (.up ℤ)) :
    (η K).app X ≫ (δ f).app (Qh.obj X) =
      Qh.map ((κ f).app X) ≫ (η G).app ((M F).obj X) ≫ (R G).map ((η F).app X) := by
  have h := NatTrans.congr_app (derivedComposite_unit F G K f) X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at h
  exact h

omit [IsGrothendieckAbelian.{1} B] in
/-- The comparison for a functor followed by an exact functor, on one complex. -/
theorem postExact_unit (F : C ⥤ B) (V : B ⥤ E) [F.Additive] [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (X : HomotopyCategory C (.up ℤ)) :
    (η (F ⋙ V)).app X ≫ (derivedPostExactModel F V).hom.app (Qh.obj X) =
      Qh.map ((κ (Iso.refl (F ⋙ V))).app X) ≫ (φ V).inv.app ((M F).obj X) ≫
        (D V).map ((η F).app X) := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  unfold derivedPostExactModel
  rw [Functor.rightDerivedNatIso_hom]
  refine (Functor.rightDerivedNatTrans_app _ _ _ _ _ _ X).trans ?_
  simp only [Iso.trans_hom, NatTrans.comp_app, totalRightDerivedCompUnit,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]

/-- Compare applying a left exact functor after a derived direct image with an exact reindexing
after the corresponding left exact functor. -/
@[expose] def exactReindex {C' B' : Type 2} [Category.{1} C'] [Category.{1} B'] [Abelian C']
    [Abelian B'] (U : B ⥤ C) (S : C ⥤ C') (T : B ⥤ B') (V : B' ⥤ C') [U.Additive] [S.Additive]
    [T.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (e : U ⋙ S ≅ T ⋙ V) [IsIso (δ e)] : R U ⋙ R S ≅ R T ⋙ D V :=
  (asIso (δ e)).symm ≪≫ derivedPostExactModel T V

/-- The reindexing comparison is determined on homotopy complexes by the derived units. -/
theorem exactReindex_unit {C' B' : Type 2} [Category.{1} C'] [Category.{1} B'] [Abelian C']
    [Abelian B'] (U : B ⥤ C) (S : C ⥤ C') (T : B ⥤ B') (V : B' ⥤ C') [U.Additive] [S.Additive]
    [T.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (e : U ⋙ S ≅ T ⋙ V) [IsIso (δ e)] (X : HomotopyCategory B (.up ℤ)) :
    (η S).app ((M U).obj X) ≫ (R S).map ((η U).app X) ≫
        (exactReindex U S T V e).hom.app (Qh.obj X) =
      Qh.map ((Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom.app X ≫
        (κ (Iso.refl (T ⋙ V))).app X) ≫ (φ V).inv.app ((M T).obj X) ≫ (D V).map ((η T).app X) := by
  have h : (η S).app ((M U).obj X) ≫ (R S).map ((η U).app X) =
      Qh.map ((Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom.app X) ≫
        (η (T ⋙ V)).app X ≫ (δ e).app (Qh.obj X) := by
    rw [composite_unit, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm
  have hi : (δ e).app (Qh.obj X) ≫ (inv (δ e)).app (Qh.obj X) = 𝟙 _ := by
    rw [← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app]
  rw [← Category.assoc, h, exactReindex, Iso.trans_hom, Iso.symm_hom, asIso_inv, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [reassoc_of% hi, postExact_unit, Functor.map_comp, Category.assoc]

end

section

variable {A₁ A₂ A₃ : Type 2} [Category.{1} A₁] [Category.{1} A₂] [Category.{1} A₃]
    [Abelian A₁] [Abelian A₂] [Abelian A₃] (P : A₁ ⥤ A₂) (Q : A₂ ⥤ A₃) (S : A₁ ⥤ A₃)
    [P.Additive] [Q.Additive] [S.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S]

omit [PreservesFiniteLimits S] [PreservesFiniteColimits S] [S.Additive] in
/-- The two constructions of the composition isomorphism for exact functors agree. -/
theorem exactComp_eq : Functor.mapDerivedCategoryCompIso P Q =
    Stacks.DerivedFunctor.mapDerivedCategoryCompIso P Q := by
  apply Iso.ext
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso A₁ (ComplexShape.up ℤ))
  intro K
  refine (Functor.mapDerivedCategoryCompIso_hom_app_Q_obj P Q K).trans
    (Eq.trans ?_ (Stacks.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Q P Q K).symm)
  refine congrArg (fun x => (D Q).map (P.mapDerivedCategoryFactors.hom.app K) ≫
    Q.mapDerivedCategoryFactors.hom.app ((P.mapHomologicalComplex _).obj K) ≫ x) ?_
  exact (congrArg (fun x => x ≫ (P ⋙ Q).mapDerivedCategoryFactors.inv.app K)
    (DerivedCategory.Q.map_id _)).trans (Category.id_comp _)

/-- Derive a transformation from one exact functor into the composite of two exact functors. -/
@[expose] def exactTransfer (ρ : S ⟶ P ⋙ Q) : D S ⟶ D P ⋙ D Q :=
  derivedNatTrans S (P ⋙ Q) ρ ≫ (Functor.mapDerivedCategoryCompIso P Q).inv

/-- The derived transformation is the original one on homotopy complexes. -/
theorem exactTransfer_app_Qh (ρ : S ⟶ P ⋙ Q) (X : HomotopyCategory A₁ (.up ℤ)) :
    (φ S).inv.app X ≫ (exactTransfer P Q S ρ).app (Qh.obj X) =
      Qh.map ((NatTrans.mapHomotopyCategory ρ (.up ℤ)).app X ≫
        (κ (Iso.refl (P ⋙ Q))).app X) ≫ (φ Q).inv.app ((M P).obj X) ≫
          (D Q).map ((φ P).inv.app X) := by
  have hc : (Functor.mapDerivedCategoryCompIso P Q).inv.app (Qh.obj X) =
      (φ (P ⋙ Q)).hom.app X ≫ Qh.map ((κ (Iso.refl (P ⋙ Q))).app X) ≫
        (φ Q).inv.app ((M P).obj X) ≫ (D Q).map ((φ P).inv.app X) := by
    have h := (congrArg (fun i => i.hom.app (Qh.obj X)) (exactComp_eq P Q)).trans
      (Stacks.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Qh P Q X)
    have hk : (κ (Iso.refl (P ⋙ Q))).app X = 𝟙 _ := by
      obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
      exact (HomotopyCategory.quotient _ _).map_id _
    have hq : Qh.map ((κ (Iso.refl (P ⋙ Q))).app X) = 𝟙 _ :=
      (congrArg Qh.map hk).trans (Qh.map_id _)
    let a := (Functor.mapDerivedCategoryCompIso P Q).app (Qh.obj X)
    let b := (D Q).mapIso ((φ P).app X) ≪≫ (φ Q).app ((M P).obj X) ≪≫ ((φ (P ⋙ Q)).app X).symm
    have hab : a = b := Iso.ext h
    refine (congrArg Iso.inv hab).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (fun x => (φ (P ⋙ Q)).hom.app X ≫ x) ?_
    exact ((congrArg (fun x => x ≫ (φ Q).inv.app ((M P).obj X) ≫ (D Q).map ((φ P).inv.app X))
      hq).trans (Category.id_comp _)).symm
  rw [exactTransfer, NatTrans.comp_app, derivedNatTrans_app_Qh, hc]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]

end

section

variable {C B E C' B' E' : Type 2} [Category.{1} C] [Category.{1} B] [Category.{1} E]
    [Category.{1} C'] [Category.{1} B'] [Category.{1} E']
    [Abelian C] [Abelian B] [Abelian E] [Abelian C'] [Abelian B'] [Abelian E']
    [IsGrothendieckAbelian.{1} C] [IsGrothendieckAbelian.{1} B] [IsGrothendieckAbelian.{1} E]
    (U : B ⥤ C) (V : E ⥤ B) (W : E ⥤ C) (Sc : C ⥤ C') (Sb : B ⥤ B') (Se : E ⥤ E')
    (Ru : B' ⥤ C') (Rv : E' ⥤ B') (Rw : E' ⥤ C')
    [U.Additive] [V.Additive] [W.Additive] [Sc.Additive] [Sb.Additive] [Se.Additive]
    [Ru.Additive] [Rv.Additive] [Rw.Additive]
    [PreservesFiniteLimits Ru] [PreservesFiniteColimits Ru]
    [PreservesFiniteLimits Rv] [PreservesFiniteColimits Rv]
    [PreservesFiniteLimits Rw] [PreservesFiniteColimits Rw]
    (eu : U ⋙ Sc ≅ Sb ⋙ Ru) (ev : V ⋙ Sb ≅ Se ⋙ Rv) (ew : W ⋙ Sc ≅ Se ⋙ Rw)
    [IsIso (δ eu)] [IsIso (δ ev)] [IsIso (δ ew)] (t : V ⋙ U ≅ W) (ρ : Rw ⟶ Rv ⋙ Ru)

/-- Exact reindexings compose on every complex represented by a homotopy complex, after
precomposition with the derived units. -/
theorem exactReindex_comp_unit
    (h : ∀ X, ew.hom.app X ≫ ρ.app (Se.obj X) =
      Sc.map (t.inv.app X) ≫ eu.hom.app (V.obj X) ≫ Ru.map (ev.hom.app X))
    (X : HomotopyCategory E (.up ℤ)) :
    ((η Sc).app ((M W).obj X) ≫ (R Sc).map ((η W).app X)) ≫
        (exactReindex W Sc Se Rw ew).hom.app (Qh.obj X) ≫
          (exactTransfer Rv Ru Rw ρ).app ((R Se).obj (Qh.obj X)) =
      ((η Sc).app ((M W).obj X) ≫ (R Sc).map ((η W).app X)) ≫
        (R Sc).map ((δ t).app (Qh.obj X)) ≫
          (exactReindex U Sc Sb Ru eu).hom.app ((R V).obj (Qh.obj X)) ≫
            (D Ru).map ((exactReindex V Sb Se Rv ev).hom.app (Qh.obj X)) := by
  have hK : ((Functor.mapHomotopyCategoryCompIso ew (.up ℤ)).hom.app X ≫
        (κ (Iso.refl (Se ⋙ Rw))).app X) ≫
        (NatTrans.mapHomotopyCategory ρ (.up ℤ)).app ((M Se).obj X) ≫
        (κ (Iso.refl (Rv ⋙ Ru))).app ((M Se).obj X) =
      (M Sc).map ((κ t).app X) ≫
        ((Functor.mapHomotopyCategoryCompIso eu (.up ℤ)).hom.app ((M V).obj X) ≫
          (κ (Iso.refl (Sb ⋙ Ru))).app ((M V).obj X)) ≫
        (M Ru).map ((Functor.mapHomotopyCategoryCompIso ev (.up ℤ)).hom.app X ≫
          (κ (Iso.refl (Se ⋙ Rv))).app X) := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    have hc : ((Functor.mapHomologicalComplexCompIso ew (.up ℤ)).hom.app K ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (Se ⋙ Rw)) (.up ℤ)).inv.app K) ≫
        (NatTrans.mapHomologicalComplex ρ (.up ℤ)).app
          ((Se.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (Rv ⋙ Ru)) (.up ℤ)).inv.app
          ((Se.mapHomologicalComplex (.up ℤ)).obj K) =
      (Sc.mapHomologicalComplex (.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso t (.up ℤ)).inv.app K) ≫
        ((Functor.mapHomologicalComplexCompIso eu (.up ℤ)).hom.app
            ((V.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (Sb ⋙ Ru)) (.up ℤ)).inv.app
            ((V.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        (Ru.mapHomologicalComplex (.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso ev (.up ℤ)).hom.app K ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (Se ⋙ Rv)) (.up ℤ)).inv.app K) := by
      apply HomologicalComplex.Hom.ext
      funext i
      have he := h (K.X i)
      simp [Functor.mapHomologicalComplexCompIso] at he ⊢
      exact he
    exact congrArg (HomotopyCategory.quotient C' (.up ℤ)).map hc
  have ha := exactReindex_unit W Sc Se Rw ew X
  have hb := exactReindex_unit U Sc Sb Ru eu ((M V).obj X)
  have hc := exactReindex_unit V Sb Se Rv ev X
  have hd := composite_unit V U W t X
  have hr := exactTransfer_app_Qh Rv Ru Rw ρ ((M Se).obj X)
  have hn : (D Rw).map ((η Se).app X) ≫
      (exactTransfer Rv Ru Rw ρ).app ((R Se).obj (Qh.obj X)) =
      (exactTransfer Rv Ru Rw ρ).app (Qh.obj ((M Se).obj X)) ≫
        (D Ru).map ((D Rv).map ((η Se).app X)) :=
    (exactTransfer Rv Ru Rw ρ).naturality ((η Se).app X)
  have hm : Qh.map ((M Sc).map ((κ t).app X)) ≫ (η Sc).app ((M U).obj ((M V).obj X)) =
      (η Sc).app ((M W).obj X) ≫ (R Sc).map (Qh.map ((κ t).app X)) :=
    (η Sc).naturality ((κ t).app X)
  have hp : (R Sc).map ((R U).map ((η V).app X)) ≫
      (exactReindex U Sc Sb Ru eu).hom.app ((R V).obj (Qh.obj X)) =
      (exactReindex U Sc Sb Ru eu).hom.app (Qh.obj ((M V).obj X)) ≫
        (D Ru).map ((R Sb).map ((η V).app X)) :=
    (exactReindex U Sc Sb Ru eu).hom.naturality ((η V).app X)
  have hq := (φ Ru).inv.naturality ((Functor.mapHomotopyCategoryCompIso ev (.up ℤ)).hom.app X ≫
          (κ (Iso.refl (Se ⋙ Rv))).app X)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hq
  have hl : ((η Sc).app ((M W).obj X) ≫ (R Sc).map ((η W).app X)) ≫
        (exactReindex W Sc Se Rw ew).hom.app (Qh.obj X) ≫
          (exactTransfer Rv Ru Rw ρ).app ((R Se).obj (Qh.obj X)) =
      Qh.map (((Functor.mapHomotopyCategoryCompIso ew (.up ℤ)).hom.app X ≫
        (κ (Iso.refl (Se ⋙ Rw))).app X) ≫
        (NatTrans.mapHomotopyCategory ρ (.up ℤ)).app ((M Se).obj X) ≫
        (κ (Iso.refl (Rv ⋙ Ru))).app ((M Se).obj X)) ≫
        (φ Ru).inv.app ((M Rv).obj ((M Se).obj X)) ≫
          (D Ru).map ((φ Rv).inv.app ((M Se).obj X)) ≫ (D Ru).map ((D Rv).map ((η Se).app X)) := by
    rw [Category.assoc, reassoc_of% ha, hn, reassoc_of% hr, Qh.map_comp (_ ≫ _) (_ ≫ _),
      Category.assoc]
  have hs : ((η Sc).app ((M W).obj X) ≫ (R Sc).map ((η W).app X)) ≫
        (R Sc).map ((δ t).app (Qh.obj X)) ≫
          (exactReindex U Sc Sb Ru eu).hom.app ((R V).obj (Qh.obj X)) ≫
            (D Ru).map ((exactReindex V Sb Se Rv ev).hom.app (Qh.obj X)) =
      Qh.map ((M Sc).map ((κ t).app X) ≫
        ((Functor.mapHomotopyCategoryCompIso eu (.up ℤ)).hom.app ((M V).obj X) ≫
          (κ (Iso.refl (Sb ⋙ Ru))).app ((M V).obj X)) ≫
        (M Ru).map ((Functor.mapHomotopyCategoryCompIso ev (.up ℤ)).hom.app X ≫
          (κ (Iso.refl (Se ⋙ Rv))).app X)) ≫
        (φ Ru).inv.app ((M Rv).obj ((M Se).obj X)) ≫
          (D Ru).map ((φ Rv).inv.app ((M Se).obj X)) ≫ (D Ru).map ((D Rv).map ((η Se).app X)) := by
    rw [Category.assoc, ← Functor.map_comp_assoc (R Sc), hd, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [← reassoc_of% hm, reassoc_of% hp, reassoc_of% hb,
      ← Functor.map_comp (D Ru), ← Functor.map_comp (D Ru), hc, (D Ru).map_comp,
      ← reassoc_of% hq, (D Ru).map_comp]
    simp only [Functor.map_comp, Category.assoc]
  rw [hl, hK, hs]

private theorem app_eq_of_iso {A₁ A₂ : Type*} [Category* A₁] [Category* A₂] {F G : A₁ ⥤ A₂}
    (a b : F ⟶ G) {X Y : A₁} (j : X ≅ Y) (h : a.app Y = b.app Y) : a.app X = b.app X := by
  rw [← cancel_mono (G.map j.hom), ← a.naturality, ← b.naturality, h]

/-- Exact reindexings compose compatibly with derived direct images. -/
theorem exactReindex_comp
    (h : ∀ X, ew.hom.app X ≫ ρ.app (Se.obj X) =
      Sc.map (t.inv.app X) ≫ eu.hom.app (V.obj X) ≫ Ru.map (ev.hom.app X))
    (hW : ∀ I : CochainComplex E ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((W.mapHomologicalComplex (.up ℤ)).obj I))
    (X : DerivedCategory E) :
    (exactReindex W Sc Se Rw ew).hom.app X ≫ (exactTransfer Rv Ru Rw ρ).app ((R Se).obj X) =
      (R Sc).map ((δ t).app X) ≫ (exactReindex U Sc Sb Ru eu).hom.app ((R V).obj X) ≫
        (D Ru).map ((exactReindex V Sb Se Rv ev).hom.app X) := by
  let T₁ : R W ⋙ R Sc ⟶ R Se ⋙ D Rv ⋙ D Ru :=
    (exactReindex W Sc Se Rw ew).hom ≫ Functor.whiskerLeft (R Se) (exactTransfer Rv Ru Rw ρ)
  let T₂ : R W ⋙ R Sc ⟶ R Se ⋙ D Rv ⋙ D Ru := Functor.whiskerRight (δ t) (R Sc) ≫
    Functor.whiskerLeft (R V) (exactReindex U Sc Sb Ru eu).hom ≫
      Functor.whiskerRight (exactReindex V Sb Se Rv ev).hom (D Ru)
  change T₁.app X = T₂.app X
  obtain ⟨K, ⟨i⟩⟩ : ∃ K, Nonempty (DerivedCategory.Q.obj K ≅ X) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso X⟩⟩
  obtain ⟨I, f, hI, hf⟩ :=
    Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian E K
  let Y := (HomotopyCategory.quotient E (.up ℤ)).obj I
  let j : X ≅ Qh.obj Y := i.symm ≪≫ asIso (DerivedCategory.Q.map f) ≪≫
    ((DerivedCategory.quotientCompQhIso E).app I).symm
  have hW' := hW I hI
  have h₁ := isIso_totalRightDerivedUnit_app_of_isKInjective W I
  have h₂ : IsIso ((η Sc).app ((M W).obj Y)) :=
    isIso_totalRightDerivedUnit_app_of_isKInjective Sc ((W.mapHomologicalComplex (.up ℤ)).obj I)
  have h₃ : T₁.app (Qh.obj Y) = T₂.app (Qh.obj Y) :=
    (cancel_epi ((η Sc).app ((M W).obj Y) ≫ (R Sc).map ((η W).app Y))).mp
      (exactReindex_comp_unit U V W Sc Sb Se Ru Rv Rw eu ev ew t ρ h Y)
  exact app_eq_of_iso T₁ T₂ j h₃

end

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
