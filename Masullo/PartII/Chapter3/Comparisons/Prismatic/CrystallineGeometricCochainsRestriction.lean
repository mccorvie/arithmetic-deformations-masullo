module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricSections
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusNatIsoGlue

/-!
# Computing the big–small restriction comparison

Complete, Theorem II.3.8.2.1, p. 208. The comparison used in the geometric
action on sections is represented by restricting sections and then applying
a comparison with a small-site resolution.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Stacks.CechSite.FinalCover

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Comparison

open CategoryTheory.Functor

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B]
  (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {X : A} {I : HomotopyCategory.Plus A} {J : HomotopyCategory.Plus B}

private theorem restrict_key
    (i : (HomotopyCategory.Plus.singleFunctor A 0).obj X ⟶ I)
    (hi : IsIso (Plus.Qh.map i))
    (j : (HomotopyCategory.Plus.singleFunctor B 0).obj (P.obj X) ⟶ J)
    (hj : IsIso (Plus.Qh.map j))
    (t : P.mapHomotopyCategoryPlus.obj I ⟶ J)
    (ht : P.mapHomotopyCategoryPlus.map i ≫ t =
      (P.mapHomotopyCategoryPlusObjSingleIso 0 X).hom ≫ j) :
    P.rightDerivedFunctorPlusUnith.app I ≫
        P.rightDerivedFunctorPlus.map (singleFunctorPlusObjIsoQhOfIsIso i hi).inv ≫
        (P.rightDerivedFunctorPlusObjSingleIso X).hom =
      Plus.Qh.map t ≫ (singleFunctorPlusObjIsoQhOfIsIso j hj).inv := by
  have := isIso_rightDerivedFunctorPlusUnit_of_preservesHomology P
  have e : Plus.Qh.map (P.mapHomotopyCategoryPlus.map i) ≫
      P.rightDerivedFunctorPlusUnith.app I =
      P.rightDerivedFunctorPlusUnith.app _ ≫ P.rightDerivedFunctorPlus.map (Plus.Qh.map i) :=
    P.rightDerivedFunctorPlusUnith.naturality i
  have he := isIso_Qh_map_mapHomotopyCategoryPlusResolution (P := P) i hi
  rw [Functor.map_comp] at he
  have := IsIso.of_isIso_comp_left (Plus.Qh.map (P.mapHomotopyCategoryPlusObjSingleIso 0 X).inv)
    (Plus.Qh.map (P.mapHomotopyCategoryPlus.map i))
  apply (cancel_epi (Plus.Qh.map (P.mapHomotopyCategoryPlus.map i))).mp
  rw [reassoc_of% e, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ht]
  simp only [singleFunctorPlusObjIsoQhOfIsIso, rightDerivedFunctorPlusObjSingleIso,
    Iso.trans_inv, Iso.trans_hom, asIso_inv, Iso.symm_hom, Iso.app_inv,
    Iso.app_hom, Functor.mapIso_hom, IsIso.hom_inv_id_assoc, Category.assoc,
    Functor.map_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [P.rightDerivedFunctorPlus.map_id, Category.id_comp, IsIso.hom_inv_id_assoc]

private theorem restrict_resolution {G : A ⥤ D} [G.Additive] (H : B ⥤ D) [H.Additive]
    (e : G ≅ P ⋙ H)
    (i : (HomotopyCategory.Plus.singleFunctor A 0).obj X ⟶ I)
    (hi : IsIso (Plus.Qh.map i)) (hI : ∀ n, G.rightAcyclic (I.obj.as.X n))
    (j : (HomotopyCategory.Plus.singleFunctor B 0).obj (P.obj X) ⟶ J)
    (hj : IsIso (Plus.Qh.map j)) (hJ : ∀ n, H.rightAcyclic (J.obj.as.X n))
    (t : P.mapHomotopyCategoryPlus.obj I ⟶ J)
    (ht : P.mapHomotopyCategoryPlus.map i ≫ t =
      (P.mapHomotopyCategoryPlusObjSingleIso 0 X).hom ≫ j) :
    (rightDerivedFunctorPlusObjSingleIsoOfResolution G i hi hI).inv ≫
      (rightDerivedFunctorPlusNatIso e).hom.app ((Plus.singleFunctor A 0).obj X) ≫
      (rightDerivedFunctorPlusComp P H).app ((Plus.singleFunctor A 0).obj X) ≫
      H.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusObjSingleIso X).hom =
    Plus.Qh.map ((mapHomotopyCategoryPlusNatIso e).hom.app I ≫ H.mapHomotopyCategoryPlus.map t) ≫
      (rightDerivedFunctorPlusObjSingleIsoOfResolution H j hj hJ).inv := by
  let a := (singleFunctorPlusObjIsoQhOfIsIso i hi).inv
  have k := restrict_key P i hi j hj t ht
  have n : Plus.Qh.map (H.mapHomotopyCategoryPlus.map t) ≫ H.rightDerivedFunctorPlusUnith.app J =
      H.rightDerivedFunctorPlusUnith.app _ ≫ H.rightDerivedFunctorPlus.map (Plus.Qh.map t) :=
    H.rightDerivedFunctorPlusUnith.naturality t
  simp only [rightDerivedFunctorPlusObjSingleIsoOfResolution, Iso.trans_inv, Iso.symm_inv,
    asIso_hom, Functor.mapIso_inv, Category.assoc]
  rw [reassoc_of% (rightDerivedFunctorPlusNatIso e).hom.naturality a,
    reassoc_of% (rightDerivedFunctorPlusComp P H).naturality a,
    reassoc_of% rightDerivedFunctorPlusNatIso_hom_fac_app e I,
    reassoc_of% unit_comp_rightDerivedFunctorPlusComp_app P H I,
    ← H.rightDerivedFunctorPlus.map_comp,
    ← H.rightDerivedFunctorPlus.map_comp, k, H.rightDerivedFunctorPlus.map_comp,
    Plus.Qh.map_comp, Category.assoc, reassoc_of% n]

local notation:max "mc" Z:arg => Functor.mapHomologicalComplex Z (ComplexShape.up ℤ)
local notation "q" => HomotopyCategory.Plus.quotient

variable {G : A ⥤ D} [G.Additive] (H : B ⥤ D) [H.Additive] (e : G ≅ P ⋙ H)
  (W : InjectiveResolution X) (K : InjectiveResolution (P.obj X))
  (t : (mc P).obj W.cochainComplex ⟶ K.cochainComplex)

/-- Apply the comparison of section functors and then the map of resolutions. -/
private def compareSections :
    (mc G).obj W.cochainComplex ⟶ (mc H).obj K.cochainComplex :=
  (e.hom.mapHomologicalComplex (.up ℤ)).app W.cochainComplex ≫ (mc H).map t

private theorem compareSections_eq (h : ∀ Z, Injective Z → H.rightAcyclic (P.obj Z))
    (ht : P.mapHomotopyCategoryPlus.map (resolutionHom W) ≫
      (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map t) :
        P.mapHomotopyCategoryPlus.obj ((q _).obj W.plusObj) ⟶ (q _).obj K.plusObj) =
      (P.mapHomotopyCategoryPlusObjSingleIso 0 X).hom ≫ resolutionHom K) :
    (rightDerivedFunctorPlusObjSingleIsoOfResolution G (resolutionHom W)
      (isIso_Qh_map_resolutionHom W)
      (fun n => Functor.rightAcyclic_of_injective G (W.cochainComplex.X n))).inv ≫
      (((rightDerivedFunctorPlusNatIso e ≪≫
        Stacks.Cohomology.DerivedPushforwardSections.compIso P H h).app
          ((Plus.singleFunctor A 0).obj X)) ≪≫
        H.rightDerivedFunctorPlus.mapIso (P.rightDerivedFunctorPlusObjSingleIso X)).hom =
      Plus.Qh.map (ObjectProperty.homMk
        ((HomotopyCategory.quotient _ _).map (compareSections P H e W K t)) :
          G.mapHomotopyCategoryPlus.obj ((q _).obj W.plusObj) ⟶
            H.mapHomotopyCategoryPlus.obj ((q _).obj K.plusObj)) ≫
      (rightDerivedFunctorPlusObjSingleIsoOfResolution H (resolutionHom K)
        (isIso_Qh_map_resolutionHom K)
        (fun n => Functor.rightAcyclic_of_injective H (K.cochainComplex.X n))).inv := by
  have z := restrict_resolution P H e (resolutionHom W) (isIso_Qh_map_resolutionHom W)
    (fun n => Functor.rightAcyclic_of_injective G (W.cochainComplex.X n))
    (resolutionHom K) (isIso_Qh_map_resolutionHom K)
    (fun n => Functor.rightAcyclic_of_injective H (K.cochainComplex.X n)) _ ht
  unfold compareSections
  rw [Functor.map_comp (HomotopyCategory.quotient _ _)]
  simp only [Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom, Category.assoc]
  exact z

end Comparison

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

variable (F : FCrystalSituation.{u})
local notation "S" => F.global
local notation "P" => moduleRestrictι F.global
local notation "G" => bigBaseModuleGlobalSections F.global
local notation "H" => baseModuleGlobalSections F.global
local notation "q" => HomotopyCategory.Plus.quotient
local notation:max "mc" A:arg => Functor.mapHomologicalComplex A (ComplexShape.up ℤ)

/-- Restriction on cochains followed by a comparison into the small resolution. -/
def restrictionMap
    {M : BigModuleSheaf S} (I : InjectiveResolution M) (K : InjectiveResolution ((P).obj M))
    (t : ((P).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ K.cochainComplex) :
    (mc (G)).obj I.cochainComplex ⟶ (mc (H)).obj K.cochainComplex :=
  compareSections P H (restrictModuleGlobalSectionsIso S) I K t

/-- Restrict a section by evaluating it at the image of each small thickening. -/
theorem restrictionMap_apply
    {M : BigModuleSheaf S} (I : InjectiveResolution M) (K : InjectiveResolution ((P).obj M))
    (t : ((P).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ K.cochainComplex)
    (n : ℤ) (x : (I.cochainComplex.X n).sections)
    (a : (CrystallineThickening S)ᵒᵖ) :
    (show (K.cochainComplex.X n).sections from (restrictionMap F I K t).f n x).val a =
      (t.f n).val.app a (x.val ((CrystallineThickening.ι S).op.obj a)) := by rfl

/-- The chosen small resolution computes small-site derived sections. -/
@[expose] def smallResolutionIso {N : ModuleSheaf S} (Z : InjectiveResolution N) :
    (derivedModuleGlobalSections S).obj N ≅
      Plus.Qh.obj ((H).mapHomotopyCategoryPlus.obj ((q _).obj Z.plusObj)) :=
  Functor.rightDerivedFunctorPlusObjSingleIsoOfResolution H (resolutionHom Z)
    (isIso_Qh_map_resolutionHom Z)
    (fun n => Functor.rightAcyclic_of_injective H (Z.cochainComplex.X n))

/-- Comparisons compatible with the augmentations exist for any two resolutions. -/
theorem exists_restrictionComparison
    {M : BigModuleSheaf S} (I : InjectiveResolution M) (K : InjectiveResolution ((P).obj M)) :
    ∃ t : (mc (P)).obj I.cochainComplex ⟶ K.cochainComplex,
      (P).mapHomotopyCategoryPlus.map (resolutionHom I) ≫
        (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map t) :
          (P).mapHomotopyCategoryPlus.obj ((q _).obj I.plusObj) ⟶ (q _).obj K.plusObj) =
        ((P).mapHomotopyCategoryPlusObjSingleIso 0 M).hom ≫ resolutionHom K ∧
      (P).map I.inclusionZero ≫ t.f 0 = K.inclusionZero :=
  exists_lift_resolution P I K

/-- The big–small comparison, expressed on arbitrary compatible resolutions. -/
theorem restrictionMap_eq
    {M : BigModuleSheaf S} (I : InjectiveResolution M) (K : InjectiveResolution ((P).obj M))
    (t : ((P).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ K.cochainComplex)
    (ht : (P).mapHomotopyCategoryPlus.map (resolutionHom I) ≫
      (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map t) :
        (P).mapHomotopyCategoryPlus.obj ((q _).obj I.plusObj) ⟶ (q _).obj K.plusObj) =
      ((P).mapHomotopyCategoryPlusObjSingleIso 0 M).hom ≫ resolutionHom K) :
    (resolutionIso F I).inv ≫ (derivedRestrictModuleGlobalSectionsObjIso S M).hom =
      Plus.Qh.map (ObjectProperty.homMk
        ((HomotopyCategory.quotient _ _).map (restrictionMap F I K t)) :
          (G).mapHomotopyCategoryPlus.obj ((q _).obj I.plusObj) ⟶
            (H).mapHomotopyCategoryPlus.obj ((q _).obj K.plusObj)) ≫
      (smallResolutionIso F K).inv := by
  exact compareSections_eq (X := M) («G» := G) P H (restrictModuleGlobalSectionsIso S) I K t
    (rightAcyclic_moduleRestrictι_obj S) ht

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
