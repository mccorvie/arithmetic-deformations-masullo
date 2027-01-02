module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Classes
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Cocycles

/-!
# Scalar extension of derived cohomology classes

Complete II.3.8.1.2, p. 207. Compatibility of the comparison on maps
out of a single free module with the homology map of the derived unit.
-/

public section
noncomputable section
namespace Masullo.ADIV.TateTwist
open CategoryTheory DerivedCategory Masullo.ADIV.PrimeComparison.HodgeTateBockstein
attribute [local instance] HasDerivedCategory.standard

universe u

variable {R S : Type u} [CommRing R] [CommRing S]
local notation "c" => ComplexShape.up ℤ

theorem single_inv {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (q : ℤ) (M : C) :
    (singleFunctorCompHomologyFunctorIso C q).inv.app M =
      (HomologicalComplex.singleObjHomologySelfIso c q M).inv ≫
        (homologyFunctorFactors C q).inv.app ((CochainComplex.singleFunctor C q).obj M) := by
  simp [singleFunctorCompHomologyFunctorIso,
    singleFunctorsPostcompQIso, HomologicalComplex.homologyFunctorSingleIso]

theorem represents_single (M : ModuleCat.{u + 1} R) (q : ℤ) (m : M) :
    Represents ((CochainComplex.singleFunctor _ q).obj M) q
      ((HomologicalComplex.singleObjXSelf c q M).inv m)
      ((singleFunctorCompHomologyFunctorIso _ q).inv.app M m) := by
  let K := (CochainComplex.singleFunctor _ q).obj M
  let e := HomologicalComplex.singleObjCyclesSelfIso c q M
  refine ⟨e.inv m, ConcreteCategory.congr_hom
    (HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles _ _ _) m, ?_⟩
  have he : (singleFunctorCompHomologyFunctorIso _ q).inv.app M ≫
      (homologyFunctorFactors (ModuleCat.{u + 1} R) q).hom.app K =
      e.inv ≫ K.homologyπ q := by
    erw [single_inv, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (ConcreteCategory.congr_hom he m).symm

variable (φ : R →+* S)

local notation "s" M:arg q:arg => NatTrans.app (Iso.inv (singleFunctorCompHomologyFunctorIso _ q)) M

private theorem restricted_single (q : ℤ) (M : ModuleCat.{u + 1} S) (m : M) :
    ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategoryHomologyIso q).hom.app ((singleFunctor _ q).obj M)
      ((homologyFunctor (ModuleCat.{u + 1} R) q).map (((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategorySingleFunctor q).inv.app M)
        ((s ((ModuleCat.restrictScalars.{u + 1} φ).obj M) q) m)) = (s M q) m := by
  let K := (CochainComplex.singleFunctor _ q).obj M
  let f := (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars.{u + 1} φ) c q).inv.app M
  have hf := (represents_single ((ModuleCat.restrictScalars.{u + 1} φ).obj M) q m).map f
  have et : f.f q ((HomologicalComplex.singleObjXSelf c q ((ModuleCat.restrictScalars.{u + 1} φ).obj M)).inv m) =
      (HomologicalComplex.singleObjXSelf c q M).inv m := by
    have e := HomologicalComplex.singleMapHomologicalComplex_inv_app_self (ModuleCat.restrictScalars.{u + 1} φ) c q M
    exact ConcreteCategory.congr_hom
      ((congrArg ((HomologicalComplex.singleObjXSelf c q ((ModuleCat.restrictScalars.{u + 1} φ).obj M)).inv ≫ ·) e).trans
        (Iso.inv_hom_id_assoc _ _)) m
  erw [et] at hf
  have h := Represents.functor (ModuleCat.restrictScalars.{u + 1} φ) (fun _ z => z) (fun _ _ => rfl)
    (represents_single M q m) hf
  have he : ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategorySingleFunctor q).inv.app M =
      Q.map f ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategoryFactors.inv.app K := by
    erw [Functor.mapDerivedCategorySingleFunctor_inv_app, singleFunctorIsoCompQ_hom_app,
      singleFunctorIsoCompQ_inv_app, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  erw [he, Functor.map_comp]
  exact h

theorem classEquiv_restrict (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ)
    (x : classModule K q) :
    ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategoryHomologyIso q).hom.app K
      (classEquiv _ q (classAlong φ q ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map x)) = classEquiv K q x := by
  let g := (singleFunctor _ q).map (freeAlong φ)
  have hn := ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategoryHomologyIso q).hom.naturality x
  have hi : (s (freeOne R) q) ≫ (homologyFunctor (ModuleCat.{u + 1} R) q).map g =
      freeAlong φ ≫ (s ((ModuleCat.restrictScalars.{u + 1} φ).obj (freeOne S)) q) :=
    ((singleFunctorCompHomologyFunctorIso _ q).inv.naturality (freeAlong φ)).symm
  let F := ModuleCat.restrictScalars.{u + 1} φ
  let H := homologyFunctor (ModuleCat.{u + 1} R) q
  let v := H.map ((F.mapDerivedCategorySingleFunctor q).inv.app (freeOne S))
  let z := (s (freeOne R) q) (freeGen R)
  have hz : H.map g z = (s (F.obj (freeOne S)) q) (freeGen S) :=
    (ConcreteCategory.congr_hom hi (freeGen R)).trans
      (congrArg (s (F.obj (freeOne S)) q) (freeAlong_gen φ))
  have he : H.map (classAlong φ q) z = v ((s (F.obj (freeOne S)) q) (freeGen S)) :=
    (ConcreteCategory.congr_hom (H.map_comp g _) z).trans (congrArg v hz)
  erw [classEquiv_apply, classEquiv_apply, Functor.map_comp]
  refine (ConcreteCategory.congr_hom hn (H.map (classAlong φ q) z)).trans ?_
  have ee := (congrArg ((F.mapDerivedCategoryHomologyIso q).hom.app _) he).trans
    (restricted_single φ q (freeOne S) (freeGen S))
  exact congrArg (F.map ((homologyFunctor (ModuleCat.{u + 1} S) q).map x)) ee

/-- Scalar extension on the maps out of a free module agrees with
the homology map of the given unit. -/
theorem classEquiv_extension {X : DerivedCategory (ModuleCat.{u + 1} R)}
    {Y : DerivedCategory (ModuleCat.{u + 1} S)} (q : ℤ)
    (e : X ⟶ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.obj Y)
    (x : classModule X q) :
    classEquiv Y q (classExtend φ Y q (x ≫ e)) =
      ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategoryHomologyIso q).hom.app Y
        ((homologyFunctor (ModuleCat.{u + 1} R) q).map e (classEquiv _ q x)) := by
  erw [← classEquiv_restrict φ, classExtend_spec, classEquiv_natural]

end Masullo.ADIV.TateTwist
