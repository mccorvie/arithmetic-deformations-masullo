module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSingleInclusion
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Normalization

/-!
# The overlap section of an augmented class

Complete II.3.8.1.2, p. 207. The section supplied by the edge map is
the unique section whose image in the injective resolution represents
the given class, with the resolution comparison taken from the unit.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite
open Masullo.Foundations.PrismaticSite HodgeTateChart TateTwist HodgeTate

universe u
attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P} {S : Type u}
  [CommRing S] (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (V : FormalEt Y)

local notation "I" => injectiveResolution F
local notation "K" => resolutionDiagram F
local notation "c" => ComplexShape.up ℤ
local notation "A₁" => Functor.obj (singleFunctor _ 1) F
local notation "Γ" => chartSections Y S V

/-- The derived inclusion of a section into the single object in degree one. -/
@[expose] def sectionUnit : F.obj.obj (op V) ⟶
    (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ).obj A₁) :=
  let t := (evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)
  (singleFunctorCompHomologyFunctorIso (ModuleCat.{u + 1} S) 1).inv.app (F.obj.obj (op V)) ≫
    (homologyFunctor (ModuleCat.{u + 1} S) 1).map
      ((t.mapDerivedCategorySingleFunctor 1).inv.app F.obj ≫
        t.mapDerivedCategory.map (singleUnit 1 (sheafificationAdjunction (JEt Y) (ModuleCat.{u + 1} S)) F))

theorem sectionUnit_overlap :
    sectionUnit F V ≫ overlapSection F V = 𝟙 _ := by
  let t := (evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)
  let h := homologyFunctor (ModuleCat.{u + 1} S) 1
  have hn := (t.mapDerivedCategoryHomologyIso 1).hom.naturality (singleUnit 1 (sheafificationAdjunction (JEt Y) (ModuleCat.{u + 1} S)) F)
  dsimp only [Functor.comp_map] at hn
  have ht := exact_single t 1 F.obj
  have hu := congrArg t.map (singleUnit_homology 1 (sheafificationAdjunction (JEt Y) (ModuleCat.{u + 1} S)) F)
  rw [t.map_comp, t.map_comp] at hu
  rw [overlapSection, toCohomologySheaf, NatTrans.comp_app, sectionCohomologyIso_app]
  dsimp only [sectionUnit]
  erw [h.map_comp ((t.mapDerivedCategorySingleFunctor 1).inv.app F.obj)]
  rw [Category.assoc, Category.assoc]
  erw [Category.assoc ((t.mapDerivedCategoryHomologyIso 1).hom.app _),
    reassoc_of% hn, reassoc_of% ht, reassoc_of% hu]
  exact ConcreteCategory.hom_ext _ _ (fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg
      (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).map
        ((singleFunctorCompHomologyFunctorIso _ 1).inv_hom_id_app F)) (op V)) x)

/-- The comparison with the injective resolution built from the localization unit. -/
@[expose] def unitResolution :
    (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj
      ((singleFunctor _ 0).obj F) ≅ Q.obj K :=
  have : (I).cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor.mapIso
    (singleResolution F I) ≪≫ unitModel (I).cochainComplex _


private theorem unit_map :
    ((((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V))).mapDerivedCategorySingleFunctor 1).inv.app F.obj ≫
      (((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V))).mapDerivedCategory.map (singleUnit 1 (sheafificationAdjunction (JEt Y) (ModuleCat.{u + 1} S)) F) ≫
        (atModel (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (unitResolution F)) V).hom =
    Q.map (((((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V))).mapCochainComplexSingleFunctor 1).inv.app F.obj ≫
      ((Functor.mapHomologicalComplex ((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)) (ComplexShape.up ℤ))).map (augmented F I (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)))) := by
  have : (I).cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  let t := (evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)
  have hu : singleUnit 1 (sheafificationAdjunction (JEt Y) (ModuleCat.{u + 1} S)) F ≫ (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (unitResolution F)).hom = Q.map (augmented F I (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S))) :=
    singleUnit_model (sheafificationAdjunction (JEt Y) (ModuleCat.{u + 1} S)) F I
  have hn := t.mapDerivedCategoryFactors.hom.naturality (augmented F I (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)))
  dsimp only [Functor.comp_map] at hn
  erw [atModel, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    ← t.mapDerivedCategory.map_comp_assoc, hu, hn,
    Functor.mapDerivedCategorySingleFunctor_inv_app, singleFunctorIsoCompQ_hom_app,
    singleFunctorIsoCompQ_inv_app, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp, Category.assoc, Iso.inv_hom_id_app_assoc, Q.map_comp]
  rfl

private theorem sectionUnit_rep (x : F.obj.obj (op V)) :
    HodgeTateBockstein.Represents (((Functor.mapHomologicalComplex ((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)) (ComplexShape.up ℤ))).obj ((K)⟦(-1 : ℤ)⟧)) 1
      (((I).cochainComplexXIso 0 0 rfl).inv.hom.app (op V)
        ((coefficients F).f.hom.app (op V) x))
      ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (unitResolution F)) V).hom
        (sectionUnit F V x)) := by
  let t := (evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)
  let h := homologyFunctor (ModuleCat.{u + 1} S) 1
  let j := (t.mapCochainComplexSingleFunctor 1).inv.app F.obj ≫
    ((Functor.mapHomologicalComplex ((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)) (ComplexShape.up ℤ))).map (augmented F I (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)))
  let i := HomologicalComplex.singleObjXSelf c 1 (F.obj.obj (op V))
  have hj : i.inv ≫ j.f 1 = t.map ((I).ι.f 0).hom ≫ t.map
      ((I).cochainComplexXIso 0 0 rfl).inv.hom := by
    erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapHomologicalComplex_map_f, augmented_f, Category.assoc, Iso.inv_hom_id_assoc,
      ← t.map_comp, Iso.inv_hom_id_assoc, t.map_comp]
  have he : sectionUnit F V ≫ h.map (atModel (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (unitResolution F)) V).hom =
      (singleFunctorCompHomologyFunctorIso _ 1).inv.app (F.obj.obj (op V)) ≫
        h.map (Q.map j) := by
    rw [sectionUnit, Category.assoc]
    erw [← h.map_comp, Category.assoc _ (t.mapDerivedCategory.map _), unit_map]
    rfl
  have hx := (represents_single (F.obj.obj (op V)) 1 x).map j
  exact (congrArg₂ (fun b z => HodgeTateBockstein.Represents (((Functor.mapHomologicalComplex ((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)) (ComplexShape.up ℤ))).obj ((K)⟦(-1 : ℤ)⟧)) 1 b z)
    (ConcreteCategory.congr_hom hj x) (ConcreteCategory.congr_hom he x).symm).mp hx

/-- On every object, the class is represented by the section given by
the edge map, inserted by the augmentation on the unit model. -/
theorem overlapSection_rep
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ).obj A₁)) :
    HodgeTateBockstein.Represents (((Functor.mapHomologicalComplex ((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)) (ComplexShape.up ℤ))).obj ((K)⟦(-1 : ℤ)⟧)) 1
      (((I).cochainComplexXIso 0 0 rfl).inv.hom.app (op V)
        ((coefficients F).f.hom.app (op V) (overlapSection F V z)))
      ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (unitResolution F)) V).hom z) := by
  let H := homologyFunctor (ModuleCat.{u + 1} S) 1
  let j := H.mapIso (atModel (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (unitResolution F)) V)
  let i := H.mapIso (atModel (shiftModel (Functor.rightDerivedFunctor (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S))) (resolutionIso F)) V)
  obtain ⟨x, hx⟩ := exists_augmentation F V (i.inv (j.hom z))
  have h : j.hom (sectionUnit F V x) = j.hom z :=
    (HodgeTateBockstein.Represents.unique (sectionUnit_rep F V x) hx).trans
      (ConcreteCategory.congr_hom i.inv_hom_id _)
  have hz := (ModuleCat.mono_iff_injective j.hom).mp inferInstance h
  have he : overlapSection F V z = x := (congrArg (overlapSection F V) hz.symm).trans
    (ConcreteCategory.congr_hom (sectionUnit_overlap F V) x)
  rw [he, ← hz]
  exact sectionUnit_rep F V x

/-- The only identification needed for the original resolution isomorphism
is its evaluation on the chosen injective resolution. -/
theorem augmentation_of_unitResolution (h : unitResolution F = resolutionIso F)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ).obj A₁)) :
    AugmentationClass F V z (overlapSection F V z) := by
  have he := overlapSection_rep F V z
  rw [h] at he
  exact he

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
