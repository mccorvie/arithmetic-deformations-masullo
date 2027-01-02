module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsNerve_Comparison
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness

/-!
# Functorial derived values of injective models

Paper: Complete I.3.5.3.1, pp. 102–103. Use the canonical unit of the unbounded right derived functor on cochain complexes. This keeps track of the chosen representative on any base change.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat

variable {P P' : SimplicialObject (D ⥤ C)} {T T' : D ⥤ C}

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens

attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck


section Unit

variable {X Y : Type 2} [Category.{1} X] [Category.{1} Y] [Abelian X] [Abelian Y]
    [IsGrothendieckAbelian.{1} X] (F : X ⥤ Y) [F.Additive]

open CategoryTheory.Functor

/-- The unbounded derived functor unit directly on complexes. -/
@[expose] def modelUnit :
    F.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ totalRightDerived F :=
  whiskerLeft _ (quotientCompQhIso Y).inv ≫
  (Functor.associator _ _ _).inv ≫
  whiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).inv Qh ≫
  (Functor.associator _ _ _).hom ≫
  whiskerLeft _ ((homotopyMap F).totalRightDerivedUnit Qh (HomotopyCategory.quasiIso X (.up ℤ))) ≫
  (Functor.associator _ _ _).inv ≫
  whiskerRight (quotientCompQhIso X).hom (totalRightDerived F)

variable {K L : DerivedCategory X} (R : InjectiveModel K) (S : InjectiveModel L)


theorem modelUnit_isIso : IsIso ((modelUnit F).app R.complex) := by
  have := R.isKInjective
  have := isIso_totalRightDerivedUnit_app_of_isKInjective F R.complex
  simp only [modelUnit, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app,
    associator_hom_app, Category.id_comp]
  infer_instance

/-- Identification through the unit on the given complex. -/
@[expose] def values : Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj R.complex) ≅
    (totalRightDerived F).obj K :=
  @asIso _ _ _ _ _ (modelUnit_isIso F R) ≪≫ (totalRightDerived F).mapIso R.iso

theorem value_eq : (values F R).hom =
    (modelUnit F).app R.complex ≫ (totalRightDerived F).map R.iso.hom := rfl

theorem value_naturality (f : R.complex ⟶ S.complex) (g : K ⟶ L)
    (h : Q.map f ≫ S.iso.hom = R.iso.hom ≫ g) :
    Q.map ((F.mapHomologicalComplex (.up ℤ)).map f) ≫ (values F S).hom =
      (values F R).hom ≫ (totalRightDerived F).map g := by
  rw [value_eq, value_eq, Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((modelUnit F).naturality f)

end Unit

variable {J : GrothendieckTopology C} {K L : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    (R : InjectiveModel K) (S : InjectiveModel L)


/-- Evaluating a model on an entire diagram before localization. -/
@[expose] def sections (T : D ⥤ C) :
    Q.obj (complexSections R.presheaves T) ≅ sectionsOver J A T K :=
  ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapDerivedCategoryFactors.symm.app R.presheaves ≪≫
    ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapDerivedCategory.mapIso (values (sheafToPresheaf J (ModuleCat.{1} A)) R)

theorem sections_natural (a : T' ⟶ T) :
    Q.map (complexRestrict R.presheaves a) ≫ (sections R T').hom =
      (sections R T).hom ≫ sectionsRestrict J A a K := by
  let τ := (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).map (NatTrans.op a)
  have h₁ := NatTrans.mapDerivedCategory_app_Q_obj τ R.presheaves
  have h₂ := (NatTrans.mapDerivedCategory τ).naturality (values (sheafToPresheaf J (ModuleCat.{1} A)) R).hom
  have h₃ : Q.map (complexRestrict R.presheaves a) ≫
      ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T'.op).mapDerivedCategoryFactors.inv.app R.presheaves =
      ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapDerivedCategoryFactors.inv.app R.presheaves ≫
      (NatTrans.mapDerivedCategory τ).app (Q.obj R.presheaves) := by
    rw [h₁, Iso.inv_hom_id_app_assoc]
    rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)))

theorem sections_values (f : R.complex ⟶ S.complex) (g : K ⟶ L)
    (h : Q.map f ≫ S.iso.hom = R.iso.hom ≫ g) (T : D ⥤ C) :
    Q.map (complexSectionsMap (((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).map f) T) ≫
        (sections S T).hom =
      (sections R T).hom ≫ sectionsMapOver J A T g := by
  have h₁ := ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapDerivedCategoryFactors.inv.naturality
    (((sheafToPresheaf J (ModuleCat.{1} A)).mapHomologicalComplex (.up ℤ)).map f)
  have h₂ := congrArg ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj T.op).mapDerivedCategory.map (value_naturality (sheafToPresheaf J (ModuleCat.{1} A)) R S f g h)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
