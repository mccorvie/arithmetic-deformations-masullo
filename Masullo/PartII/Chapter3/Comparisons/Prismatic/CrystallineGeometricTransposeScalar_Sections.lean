module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTranspose

/-!
# The source of the restricted cone

Complete II.3.8.2.1, p. 208. Compare lifting the limit before and after
restricting the diagram, on the original complex.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
open CategoryTheory CategoryTheory.Limits DerivedCategory Coherent Marked Evaluation
attribute [local instance] HasDerivedCategory.standard
universe u
variable {C : Type u} [SmallCategory C] {S : Type u} [CommRing S] (q : S →+* S)

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "L" => largeLimit C S
local notation:max "diag" G:arg => Functor.obj (Functor.whiskeringRight C _ _) G
local notation:max "ex" G:arg => NatIso.mapHomologicalComplex
  (preservesLimitNatIso (J := C) G) (ComplexShape.up ℤ)

variable {P : C ⥤ ModuleCat.{u} S} (K : InjectiveResolution P)

/-- The source of the restricted cone computed by applying scalar restriction
to the localized complex of large sections. -/
@[expose] def scalarSections :
    (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.obj (largeSections K) ⟶
      Q.obj ((mc (L)).obj ((mc (diag (ModuleCat.restrictScalars.{u} q))).obj K.cochainComplex)) :=
  (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map (largeLimitIso K).inv ≫
  (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.hom.app
    ((mc (L)).obj K.cochainComplex) ≫
  Q.map ((mc (ModuleCat.uliftFunctor.{u+1,u} S)).map
    ((ex (ModuleCat.restrictScalars.{u} q)).hom.app K.cochainComplex))

/-- Universe lift and scalar restriction on the localized complex of sections,
using only the composition comparisons. -/
@[expose] def scalarExchange :
    (ModuleCat.restrictScalars.{u} q).mapDerivedCategory ⋙
        (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory ≅
      (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u} q)
    (ModuleCat.uliftFunctor.{u+1,u} S) ≪≫
    (Functor.mapDerivedCategoryCompIso (ModuleCat.uliftFunctor.{u+1,u} S)
      (ModuleCat.restrictScalars.{u+1} q)).symm

/-- Compute the composition comparison after localization on a complex. -/
theorem scalarCompFactors {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [Abelian E]
    (G : A ⥤ B) (H : B ⥤ E) [G.Additive] [H.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (X : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso G H).hom.app (Q.obj X) ≫
        (G ⋙ H).mapDerivedCategoryFactors.hom.app X =
      H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app X) ≫
        H.mapDerivedCategoryFactors.hom.app ((mc G).obj X) := by
  have h : (Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ H)) (.up ℤ)).hom.app X =
      𝟙 ((mc (G ⋙ H)).obj X) := by
    ext i : 1
    rfl
  erw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, h, Q.map_id, Category.id_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private theorem exchangeFactors (X : CochainComplex (ModuleCat.{u} S) ℤ) :
    (scalarExchange q).inv.app (Q.obj X) ≫
        (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
          ((ModuleCat.restrictScalars.{u} q).mapDerivedCategoryFactors.hom.app X) ≫
        (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategoryFactors.hom.app
          ((mc (ModuleCat.restrictScalars.{u} q)).obj X) =
      (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map
        ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategoryFactors.hom.app X) ≫
      (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.hom.app
        ((mc (ModuleCat.uliftFunctor.{u+1,u} S)).obj X) := by
  erw [← scalarCompFactors, ← scalarCompFactors, scalarExchange, Iso.trans_inv, NatTrans.comp_app,
    Iso.symm_inv, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

local notation "lc" => lim.mapHomologicalComplex (ComplexShape.up ℤ)

/-- Compute the normalized cone source by first exchanging restriction
and the change of module universe. -/
theorem scalarSections_eq :
    scalarSections q K =
      (scalarExchange q).inv.app (diagramSections K) ≫
        (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
          ((ModuleCat.restrictScalars.{u} q).mapDerivedCategoryFactors.hom.app
            ((lc).obj K.cochainComplex) ≫
          Q.map ((ex (ModuleCat.restrictScalars.{u} q)).hom.app K.cochainComplex)) ≫
        (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategoryFactors.hom.app _ := by
  unfold scalarSections diagramSections
  rw [Functor.map_comp, Category.assoc, Functor.mapDerivedCategoryFactors_hom_naturality,
    ← Category.assoc _ _ (Q.map _), ← Category.assoc _ _ (Q.map _), exchangeFactors]
  exact (Category.assoc _ _ _).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
