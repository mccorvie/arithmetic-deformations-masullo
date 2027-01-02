module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Natural transformations of exact functors on derived categories

The construction `NatTrans.mapDerivedCategory` is compatible with identities, vertical composition and
composition with a fixed exact functor. These facts are used to change the diagram of pro-étale
objects over which derived sections are taken.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C₁ C₂ C₃ : Type u} [Category.{v} C₁] [Category.{v} C₂] [Category.{v} C₃]
  [Abelian C₁] [Abelian C₂] [Abelian C₃]
  [HasDerivedCategory.{max u v} C₁] [HasDerivedCategory.{max u v} C₂]
  [HasDerivedCategory.{max u v} C₃]
  {F G H : C₁ ⥤ C₂}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

theorem derivedTrans_id : NatTrans.mapDerivedCategory (𝟙 F) = 𝟙 _ := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun X => ?_
  rw [NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
    CategoryTheory.Functor.map_id]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id_app _ _)

theorem derivedTrans_comp (a : F ⟶ G) (b : G ⟶ H) : NatTrans.mapDerivedCategory (a ≫ b) =
    NatTrans.mapDerivedCategory a ≫ NatTrans.mapDerivedCategory b := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun X => ?_
  rw [NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj,
    NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj,
    NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- An isomorphism of exact functors gives an isomorphism of functors on derived categories. -/
@[expose] def derivedIso (e : F ≅ G) : F.mapDerivedCategory ≅ G.mapDerivedCategory where
  hom := NatTrans.mapDerivedCategory e.hom
  inv := NatTrans.mapDerivedCategory e.inv
  hom_inv_id := by rw [← derivedTrans_comp, Iso.hom_inv_id, derivedTrans_id]
  inv_hom_id := by rw [← derivedTrans_comp, Iso.inv_hom_id, derivedTrans_id]

/-- Composition of exact functors on derived categories is natural in the second functor. -/
theorem derivedComp_natural (K : C₁ ⥤ C₂) [K.Additive] [PreservesFiniteLimits K]
    [PreservesFiniteColimits K] {L M : C₂ ⥤ C₃}
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M] (a : L ⟶ M) :
    Functor.whiskerLeft K.mapDerivedCategory (NatTrans.mapDerivedCategory a) ≫
        (Functor.mapDerivedCategoryCompIso K M).hom =
      (Functor.mapDerivedCategoryCompIso K L).hom ≫
        NatTrans.mapDerivedCategory (Functor.whiskerLeft K a) := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun X => ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.mapDerivedCategoryCompIso_hom_app_Q_obj,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj,
    Functor.whiskerLeft_app, ← Category.assoc, ← (NatTrans.mapDerivedCategory a).naturality,
    Category.assoc, show (NatTrans.mapDerivedCategory a).app ((K.mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj X) = _ from
        NatTrans.mapDerivedCategory_app_Q_obj a ((K.mapHomologicalComplex _).obj X)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  congr 2
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  ext n
  simp

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
