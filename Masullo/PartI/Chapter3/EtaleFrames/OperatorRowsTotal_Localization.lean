module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Edge

/-!
# Derived transport of augmented comparisons

Paper: Complete I.3.5.3.1, pp. 102–103. A commutative square of roofs becomes a square of comparisons after localization. Only the augmentations need be inverted.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

open ComplexShape HomologicalComplex₂.TotalMap

variable {X Y : Type*} [Category* X] [Category* Y] [Abelian X] [Abelian Y] (F : X ⥤ Y) [F.Additive]

local notation "Ch" B:max => CochainComplex B ℤ
local notation "ac" B:max => alternatingCofaceMapComplex B
local notation "ch" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "emb" => ComplexShape.embeddingUpNat

local notation "φ" G:max => Functor.mapDerivedCategoryFactors G
local notation "R" G:max => Functor.mapDerivedCategory G

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem factor_natural {P T : Ch X} (g : P ⟶ T) :
    (φ F).inv.app P ≫ (R F).map (Q.map g) =
      Q.map ((ch F).map g) ≫ (φ F).inv.app T :=
  ((φ F).inv.naturality g).symm

theorem compareRoof {P T S : Ch X} {P' T' : Ch Y} (b : P ⟶ T) (b' : P' ⟶ T')
    (a : S ⟶ T) (a' : (ch F).obj S ⟶ T')
    (e : Q.obj S ≅ Q.obj T) (e' : Q.obj ((ch F).obj S) ≅ Q.obj T')
    (he : e.hom = Q.map a) (he' : e'.hom = Q.map a')
    (c : P' ⟶ (ch F).obj P) (t : T' ⟶ (ch F).obj T)
    (h₁ : b' ≫ t = c ≫ (ch F).map b) (h₂ : a' ≫ t = (ch F).map a) :
    Q.map c ≫ (φ F).inv.app P ≫ (R F).map (Q.map b ≫ e.inv) =
      Q.map b' ≫ e'.inv ≫ (φ F).inv.app S := by
  rw [← cancel_mono ((R F).map e.hom), Category.assoc, Category.assoc, ← Functor.map_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, factor_natural,
    Category.assoc, Category.assoc, he, factor_natural, ← h₂, Q.map_comp, ← he',
    ← Category.assoc e'.inv, Iso.inv_hom_id_assoc, ← Q.map_comp_assoc,
    ← Q.map_comp_assoc, h₁]

variable {Z : Type*} [Category* Z] [Abelian Z]
    (G : Y ⥤ Z) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem factor_comp (P : Ch X) :
    (φ G).inv.app ((ch F).obj P) ≫ (R G).map ((φ F).inv.app P) ≫
      (Functor.mapDerivedCategoryCompIso F G).hom.app (Q.obj P) = (φ (F ⋙ G)).inv.app P := by
  have h : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app P =
      𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    rfl
  erw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, (R G).map_id, Category.id_comp, Iso.inv_hom_id_app_assoc, h,
    Q.map_id, Category.id_comp]


theorem factor_comp_value (P : Ch X) {U : DerivedCategory X} (u : Q.obj P ⟶ U) :
    (φ G).inv.app ((ch F).obj P) ≫
        (R G).map ((φ F).inv.app P ≫ (R F).map u) ≫
        (Functor.mapDerivedCategoryCompIso F G).hom.app U =
      (φ (F ⋙ G)).inv.app P ≫ (R (F ⋙ G)).map u := by
  have e : (R G).map ((R F).map u) ≫ (Functor.mapDerivedCategoryCompIso F G).hom.app U =
      (Functor.mapDerivedCategoryCompIso F G).hom.app (Q.obj P) ≫ (R (F ⋙ G)).map u :=
    (Functor.mapDerivedCategoryCompIso F G).hom.naturality u
  rw [Functor.map_comp, Category.assoc, e, reassoc_of% factor_comp F G P]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
