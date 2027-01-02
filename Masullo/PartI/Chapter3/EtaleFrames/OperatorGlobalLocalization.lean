module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsFamilies_Restriction

/-!
# Localization of a change of selected complexes

Paper: Complete I.3.5.3.1, pp. 102–103. Use the representatives
for composition of exact functors to pass from the strict comparison
to the restriction on the full derived category.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows

open CategoryTheory Limits Opposite DerivedCategory
open FormalLeg.PushComposition PointwiseEta
attribute [local instance] HasDerivedCategory.standard
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "Ch" B:max => CochainComplex B ℤ

variable {C L J B : Type 2} [Category.{1} C] [Category.{1} L] [Category.{1} J]
    [Category.{1} B] [Abelian C] [Abelian L] [Abelian J] [Abelian B]
    (F : C ⥤ L) (G : L ⥤ B) (R : C ⥤ J) (W : J ⥤ B)
    [F.Additive] [G.Additive] [R.Additive] [W.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]

local notation "cc" => Functor.mapDerivedCategoryCompIso R W
local notation "θ" t:max => NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)
local notation "fw" t:max => forward F G (R ⋙ W) t

private theorem composite (X : Ch C) :
    (cc).hom.app (Q.obj X) ≫ (φ (R ⋙ W)).hom.app X =
      (D W).map ((φ R).hom.app X) ≫ (φ W).hom.app ((H R).obj X) := by
  have h := represents_comp R W X
  rw [compFac_hom_app] at h
  exact h.trans ((congrArg (_ ≫ ·) (Q.map_id _)).trans (Category.comp_id _))

private theorem forward_square (t : F ⋙ G ⟶ R ⋙ W) (X : Ch C) :
    (fw t).app (Q.obj X) ≫ (cc).inv.app (Q.obj X) ≫
      (D W).map ((φ R).hom.app X) ≫ (φ W).hom.app ((H R).obj X) =
    (D G).map ((φ F).hom.app X) ≫ (φ G).hom.app ((H F).obj X) ≫ Q.map ((θ t).app X) := by
  rw [← composite R W X, Iso.inv_hom_id_app_assoc]
  have h := forward_represents F G (R ⋙ W) t X
  rw [compFac_hom_app, Category.assoc] at h
  refine h.trans ?_
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg Q.map (Category.id_comp _)))

/-- The strict equation remains an equation on diagrams after applying Q.
Both comparison isomorphisms use the stipulated derived factorization. -/
theorem localized_selection (t : F ⋙ G ⟶ R ⋙ W)
    {X : Ch C} {Y : Ch J} {A : Ch L} {B₁ : Ch B}
    (e : A ≅ (H F).obj X) (d : B₁ ≅ (H W).obj Y)
    (a : (H G).obj A ⟶ B₁) (b : (H R).obj X ⟶ Y)
    (h : a ≫ d.hom = (H G).map e.hom ≫ (θ t).app X ≫ (H W).map b) :
    (φ G).hom.app A ≫ Q.map a ≫ Q.map d.hom ≫ (φ W).inv.app Y =
      (D G).map (Q.map e.hom ≫ (φ F).inv.app X) ≫ (fw t).app (Q.obj X) ≫
        (cc).inv.app (Q.obj X) ≫ (D W).map ((φ R).hom.app X ≫ Q.map b) := by
  have hw : (D W).map (Q.map b) ≫ (φ W).hom.app Y =
      (φ W).hom.app ((H R).obj X) ≫ Q.map ((H W).map b) := (φ W).hom.naturality b
  have hg : (D G).map (Q.map e.hom) ≫ (φ G).hom.app ((H F).obj X) =
      (φ G).hom.app A ≫ Q.map ((H G).map e.hom) := (φ G).hom.naturality e.hom
  rw [← cancel_mono ((φ W).hom.app Y), (D W).map_comp, (D G).map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app, hw]
  rw [← Category.assoc ((D W).map _), ← Category.assoc ((cc).inv.app _),
    ← Category.assoc ((fw t).app _), forward_square F G R W t X]
  simp only [Category.assoc]
  rw [← Category.assoc ((D G).map ((φ F).inv.app X)), ← (D G).map_comp,
    Iso.inv_hom_id_app, (D G).map_id, Category.id_comp, ← Category.assoc ((D G).map _), hg]
  erw [Category.comp_id (Q.map d.hom), ← Q.map_comp a, h, Category.assoc, Q.map_comp, Q.map_comp]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows
