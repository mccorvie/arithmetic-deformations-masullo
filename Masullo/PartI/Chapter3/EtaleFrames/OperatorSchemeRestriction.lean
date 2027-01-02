module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalArrow

/-!
# Composition of restriction on strict diagrams

Paper: Complete I.3.5.3.2, p. 104. The comparison between two successive
derived restrictions and restriction along their composite is retained.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {V : Type 2} [Category.{1} V] [Abelian V]
  (k : J ⥤ I) (l : K ⥤ J)
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "D" t:max => Functor.mapDerivedCategory (W t)
local notation "cmp" => Functor.mapDerivedCategoryCompIso (W k) (W l)
local notation "φ" t:max => Functor.mapDerivedCategoryFactors (W t)

section

private theorem composeFactors (X : CochainComplex (I ⥤ V) ℤ) :
    (cmp).hom.app (Q.obj X) ≫ (φ (l ⋙ k)).hom.app X =
    (D l).map ((φ k).hom.app X) ≫ (φ l).hom.app
      (((W k).mapHomologicalComplex (.up ℤ)).obj X) := by
  have h : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (W k ⋙ W l)) (.up ℤ)).hom.app X = 𝟙 _ := by
    exact HomologicalComplex.hom_ext _ _ fun _ => rfl
  erw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, h, Q.map_id, Category.id_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end

/-- The composite uses the actual derived comparison for precomposition. -/
theorem strictArrow_comp {A : I ⥤ CochainComplex V ℤ} {B : J ⥤ CochainComplex V ℤ}
    {C : K ⥤ CochainComplex V ℤ} (f : k ⋙ A ⟶ B) (g : l ⋙ B ⟶ C) :
    (D l).map (strictArrow k f) ≫ strictArrow l g =
    (cmp).hom.app (Q.obj (collectQ.obj A)) ≫
      strictArrow (l ⋙ k) (T := A) (Functor.whiskerLeft l f ≫ g) := by
  have h : (D l).map (Q.map (collectQ.map f)) ≫ (φ l).hom.app (collectQ.obj B) =
      (φ l).hom.app (collectQ.obj (k ⋙ A)) ≫
        Q.map (collectQ.map (Functor.whiskerLeft l f)) :=
    (φ l).hom.naturality (collectQ.map f)
  unfold strictArrow
  erw [Functor.map_comp, Category.assoc, ← Category.assoc ((D l).map (Q.map _)), h,
    Category.assoc, ← Q.map_comp, ← collectQ.map_comp, ← Category.assoc ((cmp).hom.app _),
    composeFactors k l, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
