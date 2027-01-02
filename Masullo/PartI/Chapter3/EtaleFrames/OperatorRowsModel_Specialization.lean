module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Composition

/-!
# A commutative square of sites and a diagram of objects

Paper: Complete I.3.5.3.1, pp. 102–103. Compare pulled-back sections before and after a derived direct image. Both comparisons use the composite of the two given site functors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck


variable {C B T H : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T] [Category.{0} H]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology T)
    (L : GrothendieckTopology H) (A : Type 1) [CommRing A]
    (u : C ⥤ B) (v : B ⥤ T) (r : C ⥤ H) (s : H ⥤ T)
    [u.IsContinuous J K] [v.IsContinuous K N] [r.IsContinuous J L] [s.IsContinuous L N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat r] [RepresentablyFlat s]
    (e : r ⋙ s ≅ u ⋙ v)

variable {I : Type} [SmallCategory I] (x : I ⥤ Cᵒᵖ) (y : I ⥤ Bᵒᵖ)
    (z : I ⥤ Tᵒᵖ) (t : I ⥤ Hᵒᵖ)
    (a : x ⋙ u.op ⟶ y) (b : y ⋙ v.op ⟶ z) (c : x ⋙ r.op ⟶ t) (d : t ⋙ s.op ⟶ z)
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))} {Z : DerivedCategory (Sheaf N (ModuleCat.{1} A))}
    (g : Y ⟶ (derivedPush K N A v).obj Z)
local notation "P" J:max K:max u:max => derivedPush J K A u


/-- The coefficient morphism on the horizontal direct images. -/
@[expose] def squareChange : (P J K u).obj Y ⟶ (P J L r).obj ((P L N s).obj Z) :=
  have := Functor.isContinuous_comp u v J K N
  (P J K u).map g ≫ (derivedPushTriangle J K N A u v (u ⋙ v) (Iso.refl _)).inv.app Z ≫
    (derivedPushTriangle J L N A r s (u ⋙ v) e).hom.app Z

theorem sectionsAcross_square
    (ha : ∀ i, v.op.map (a.app i) ≫ b.app i =
      (e.hom.app (x.obj i).unop).op ≫ s.op.map (c.app i) ≫ d.app i) :
    sectionsAcross J K u x y a (𝟙 ((P J K u).obj Y)) ≫ sectionsAcross K N v y z b g =
      sectionsAcross J L r x t c (squareChange J K N L A u v r s e g) ≫
        sectionsAcross L N s t z d (𝟙 ((P L N s).obj Z)) := by
  have := Functor.isContinuous_comp u v J K N
  let w : x ⋙ (u ⋙ v).op ⟶ z :=
    (Functor.associator x u.op v.op).inv ≫ Functor.whiskerRight a v.op ≫ b
  let m := (P J K u).map g ≫ (derivedPushTriangle J K N A u v (u ⋙ v) (Iso.refl _)).inv.app Z
  refine (sectionsAcross_triangle J K N A u v (u ⋙ v) (Iso.refl _) x y z a b w
    (𝟙 ((P J K u).obj Y)) g m ?_ ?_).trans
    (sectionsAcross_triangle J L N A r s (u ⋙ v) e x t z c d w
      (squareChange J K N L A u v r s e g) (𝟙 ((P L N s).obj Z)) m ?_ ?_).symm
  · intro i
    change 𝟙 _ ≫ _ = 𝟙 _ ≫ _
    rfl
  · unfold m
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp]
  · intro i
    rw [← ha]
    change _ = 𝟙 _ ≫ _
    exact (Category.id_comp _).symm
  · unfold squareChange m
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
