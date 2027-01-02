module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Specialization
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Inversion

/-!
# Specialization on selected objects

Paper: Complete I.3.5.3.1, pp. 102–103. The restriction of sections of a derived direct image to a diagram is canonically the diagram of sections at its image.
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


variable {I : Type} [SmallCategory I] (x : I ⥤ Cᵒᵖ) (t : I ⥤ Hᵒᵖ) (c : x ⋙ r.op ⟶ t)
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))} {Z : DerivedCategory (Sheaf N (ModuleCat.{1} A))}
    (g : Y ⟶ (derivedPush K N A v).obj Z)
local notation "P" J:max K:max u:max => derivedPush J K A u


/-- Identify sections on a diagram of opens with those on its image. -/
@[expose] def pushRows (Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    (sectionsOn A J x).obj ((P J K u).obj Y) ≅ (sectionsOn A K (x ⋙ u.op)).obj Y :=
  @asIso _ _ _ _ _ (sectionsAcross_isIso J K u x (x ⋙ u.op) (𝟙 _) (𝟙 ((P J K u).obj Y)))

/-- Inclusion of the images of the selected opens pulled along a square. -/
@[expose] def imageArrow : (x ⋙ u.op) ⋙ v.op ⟶ t ⋙ s.op :=
  (Functor.associator x u.op v.op).hom ≫
    Functor.whiskerLeft x (NatTrans.op e.hom) ≫
      (Functor.associator x r.op s.op).inv ≫ Functor.whiskerRight c s.op

theorem pushRows_change :
    (pushRows J K A u x Y).hom ≫
        sectionsAcross K N v (x ⋙ u.op) (t ⋙ s.op) (imageArrow u v r s e x t c) g =
      sectionsAcross J L r x t c (squareChange J K N L A u v r s e g) ≫
        (pushRows L N A s t Z).hom := by
  refine sectionsAcross_square J K N L A u v r s e x _ _ t (𝟙 _) _ c (𝟙 _) g ?_
  intro i
  simp only [imageArrow, NatTrans.id_app, CategoryTheory.Functor.map_id, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatTrans.op_app, Category.id_comp]
  erw [Category.id_comp, Category.comp_id]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
