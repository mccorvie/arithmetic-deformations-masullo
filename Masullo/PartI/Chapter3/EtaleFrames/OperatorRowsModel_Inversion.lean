module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Index

/-!
# Isomorphic transport on a small diagram

Paper: Complete I.3.5.3.1, pp. 102–103. A site map with an invertible coefficient comparison and isomorphic images of the indexed opens gives invertible transport on the sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck


variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    {A : Type 1} [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]
    {I : Type} [SmallCategory I] (x : I ⥤ Cᵒᵖ) (y : I ⥤ Bᵒᵖ)
    (s : x ⋙ u.op ⟶ y) {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (f : X ⟶ (derivedPush J K A u).obj Y)

theorem sectionsAcross_isIso [IsIso f] [IsIso s] : IsIso (sectionsAcross J K u x y s f) := by
  have : IsIso (moveOpen A u x y s) := by apply forward_isIso
  unfold sectionsAcross across
  refine IsIso.comp_isIso' ?_ ?_
  · apply Functor.map_isIso
  · exact ((asIso (moveOpen A u x y s)).app _).isIso_hom

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
