module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Sections
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Push

/-!
# Refining the image family

Paper: Complete I.3.5.3.1, pp. 102–103. The change of diagram commutes with evaluating the derived direct image.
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
    {I I' : Type} [SmallCategory I] [SmallCategory I'] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "S" J:max => totalRightDerived (sheafToPresheaf J V)
variable {J : GrothendieckTopology C} {K : GrothendieckTopology B}
    (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]
    (k : I' ⥤ I) (x : I ⥤ Cᵒᵖ) (y : I ⥤ Bᵒᵖ) (x' : I' ⥤ Cᵒᵖ) (y' : I' ⥤ Bᵒᵖ)
    (a : x ⋙ u.op ⟶ y) (b : x' ⋙ u.op ⟶ y') (s : k ⋙ x ⟶ x') (t : k ⋙ y ⟶ y')
    {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}


theorem refineRows_isIso [IsIso s] (M : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    IsIso (refineRows A J k x x' s M) := by
  have hd : IsIso (moveIndex A x k x' s) := by apply forward_isIso
  exact NatIso.isIso_app_of_isIso _ _

/-- The induced map of diagrams on the target site. -/
@[expose] def refineImage : k ⋙ (x ⋙ u.op) ⟶ x' ⋙ u.op :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight s u.op

theorem refineImage_app (i : I') :
    (refineImage u k x x' s).app i = u.op.map (s.app i) :=
  Category.id_comp _

theorem pushRows_refine (Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    (D (ρ k)).map (pushRows J K A u x Y).hom ≫
        refineRows A K k (x ⋙ u.op) (x' ⋙ u.op) (refineImage u k x x' s) Y =
      refineRows A J k x x' s ((derivedPush J K A u).obj Y) ≫ (pushRows J K A u x' Y).hom := by
  refine sectionsAcross_refine u k x _ x' _ (𝟙 _) (𝟙 _) s (refineImage u k x x' s)
    (𝟙 ((derivedPush J K A u).obj Y)) ?_
  intro i
  rw [NatTrans.id_app, Category.id_comp, refineImage_app, NatTrans.id_app]
  exact (Category.comp_id _).symm

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
