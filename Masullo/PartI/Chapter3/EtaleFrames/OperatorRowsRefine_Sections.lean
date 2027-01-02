module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Index
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Inversion

/-!
# Refinement of the diagram of sections over a change of sites

Paper: Complete I.3.5.3.1, pp. 102–103. The two restrictions are compared before taking any limit.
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


variable (A J) in
/-- Restrict the indexing diagram and pull the sections to the selected opens. -/
@[expose] def refineRows (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    (D (ρ k)).obj ((sectionsOn A J x).obj X) ⟶ (sectionsOn A J x').obj X :=
  (moveIndex A x k x' s).app ((S J).obj X)

theorem moveOpen_refine
    (h : ∀ i, a.app (k.obj i) ≫ t.app i = u.op.map (s.app i) ≫ b.app i)
    (M : DerivedCategory (Bᵒᵖ ⥤ V)) :
    (D (ρ k)).map ((moveOpen A u x y a).app M) ≫ (moveIndex A y k y' t).app M =
      (moveIndex A x k x' s).app ((D (ρ u.op)).obj M) ≫ (moveOpen A u x' y' b).app M := by
  refine forward_paste (ρ u.op) (ρ x) (ρ y) (ρ k) (ρ x') (ρ y')
    ((Functor.whiskeringLeft _ _ V).map a) ((Functor.whiskeringLeft _ _ V).map s)
    ((Functor.whiskeringLeft _ _ V).map b) ((Functor.whiskeringLeft _ _ V).map t) ?_ M
  intro F
  apply NatTrans.ext
  funext i
  change F.map (a.app (k.obj i)) ≫ F.map (t.app i) =
    F.map (u.op.map (s.app i)) ≫ F.map (b.app i)
  rw [← F.map_comp, ← F.map_comp, h]

theorem sectionsAcross_refine (f : X ⟶ (derivedPush J K A u).obj Y)
    (h : ∀ i, a.app (k.obj i) ≫ t.app i = u.op.map (s.app i) ≫ b.app i) :
    (D (ρ k)).map (sectionsAcross J K u x y a f) ≫ refineRows A K k y y' t Y =
      refineRows A J k x x' s X ≫ sectionsAcross J K u x' y' b f := by
  have hn := (moveIndex A x k x' s).naturality
    ((S J).map f ≫ (sectionsReindex J K A u).hom.app Y)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  unfold refineRows sectionsAcross across
  erw [Functor.map_comp, Category.assoc, moveOpen_refine u k x y x' y' a b s t h,
    ← Category.assoc, hn, Category.assoc]
  rfl

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
