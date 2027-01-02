module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Selected

/-!
# Selecting a refined diagram of rows

Paper: Complete I.3.5.3.1, pp. 102–103. Refining the small diagram is allowed to move the selected rows along a family of arrows.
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

variable {C B L : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} L]
    {I : Type} [SmallCategory I] {A : Type 1} [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "S" J:max => totalRightDerived (sheafToPresheaf J V)
variable {J : GrothendieckTopology C} {I' : Type} [SmallCategory I']
    (v : I ⥤ Lᵒᵖ) (k : I' ⥤ I) (w : I' ⥤ Lᵒᵖ) (t : k ⋙ v ⟶ w)
    (T : L ⥤ C) (x : I ⥤ Cᵒᵖ) (y : I' ⥤ Cᵒᵖ)
    (a : v ⋙ T.op ⟶ x) (b : w ⋙ T.op ⟶ y) (s : k ⋙ x ⟶ y)
    {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}


variable (A) in
/-- Pullback along k followed by a map between labels in the large index category. -/
@[expose] def indexMap :
    D (ρ v) ⋙ D (ρ k) ⟶ D (ρ w) :=
  forward _ _ _ ((Functor.whiskeringLeft _ _ V).map t)

theorem selectSections_refine
    (h : ∀ i, a.app (k.obj i) ≫ s.app i = T.op.map (t.app i) ≫ b.app i)
    (X : DerivedCategory (Sheaf J V)) :
    (D (ρ k)).map (selectSections v T x a X) ≫ (moveIndex A x k y s).app ((S J).obj X) =
      (indexMap A v k w t).app (sectionsOver J A T X) ≫ selectSections w T y b X := by
  refine forward_paste (ρ T.op) (ρ v) (ρ x) (ρ k) (ρ w) (ρ y)
    ((Functor.whiskeringLeft _ _ V).map a) ((Functor.whiskeringLeft _ _ V).map t)
    ((Functor.whiskeringLeft _ _ V).map b) ((Functor.whiskeringLeft _ _ V).map s) ?_ ((S J).obj X)
  intro F
  apply NatTrans.ext
  funext i
  change F.map (a.app (k.obj i)) ≫ F.map (s.app i) =
    F.map (T.op.map (t.app i)) ≫ F.map (b.app i)
  rw [← F.map_comp, ← F.map_comp, h]

theorem selected_refine
    (h : ∀ i, a.app (k.obj i) ≫ s.app i = T.op.map (t.app i) ≫ b.app i)
    {M : DerivedCategory (Lᵒᵖ ⥤ V)} (m : M ⟶ sectionsOver J A T X) :
    (D (ρ k)).map (selected v T x a m) ≫ (moveIndex A x k y s).app ((S J).obj X) =
      (indexMap A v k w t).app M ≫ selected w T y b m := by
  have hn := (indexMap A v k w t).naturality m
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  unfold selected
  erw [Functor.map_comp, Category.assoc, selectSections_refine v k w t T x y a b s h,
    ← Category.assoc, hn, Category.assoc]
  rfl

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
