module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Small

/-!
# Selecting rows after pullback

Paper: Complete I.3.5.3.1, pp. 102–103. The site pullback on a large family restricts to the actual
pullback on the small diagram with the given maps of objects.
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
variable {J : GrothendieckTopology C} {K : GrothendieckTopology B}
    (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]
    (v : I ⥤ Lᵒᵖ)
    (T : L ⥤ C) (T' : L ⥤ B) (x : I ⥤ Cᵒᵖ) (y : I ⥤ Bᵒᵖ)
    (r : T' ⟶ T ⋙ u) (a : v ⋙ T.op ⟶ x) (b : v ⋙ T'.op ⟶ y) (s : x ⋙ u.op ⟶ y)
    {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}


variable (f : X ⟶ (derivedPush J K A u).obj Y)
local notation "input" => CategoryTheory.Functor.map (S J) f ≫ NatTrans.app (Iso.hom (sectionsReindex J K A u)) Y

theorem restrict_after_site :
    CoverRows.sectionsAcross u T f ≫ sectionsRestrict K A r Y =
      (D (ρ T.op)).map (input) ≫ (moveRows A u T T' r).app ((S K).obj Y) := by
  unfold moveRows
  rw [forward_eq]
  exact Category.assoc _ _ _

theorem selectSections_across
    (h : ∀ i, (r.app (v.obj i).unop).op ≫ b.app i = u.op.map (a.app i) ≫ s.app i) :
    (D (ρ v)).map (CoverRows.sectionsAcross u T f ≫ sectionsRestrict K A r Y) ≫
        selectSections v T' y b Y =
      selectSections v T x a X ≫ sectionsAcross J K u x y s f := by
  have hn := (selectRows A v T x a).naturality (input)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  unfold selectSections sectionsAcross across
  erw [restrict_after_site u T T' r f, Functor.map_comp, Category.assoc,
    selectRows_paste u v T T' x y r a b s h, ← Category.assoc, hn, Category.assoc]
  rfl

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
