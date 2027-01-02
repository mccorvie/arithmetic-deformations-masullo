module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Across

/-!
# A derived comparison restricted to an entire small diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Simultaneous changes of the site and the family commute with selection on the comparison itself.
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


variable {M N : DerivedCategory (Lᵒᵖ ⥤ ModuleCat.{1} A)}

/-- Select the rows of a comparison into a family of derived sections. -/
@[expose] def selected (m : M ⟶ sectionsOver J A T X) :
    (D (ρ v)).obj M ⟶ (sectionsOn A J x).obj X :=
  (D (ρ v)).map m ≫ selectSections v T x a X

theorem selected_natural
    (f : X ⟶ (derivedPush J K A u).obj Y)
    (h : ∀ i, (r.app (v.obj i).unop).op ≫ b.app i = u.op.map (a.app i) ≫ s.app i)
    (m : M ⟶ sectionsOver J A T X) (n : N ⟶ sectionsOver K A T' Y) (g : M ⟶ N)
    (e : m ≫ CoverRows.sectionsAcross u T f ≫ sectionsRestrict K A r Y = g ≫ n) :
    selected v T x a m ≫ sectionsAcross J K u x y s f =
      (D (ρ v)).map g ≫ selected v T' y b n := by
  unfold selected
  rw [Category.assoc, ← selectSections_across u v T T' x y r a b s f h,
    ← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
