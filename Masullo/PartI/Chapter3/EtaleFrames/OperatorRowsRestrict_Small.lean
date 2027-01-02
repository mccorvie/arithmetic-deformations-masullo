module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Restriction

/-!
# Selection of a small diagram from a family of sections

Paper: Complete I.3.5.3.1, pp. 102–103. An isomorphism of the selected objects induces an isomorphism
after localizing. Selection commutes with pullback and subsequent refinement.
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


variable (A) in
/-- Select the rows indexed by v and restrict them to x. -/
@[expose] def selectRows :
    D (ρ T.op) ⋙ D (ρ v) ⟶ D (ρ x) :=
  forward _ _ _ ((Functor.whiskeringLeft _ _ V).map a)

theorem selectRows_isIso [IsIso a] : IsIso (selectRows A v T x a) := by
  apply forward_isIso

/-- A row selection on derived sections. -/
@[expose] def selectSections (X : DerivedCategory (Sheaf J V)) :
    (D (ρ v)).obj (sectionsOver J A T X) ⟶ (sectionsOn A J x).obj X :=
  (selectRows A v T x a).app ((S J).obj X)

theorem selectSections_isIso [IsIso a] (X : DerivedCategory (Sheaf J V)) :
    IsIso (selectSections v T x a X) := by
  have := selectRows_isIso (A := A) v T x a
  exact inferInstanceAs (IsIso ((selectRows A v T x a).app ((S J).obj X)))

variable (A) in
/-- Simultaneous change of the site and of the objects over each large index. -/
@[expose] def moveRows :
    D (ρ u.op) ⋙ D (ρ T.op) ⟶ D (ρ T'.op) :=
  forward _ _ _ ((Functor.whiskeringLeft _ _ V).map (NatTrans.op r))

theorem selectRows_paste
    (h : ∀ i, (r.app (v.obj i).unop).op ≫ b.app i = u.op.map (a.app i) ≫ s.app i)
    (Z : DerivedCategory (Bᵒᵖ ⥤ V)) :
    (D (ρ v)).map ((moveRows A u T T' r).app Z) ≫
        (selectRows A v T' y b).app Z =
      (selectRows A v T x a).app ((D (ρ u.op)).obj Z) ≫
        (moveOpen A u x y s).app Z := by
  refine forward_paste (ρ u.op) (ρ T.op) (ρ T'.op) (ρ v) (ρ x) (ρ y)
    ((Functor.whiskeringLeft _ _ V).map (NatTrans.op r)) ((Functor.whiskeringLeft _ _ V).map a)
    ((Functor.whiskeringLeft _ _ V).map s) ((Functor.whiskeringLeft _ _ V).map b) ?_ Z
  intro F
  apply NatTrans.ext
  funext i
  change F.map (r.app (v.obj i).unop).op ≫ F.map (b.app i) =
    F.map (u.op.map (a.app i)) ≫ F.map (s.app i)
  rw [← F.map_comp, ← F.map_comp, h]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
