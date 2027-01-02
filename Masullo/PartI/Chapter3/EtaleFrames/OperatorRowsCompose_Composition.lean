module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Diagram

/-!
# Composition on sections over whole diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. A triangle of maps of complexes of sheaves induces the corresponding
triangle on every compatible family of opens.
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

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology T)
    (A : Type 1) [CommRing A] (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T)

/-- Restriction of diagrams of modules along a functor. -/
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X

variable [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w] (e : u ⋙ v ≅ w)


variable {I : Type} [SmallCategory I]
  (x : I ⥤ Cᵒᵖ) (y : I ⥤ Bᵒᵖ) (z : I ⥤ Tᵒᵖ)
  (a : x ⋙ u.op ⟶ y) (b : y ⋙ v.op ⟶ z) (c : x ⋙ w.op ⟶ z)
local notation "V" => (ModuleCat A : Type 2)
local notation "D" F:max => Functor.mapDerivedCategory F

local notation "T₀" J:max => totalRightDerived (sheafToPresheaf J V)
local notation "s" J:max K:max u:max => Iso.hom (sectionsReindex J K A u)
local notation "P" J:max K:max u:max => derivedPush J K A u

variable {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))} {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
  {Z : DerivedCategory (Sheaf N (ModuleCat.{1} A))}
  (f : X ⟶ (derivedPush J K A u).obj Y) (g : Y ⟶ (derivedPush K N A v).obj Z) (h : X ⟶ (derivedPush J N A w).obj Z)


theorem sheaf_triangle
    (hg : h ≫ (derivedPushTriangle J K N A u v w e).hom.app Z =
      f ≫ (P J K u).map g) :
    ((T₀ J).map f ≫ (s J K u).app Y) ≫
        (D (ρ u.op)).map ((T₀ K).map g ≫ (s K N v).app Z) =
      ((T₀ J).map h ≫ (s J N w).app Z) ≫
        (exactTransfer (ρ v.op) (ρ u.op) (ρ w.op) (reindexMap A u v w e)).app ((T₀ N).obj Z) := by
  have hn := (s J K u).naturality g
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  erw [Category.assoc, Category.assoc, siteSections_triangle J K N A u v w e Z,
    ← (T₀ J).map_comp_assoc, hg, (T₀ J).map_comp, Category.assoc, reassoc_of% hn,
    Functor.map_comp]

theorem sectionsAcross_triangle
    (hc : ∀ i, (e.hom.app (x.obj i).unop).op ≫ v.op.map (a.app i) ≫ b.app i = c.app i)
    (hg : h ≫ (derivedPushTriangle J K N A u v w e).hom.app Z =
      f ≫ (P J K u).map g) :
    sectionsAcross J K u x y a f ≫ sectionsAcross K N v y z b g =
      sectionsAcross J N w x z c h := by
  let l := (T₀ K).map g ≫ (s K N v).app Z
  have hn := (moveOpen A u x y a).naturality l
  dsimp only [Functor.comp_map, Functor.comp_obj, l] at hn
  unfold sectionsAcross across
  erw [Category.assoc, ← Category.assoc _ ((D (ρ y)).map _) _, ← hn,
    Category.assoc, ← (D (ρ x)).map_comp_assoc,
    sheaf_triangle J K N A u v w e f g h hg, (D (ρ x)).map_comp, Category.assoc,
    moveOpen_triangle A u v w e x y z a b c hc]
  rfl

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
