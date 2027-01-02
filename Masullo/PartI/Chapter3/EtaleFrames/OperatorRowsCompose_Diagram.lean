module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Triangle

/-!
# Composition for a diagram of analytic or formal opens

Paper: Complete I.3.5.3.1, pp. 102–103. The compatibility of the ordinary arrows in the diagram gives the equality
on complexes of all presheaves, transported through localization.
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

variable (e : u ⋙ v ≅ w)

variable {I : Type} [SmallCategory I]
  (x : I ⥤ Cᵒᵖ) (y : I ⥤ Bᵒᵖ) (z : I ⥤ Tᵒᵖ)
  (a : x ⋙ u.op ⟶ y) (b : y ⋙ v.op ⟶ z) (c : x ⋙ w.op ⟶ z)
local notation "V" => (ModuleCat A : Type 2)
local notation "D" F:max => Functor.mapDerivedCategory F

theorem moveOpen_triangle
    (hc : ∀ i, (e.hom.app (x.obj i).unop).op ≫ v.op.map (a.app i) ≫ b.app i = c.app i)
    (Z : DerivedCategory (Tᵒᵖ ⥤ V)) :
    (D (ρ x)).map ((exactTransfer (ρ v.op) (ρ u.op) (ρ w.op) (reindexMap A u v w e)).app Z) ≫
        (moveOpen A u x y a).app ((D (ρ v.op)).obj Z) ≫ (moveOpen A v y z b).app Z =
      (moveOpen A w x z c).app Z := by
  refine forward_transfer (ρ v.op) (ρ u.op) (ρ w.op) (ρ x) (ρ y) (ρ z)
    (reindexMap A u v w e) ((Functor.whiskeringLeft _ _ V).map a)
    ((Functor.whiskeringLeft _ _ V).map b) ((Functor.whiskeringLeft _ _ V).map c) ?_ Z
  intro H
  apply NatTrans.ext
  funext i
  change H.map (e.hom.app (x.obj i).unop).op ≫
    H.map (v.op.map (a.app i)) ≫ H.map (b.app i) = H.map (c.app i)
  rw [← H.map_comp, ← H.map_comp, hc]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
