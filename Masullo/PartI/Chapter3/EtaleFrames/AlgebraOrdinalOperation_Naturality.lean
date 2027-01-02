module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Section

/-!
# Naturality of transport in the total category

Paper: Complete I.3.5.5.1, pp. 107–108. The square obtained by changing the diagram before or after coCartesian transport commutes in the homotopy category of functors.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


variable {Z : SSet.{1}}
local notation "H" U:max => hm (ℒ U)

theorem post_post [((ihom K).obj X).Quasicategory] (f : X ⟶ Y) (g : Y ⟶ Z) {F G : K ⟶ X} (a : H F ⟶ H G) :
    postArrow g (postArrow f a) = postArrow (f ≫ g) a := by
  obtain ⟨d, rfl⟩ := homMk_surjective a
  let d' := (d.map ((ihom K).map f)).ofEq (post_vertex F _) (post_vertex G _)
  rw [postArrow_edge f d d' rfl, postArrow_edge g d'
    ((d'.map ((ihom K).map g)).ofEq (post_vertex _ _) (post_vertex _ _)) rfl]
  symm
  apply postArrow_edge
  rw [Functor.map_comp, NatTrans.comp_app_apply]
  rfl

theorem post_pre [((ihom X).obj Y).Quasicategory] (f : K ⟶ X) (g : Y ⟶ Z) {F G : X ⟶ Y} (a : H F ⟶ H G) :
    postArrow g (preArrow f a) = preArrow f (postArrow g a) := by
  obtain ⟨d, rfl⟩ := homMk_surjective a
  let v := (pre f).app Y
  let d' := (d.map v).ofEq (pre_app_app_ihomObj₀Equiv_symm f F)
    (pre_app_app_ihomObj₀Equiv_symm f G)
  let d'' := (d.map ((ihom X).map g)).ofEq (post_vertex F _) (post_vertex G _)
  rw [preArrow_edge f d d' rfl, postArrow_edge g d d'' rfl, postArrow_edge g d'
    ((d'.map ((ihom K).map g)).ofEq (post_vertex _ _) (post_vertex _ _)) rfl]
  symm
  apply preArrow_edge
  change ((ihom K).map g).app _ (((pre f).app Y).app _ d.edge) =
    ((pre f).app Z).app _ (((ihom X).map g).app _ d.edge)
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, NatTrans.naturality]

variable (p : X ⟶ Y) {s t : Y _⦋0⦌} {e : Edge s t}

theorem pre_lifted (T : CoCartesianTransport p e) (F : K ⟶ Z)
    (a : Z ⟶ (fiber p s : SSet)) :
    preArrow F (homMk (liftedEdge p T a)) = homMk (liftedEdge p T (F ≫ a)) := by
  apply preArrow_edge
  rw [liftedEdge_eq, liftedEdge_eq, ← SSet.yonedaEquiv_comp, curry_pre_app,
    comp_whiskerRight_assoc]

theorem lifted_natural [((ihom K).obj (fiber p s : SSet)).Quasicategory]
    [((ihom (fiber p s : SSet)).obj X).Quasicategory]
    (T : CoCartesianTransport p e) (a b : K ⟶ (fiber p s : SSet)) (α : H a ⟶ H b) :
    postArrow (fiber p s).ι α ≫ homMk (liftedEdge p T b) =
      homMk (liftedEdge p T a) ≫ postArrow (fiber p t).ι (postArrow T.functor α) := by
  have h := whisker_interchange α (homMk (liftedEdge p T (𝟙 _)))
  rw [pre_lifted, pre_lifted] at h
  rw [post_post]
  exact h

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
