module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Whiskering

/-!
# Functoriality of localized transformations

Paper: Complete I.3.5.5.1, pp. 107–108. The natural transformation in the homotopy category of diagrams respects precomposition and postcomposition.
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


open CAlgEndpoint
variable {B C D : Type 1} [Category.{0} B] [Category.{0} C] [Category.{0} D]
    {F G W : C ⥤ D}
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)

theorem pre_stage (w : nerve D ⟶ X) (A : B ⥤ C) (f : F ⟶ G) :
    preArrow (nerveMap A) (M w f) = M w (Functor.whiskerLeft A f) := by
  apply preArrow_edge
  erw [mapTransformation_edge, mapTransformation_edge, ← SSet.yonedaEquiv_comp,
    curry_pre_app, ← Category.assoc, nerve_whisker_left]

theorem post_stage (w : nerve D ⟶ X) (v : X ⟶ Y) (f : F ⟶ G) :
    postArrow v (M w f) = M (w ≫ v) f := by
  apply postArrow_edge
  erw [mapTransformation_edge, mapTransformation_edge, ← SSet.yonedaEquiv_comp,
    ← curry_natural_right, Category.assoc]

theorem stage_right (w : nerve D ⟶ X) (A : B ⥤ D) {f g : C ⥤ B} (a : f ⟶ g) :
    M (nerveMap A ≫ w) a = M w (Functor.whiskerRight a A) := by
  congr 1
  apply Edge.ext
  erw [mapTransformation_edge, mapTransformation_edge, ← Category.assoc, nerve_whisker_right]


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
