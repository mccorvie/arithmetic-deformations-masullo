module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Restriction

/-!
# Interchange and change of base

Paper: Complete I.3.5.5.1, pp. 107–108. Whiskering the tensor comparison by a transformation of input diagrams commutes with applying the comparison at each end.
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
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)
local notation "H" w:max => hm (ℒ w)

theorem stage_interchange {F G : C ⥤ D} (f : F ⟶ G) [((ihom (nerve D)).obj Y).Quasicategory]
    {z w : nerve D ⟶ Y} (h : H z ⟶ H w) :
    M z f ≫ preArrow (nerveMap G) h = preArrow (nerveMap F) h ≫ M w f := by
  have a := whisker_interchange (M (𝟙 (nerve D)) f) h
  erw [post_stage, post_stage] at a
  exact a

theorem restrict_pair [((ihom X).obj Y).Quasicategory] (f : K ⟶ nerve C) (g : nerve C ⟶ X)
    {F G : X ⟶ Y} {L : nerve C ⟶ Y} (a : H F ⟶ H G) (b : H (g ≫ G) ⟶ H L)
    {c : H (f ≫ (g ≫ G)) ⟶ H (f ≫ L)} (h : preArrow f b = c) :
    preArrow f (preArrow g a ≫ b) = preArrow (f ≫ g) a ≫ c := by
  rw [preArrow_comp, pre_pre, h]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
