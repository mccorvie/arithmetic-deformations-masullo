module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Functorial

/-!
# Change of localization functor

Paper: Complete I.3.5.5.1, pp. 107–108. The equality of two localization functors transports the whole diagram of arrows and commutes with restriction of diagrams.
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
local notation "H" U:max => hm (ℒ U)

/-- Change the localization target map by an equality. -/
@[expose] def stageEq {z w : nerve D ⟶ X} (h : z = w) (F : C ⥤ D) :
    H (nerveMap F ≫ z) ≅ H (nerveMap F ≫ w) :=
  eqToIso (congrArg (fun f => H (nerveMap F ≫ f)) h)

theorem stageEq_natural {z w : nerve D ⟶ X} (h : z = w) {F G : C ⥤ D} (f : F ⟶ G) :
    (stageEq h F).hom ≫ M w f = M z f ≫ (stageEq h G).hom := by
  subst w
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

theorem pre_stageEq {z w : nerve D ⟶ X} (h : z = w) (F : C ⥤ D) (A : B ⥤ C) :
    preArrow (nerveMap A) (stageEq h F).hom = (stageEq h (A ⋙ F)).hom := by
  subst w
  exact preArrow_id _ _

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
