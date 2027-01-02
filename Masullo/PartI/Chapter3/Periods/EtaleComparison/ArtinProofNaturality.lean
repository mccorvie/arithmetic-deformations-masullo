module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSequence

/-!
# Naturality of the boundary class for a two-open cover
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite TopologicalSpace
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {T : TopCat.{0}} {U Y : Loc(T)}
local notation "K" => localTopology T
local notation "J" => Opens.grothendieckTopology U.left
local notation "P" => MorphismProperty.Over.map ⊤ U.prop
variable (i : Y ⟶ U) (V W : Opens U.left)
local notation "r" => Opens.comap i.left.hom

/-- Restrict a morphism of charts to the inverse image of an open. -/
@[expose] def onPart : part Y ((r) V) ⟶ part U V :=
  let g : (part Y ((r) V)).left ⟶ (part U V).left :=
    TopCat.ofHom ⟨fun x => (⟨i.left x.val, x.property⟩ : V),
      (i.left.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  MorphismProperty.Over.homMk g (by
    change ((inc Y ((r) V)).left ≫ i.left) ≫ U.hom = (inc Y ((r) V)).left ≫ Y.hom
    erw [Category.assoc, MorphismProperty.Over.w i]) trivial

theorem onPart_inc : onPart i V ≫ inc U V = inc Y ((r) V) ≫ i :=
  MorphismProperty.Over.Hom.ext rfl

/-- Map of the free abelian sheaves on the two open parts. -/
@[expose] def openArrow :
    (openFree Y).obj ((r) V) ⟶ (openFree U).obj V :=
  (freeYoneda.{1} (K)).map (onPart i V)

theorem openArrow_naturality (e : V ≤ W) :
    (openFree Y).map (homOfLE (show (r) V ≤ (r) W from fun _ h => e h)) ≫ openArrow i W =
      openArrow i V ≫ (openFree U).map (homOfLE e) := by
  have he : (pieces Y).map (homOfLE (show (r) V ≤ (r) W from fun _ h => e h)) ≫ onPart i W =
      onPart i V ≫ (pieces U).map (homOfLE e) := MorphismProperty.Over.Hom.ext rfl
  exact ((freeYoneda.{1} (K)).map_comp _ _).symm.trans
    ((congrArg (freeYoneda.{1} (K)).map he).trans ((freeYoneda.{1} (K)).map_comp _ _))

/-- The morphism of exact sequences for the inverse image cover. -/
@[expose] def unionMap :
    unionComplex Y ((r) V) ((r) W) ⟶ unionComplex U V W where
  τ₁ := openArrow i (V ⊓ W)
  τ₂ := biprod.map (openArrow i V) (openArrow i W)
  τ₃ := openArrow i (V ⊔ W)
  comm₁₂ := by
    apply biprod.hom_ext
    · dsimp only [unionComplex]
      erw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
      exact (openArrow_naturality i (V ⊓ W) V inf_le_left).symm
    · dsimp only [unionComplex]
      erw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
        Preadditive.neg_comp, Preadditive.comp_neg]
      exact congrArg Neg.neg (openArrow_naturality i (V ⊓ W) W inf_le_right).symm
  comm₂₃ := by
    apply biprod.hom_ext'
    · dsimp only [unionComplex]
      erw [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
      exact (openArrow_naturality i V (V ⊔ W) le_sup_left).symm
    · dsimp only [unionComplex]
      erw [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc]
      exact (openArrow_naturality i W (V ⊔ W) le_sup_right).symm

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
