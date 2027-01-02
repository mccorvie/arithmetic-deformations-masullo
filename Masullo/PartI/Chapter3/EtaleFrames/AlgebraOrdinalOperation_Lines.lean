module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Conjugate
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDiscrete_Marking
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Sections

/-!
# The two whiskerings

Paper: Complete I.3.5.5.1, pp. 107–108. Record precomposition and postcomposition of arrows with the correct source and target families.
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

@[expose] def postArrow {F G : K ⟶ X} (g : X ⟶ Y)
    (a : H F ⟶ H G) : H (F ≫ g) ⟶ H (G ≫ g) :=
  moveArrow ((ihom K).map g) (post_vertex F g) (post_vertex G g) a

@[expose] def preArrow {f g : X ⟶ Y} (F : K ⟶ X)
    (b : H f ⟶ H g) : H (F ≫ f) ⟶ H (F ≫ g) :=
  moveArrow ((pre F).app Y) (pre_app_app_ihomObj₀Equiv_symm F f)
    (pre_app_app_ihomObj₀Equiv_symm F g) b

theorem whisker_interchange [((ihom K).obj X).Quasicategory]
    [((ihom X).obj Y).Quasicategory] {F G : K ⟶ X} {f g : X ⟶ Y}
    (a : H F ⟶ H G) (b : H f ⟶ H g) :
    postArrow f a ≫ preArrow G b = preArrow F b ≫ postArrow g a :=
  moveArrow_natural (MonoidalClosed.comp K X Y)
    ((ihom K).map f) ((ihom K).map g) ((pre F).app Y) ((pre G).app Y)
    (internal_post_edge f) (internal_post_edge g) (internal_pre_edge F) (internal_pre_edge G)
    (post_vertex _ _) (post_vertex _ _) (post_vertex _ _) (post_vertex _ _)
    (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _)
    (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _) a b

theorem preArrow_comp (F : K ⟶ X) {f g h : X ⟶ Y}
    (a : H f ⟶ H g) (b : H g ⟶ H h) :
    preArrow F (a ≫ b) = preArrow F a ≫ preArrow F b :=
  moveArrow_comp _ _ _ _ a b

theorem postArrow_comp (g : X ⟶ Y) {F G T : K ⟶ X}
    (a : H F ⟶ H G) (b : H G ⟶ H T) :
    postArrow g (a ≫ b) = postArrow g a ≫ postArrow g b :=
  moveArrow_comp _ _ _ _ a b

theorem preArrow_id (F : K ⟶ X) (f : X ⟶ Y) :
    preArrow F (𝟙 (H f)) = 𝟙 (H (F ≫ f)) :=
  moveArrow_id _ _

theorem postArrow_id (g : X ⟶ Y) (F : K ⟶ X) :
    postArrow g (𝟙 (H F)) = 𝟙 (H (F ≫ g)) :=
  moveArrow_id _ _

theorem preArrow_edge (F : K ⟶ X) {f g : X ⟶ Y} (a : Edge (ℒ f) (ℒ g))
    (b : Edge (ℒ (F ≫ f)) (ℒ (F ≫ g)))
    (h : b.edge = ((pre F).app Y).app _ a.edge) :
    preArrow F (homMk a) = homMk b :=
  moveArrow_edge _ _ _ a b h

theorem postArrow_edge (g : X ⟶ Y) {F G : K ⟶ X} (a : Edge (ℒ F) (ℒ G))
    (b : Edge (ℒ (F ≫ g)) (ℒ (G ≫ g)))
    (h : b.edge = ((ihom K).map g).app _ a.edge) :
    postArrow g (homMk a) = homMk b :=
  moveArrow_edge _ _ _ a b h

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
