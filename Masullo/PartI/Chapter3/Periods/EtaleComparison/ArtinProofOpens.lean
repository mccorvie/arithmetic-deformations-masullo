module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSlice
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGerms
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Inverse
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofConstants
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Restricting abelian sheaves to the opens of a single chart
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

variable {T : TopCat.{0}} (U : Loc(T))
local notation "K" => localTopology T
local notation "J" => Opens.grothendieckTopology U.left
local notation "P" => MorphismProperty.Over.map ⊤ U.prop

/-- Open parts of the total space, viewed as charts over the original space. -/
@[expose] def pieces : Opens U.left ⥤ Loc(T) := openBasis U.left ⋙ (P)

instance piecesContinuous : (pieces U).IsContinuous (J) (K) := by
  have := post_continuous U
  exact Functor.isContinuous_comp (openBasis U.left) (P) (J) (localTopology U.left) (K)

local notation "R" => Functor.sheafPushforwardContinuous (pieces U) Ab₁ (J) (K)

instance piecesInjectives : (R).PreservesInjectiveObjects := by
  have := post_continuous U
  have := post_injectives U
  exact Functor.preservesInjectiveObjects_comp
    ((P).sheafPushforwardContinuous Ab₁ (localTopology U.left) (K))
    ((openBasis U.left).sheafPushforwardContinuous Ab₁ (J) (localTopology U.left))

private theorem smaller (V : Opens U.left) (O : Opens ((pieces U).obj V).left)
    (x : ((pieces U).obj V).left) (hx : x ∈ O) :
    ∃ (W : Opens U.left) (j : W ⟶ V), (x : V).val ∈ W ∧
      ∀ y, ((pieces U).map j).left y ∈ O := by
  let W : Opens U.left := ⟨Subtype.val '' (O : Set ((pieces U).obj V).left), V.isOpenEmbedding.isOpenMap _ O.isOpen⟩
  have hw : W ≤ V := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  refine ⟨W, homOfLE hw, ⟨x, hx, rfl⟩, ?_⟩
  intro y
  obtain ⟨z, hz, he⟩ := (y : W).property
  have h : z = (((pieces U).map (homOfLE hw)).left y : V) := Subtype.ext he
  exact h ▸ hz

instance piecesEpis : (R).PreservesEpimorphisms where
  preserves {F G} f hf := by
    suffices Sheaf.IsLocallySurjective ((R).map f) by infer_instance
    constructor
    intro V a x hx
    obtain ⟨O, b, ho, hb⟩ := open_lift (U := (pieces U).obj V) f a (⟨x, hx⟩ : V)
    obtain ⟨W, j, hj, hw⟩ := smaller U V O (⟨x, hx⟩ : V) ho
    obtain ⟨k, hk⟩ := fac_inc ((pieces U).map j) O hw
    refine ⟨W, j, ⟨F.obj.map k.op b, ?_⟩, hj⟩
    change f.hom.app _ (F.obj.map k.op b) = G.obj.map ((pieces U).map j).op a
    erw [← hk, op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, ← hb]
    exact ConcreteCategory.congr_hom (f.hom.naturality k.op) b

private theorem lift_local :
    (J).WEqualsLocallyBijective Ab₁ :=
  CategoryTheory.wEqualsLocallyBijective_addCommGrpCat_of_essentiallySmall.{1,0,0} _

/-- Restriction to the opens of any chart preserves constant sheaves. -/
theorem pieces_constant (A : Ab₁) :
    Nonempty (((constantSheaf (J) Ab₁).obj A) ≅ (R).obj ((constantSheaf (K) Ab₁).obj A)) := by
  have := lift_local U
  have hw : (J).W (constants (K) (pieces U) A) := by
    apply ((J).W_iff_isLocallyBijective _).mpr
    constructor
    · constructor
      rintro ⟨V⟩ a b h x hx
      exact ⟨V, 𝟙 _, constant_injective A (U := (pieces U).obj V) (⟨x, hx⟩ : V) h, hx⟩
    · constructor
      intro V a x hx
      obtain ⟨f, hf⟩ := section_values A (U := (pieces U).obj V) a
      let z : ((pieces U).obj V).left := (⟨x, hx⟩ : V)
      let O : Opens ((pieces U).obj V).left := ⟨{y | f y = f z},
        IsLocallyConstant.iff_isOpen_fiber_apply.mp f.isLocallyConstant z⟩
      obtain ⟨W, j, hj, hw⟩ := smaller U V O z rfl
      exact ⟨W, j, ⟨f z, hf ((pieces U).map j) _ hw⟩, hj⟩
  let Y := (R).obj ((constantSheaf (K) Ab₁).obj A)
  let u := ((sheafificationAdjunction (J) Ab₁).homEquiv _ Y).symm (constants (K) (pieces U) A)
  have : IsIso u := sheafification_iso (Y := Y) (constants (K) (pieces U) A) hw
  exact ⟨asIso u⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
