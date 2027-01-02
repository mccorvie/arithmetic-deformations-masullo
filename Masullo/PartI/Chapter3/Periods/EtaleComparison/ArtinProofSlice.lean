module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRelative
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Opens
public import StacksFrontier.CategoryTheory.Sites.LocallyBijectiveUniverse
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.CategoryTheory.Sites.Pullback
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.ZariskiSite
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfALocalizedSite

/-!
# Restriction of an injective sheaf to a local homeomorphism

Identify local homeomorphisms over a chart with the slice of the
original site. The restriction of an injective abelian sheaf is then
injective by exactness of extension by zero.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits EtaleToClassicalSite

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {T : TopCat.{0}} (U : Loc(T))
local notation "K" => localTopology T
local notation "J" => localTopology U.left
local notation "P" => MorphismProperty.Over.map ⊤ U.prop

/-- View a local homeomorphism over a chart as an object of the
localized classical site. -/
@[expose] def toSlice : Loc(U.left) ⥤ Over U where
  obj V := Over.mk (Y := (P).obj V) (MorphismProperty.Over.homMk V.hom rfl trivial)
  map i := Over.homMk ((P).map i) (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w i))
  map_id _ := Over.OverMorphism.ext ((P).map_id _)
  map_comp _ _ := Over.OverMorphism.ext ((P).map_comp _ _)

instance toSliceFaithful : (toSlice U).Faithful where
  map_injective {V W} _f _g h := MorphismProperty.Over.Hom.ext
    (congrArg (fun a : (toSlice U).obj V ⟶ (toSlice U).obj W => a.left.left) h)

instance toSliceFull : (toSlice U).Full where
  map_surjective {V W} f := by
    have h : f.left.left ≫ W.hom = V.hom :=
      congrArg (fun a : ((toSlice U).obj V).left ⟶ U => a.left) (Over.w f)
    exact ⟨MorphismProperty.Over.homMk f.left.left h trivial,
      Over.OverMorphism.ext (MorphismProperty.Over.Hom.ext rfl)⟩

instance toSliceEssSurj : (toSlice U).EssSurj where
  mem_essImage V := by
    have h : localHomeo V.hom.left := localHomeo.of_postcomp V.hom.left U.hom U.prop
      (by rw [MorphismProperty.Over.w]; exact V.left.prop)
    let W := MorphismProperty.Over.mk ⊤ V.hom.left h
    let e : ((toSlice U).obj W).left ≅ V.left :=
      MorphismProperty.Over.isoMk (Iso.refl V.left.left)
        (by exact (Category.id_comp V.left.hom).trans (MorphismProperty.Over.w V.hom).symm)
    refine ⟨W, ⟨Over.isoMk e ?_⟩⟩
    exact MorphismProperty.Over.Hom.ext (Category.id_comp V.hom.left)

instance toSliceEquivalence : (toSlice U).IsEquivalence where

theorem slice_covers : CoverPreserving (J) ((K).over U) (toSlice U) where
  cover_preserve {V S} h := by
    intro x
    obtain ⟨W, f, hf, w, hw⟩ := h x
    have h₁ := Presieve.image_mem_functorPushforward (toSlice U) S.arrows hf
    exact ⟨_, ((toSlice U).map f).left,
      Presieve.image_mem_functorPushforward (Over.forget U) _ h₁, w, hw⟩

instance toSliceContinuous : (toSlice U).IsContinuous (J) ((K).over U) :=
  (Functor.isContinuous_iff_coverPreserving (F := toSlice U)).mpr (slice_covers U)

/-- Pushforward along a left exact continuous functor preserves
injective abelian sheaves in the required coefficient universe. -/
theorem push_injectives {C D : Type 1} [Category.{0} C] [Category.{0} D] [HasFiniteLimits C]
    (j : GrothendieckTopology C) (k : GrothendieckTopology D)
    (F : C ⥤ D) [F.IsContinuous j k] [PreservesFiniteLimits F] :
    (F.sheafPushforwardContinuous Ab₁ j k).PreservesInjectiveObjects := by
  have : RepresentablyFlat F := flat_of_preservesFiniteLimits _
  have : PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ Ab₁) ⥤ _) := by
    refine Stacks.Topology.lan_preservesFiniteLimits_of_flat _ fun U ↦ ?_
    have : IsFiltered (CostructuredArrow F.op U) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence F (Opposite.unop U))
    have : PreservesFilteredColimitsOfSize.{0,1} (forget Ab₁) :=
      preservesFilteredColimitsOfSize_of_univLE.{1,1,0,1} _
    infer_instance
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F Ab₁ j k
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

/-- Direct image in this universe is a right adjoint. -/
theorem push_right {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (j : GrothendieckTopology C) (k : GrothendieckTopology D)
    (F : C ⥤ D) [F.IsContinuous j k] :
    (F.sheafPushforwardContinuous Ab₁ j k).IsRightAdjoint :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F Ab₁ j k).isRightAdjoint

theorem post_continuous : (P).IsContinuous (J) (K) :=
  Functor.isContinuous_comp (toSlice U) (Over.forget U) (J) ((K).over U) (K)

attribute [local instance] post_continuous

/-- Precomposition by composition of local homeomorphisms preserves
injectives, without a separation or finiteness condition on the chart. -/
theorem post_injectives :
    ((P).sheafPushforwardContinuous Ab₁ (J) (K)).PreservesInjectiveObjects := by
  have := Stacks.Cohomology.LocalizedSite.preservesInjectiveObjects_overPullback.{0,1,1} (K) U
  have := push_injectives (J) ((K).over U) (toSlice U)
  exact Functor.preservesInjectiveObjects_comp ((K).overPullback Ab₁ U)
    ((toSlice U).sheafPushforwardContinuous Ab₁ (J) ((K).over U))

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
