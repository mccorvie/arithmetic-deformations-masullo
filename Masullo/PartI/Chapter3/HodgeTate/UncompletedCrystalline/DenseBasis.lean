module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.AffineRestriction
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DenseBasis_Imports

/-! # Restricting injective sheaves through a small basis

Kan extension from the basis uses small limits. This allows a coefficient
change, including the passage to modules in a larger universe.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.AffineRestriction

open CategoryTheory Limits Opposite
variable {C J : Type 1} [Category.{0} C] [Category.{0} J] [EssentiallySmall.{0} C]
  {R : Type} [CommRing R] {B : Type 2} [Category.{1} B] [Abelian B]
local notation "M" => (ModuleCat R : Type 1)

variable (i : C ⥤ J) (K : GrothendieckTopology J) [i.IsCoverDense K] [i.Full] [i.Faithful]

private theorem has_limit (X : Jᵒᵖ) :
    HasLimitsOfShape (StructuredArrow X i.op) M := hasLimitsOfShape_of_essentiallySmall.{0} _ _

attribute [local instance] has_limit

private theorem small_sheafify (L : GrothendieckTopology C) : HasSheafify L M :=
  hasSheafifyEssentiallySmallSite.{0} _ _

/-- Sheafification and enough injectives may be checked on the small basis. -/
public theorem sheaf_category (i : C ⥤ J) [i.IsCoverDense K] [i.Full] [i.Faithful] :
    HasSheafify K M ∧ EnoughInjectives (Sheaf K M) := by
  let L := i.inducedTopology K
  let U := i.sheafPushforwardContinuous M L K
  have := small_sheafify (R := R) L
  have : U.IsEquivalence := inferInstanceAs (i.sheafPushforwardContinuous M L K).IsEquivalence
  have : IsGrothendieckAbelian.{0} (Sheaf L M) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall L M
  have : HasSheafify K M := Functor.IsDenseSubsite.hasSheafify_of_isEquivalence L K i
  have : IsGrothendieckAbelian.{0} (Sheaf K M) :=
    IsGrothendieckAbelian.of_equivalence U.asEquivalence.symm
  exact ⟨Functor.IsDenseSubsite.hasSheafify_of_isEquivalence L K i, inferInstance⟩

private theorem sheaf_kan (I : Sheaf K M) :
    I.obj.IsRightKanExtension (𝟙 (i.op ⋙ I.obj) : i.op ⋙ I.obj ⟶ i.op ⋙ I.obj) := by
  have h (P : Jᵒᵖ ⥤ M) : Function.Bijective (Functor.whiskerLeft i.op : (P ⟶ I.obj) → _) :=
    Functor.whiskerLeft_obj_map_bijective_of_isCoverDense K i P I.obj I.property
  refine ⟨⟨IsTerminal.ofUniqueHom (fun G => ?_) ?_⟩⟩
  · let H := (h G.left).surjective G.hom
    exact CostructuredArrow.homMk H.choose ((Category.comp_id _).trans H.choose_spec)
  · intro G f
    apply CostructuredArrow.hom_ext
    apply (h G.left).injective
    exact ((Category.comp_id _).symm.trans (CostructuredArrow.w f)).trans
      ((h G.left).surjective G.hom).choose_spec.symm

variable (G : ModuleCat.{0} R ⥤ B) [PreservesLimitsOfSize.{0,0} G] [G.PreservesInjectiveObjects]
  [HasProducts.{0} B]

private theorem transfer (X : C ⥤ M) (h : Injective X) : Injective (X ⋙ G) := by
  let e := equivSmallModel.{0} C
  let U := (Functor.whiskeringLeft _ _ M).obj e.inverse
  let V := (Functor.whiskeringLeft _ _ B).obj e.inverse
  have : ((Functor.whiskeringRight (SmallModel.{0} C) _ _).obj G).PreservesInjectiveObjects :=
    Masullo.ADIV.CoefficientReduction.whisker_injectives G
  apply V.injective_of_map_injective
  exact ((Functor.whiskeringRight _ _ _).obj G).injective_obj_of_injective
    (U.injective_obj_of_injective h)

/-- Restriction to a dense basis detects maps into sheaves, also after
a change of coefficients preserving small limits and injective objects. -/
public theorem dense_local (I : Sheaf K M) (hI : Injective I) :
    LocalTerm i.op (I.obj ⋙ G) := by
  let L := i.inducedTopology K
  have := small_sheafify (R := R) L
  let U := i.sheafPushforwardContinuous M L K
  have : U.IsEquivalence := inferInstanceAs (i.sheafPushforwardContinuous M L K).IsEquivalence
  constructor
  · intro P
    have : i.op.HasPointwiseRightKanExtension (i.op ⋙ I.obj) := fun _ => inferInstance
    have := sheaf_kan i K I
    let H := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension I.obj
      (L := i.op) (F := i.op ⋙ I.obj) (𝟙 _)
    let b : i.op ⋙ I.obj ⋙ G ⟶ i.op ⋙ I.obj ⋙ G := 𝟙 _
    have h : (Functor.RightExtension.mk (I.obj ⋙ G) (L := i.op) b).IsPointwiseRightKanExtension := by
      intro j
      have : PreservesLimitsOfShape (StructuredArrow j i.op) G :=
        preservesLimitsOfShape_of_equiv (equivSmallModel.{0} _).symm G
      refine IsLimit.ofIsoLimit (isLimitOfPreserves G (H j)) (Cone.ext (Iso.refl _) ?_)
      intro g
      change G.map (I.obj.map g.hom ≫ 𝟙 _) = 𝟙 _ ≫ G.map (I.obj.map g.hom) ≫ 𝟙 _
      rw [Category.comp_id, Category.comp_id, Category.id_comp]
    have : (I.obj ⋙ G).IsRightKanExtension (L := i.op) b := h.isRightKanExtension
    let e := (I.obj ⋙ G).homEquivOfIsRightKanExtension (L := i.op) b P
    exact (show (Functor.whiskerLeft i.op : (P ⟶ I.obj ⋙ G) → _) = e from
      funext fun f => (Category.comp_id _).symm) ▸ e.bijective
  · exact transfer G (i.op ⋙ I.obj)
      ((sheafificationAdjunction L M).map_injective _ (U.injective_obj_of_injective hI))

end Masullo.Complete.UncompletedCrystalline.AffineRestriction
