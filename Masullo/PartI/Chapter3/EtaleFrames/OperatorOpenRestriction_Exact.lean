module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsModel_Inversion
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactnessFlat

/-!
# Exact extension by zero for an open inclusion

Paper: Complete I.3.5.3.1, pp. 102–103. For an object with an arrow to the image the counit is an isomorphism. This makes the comma categories cofiltered or empty.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck


variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {L : B ⥤ C} {U : C ⥤ B}

/-- The image of an open subsite contains every object mapping to it. -/
@[expose] def Supported (a : L ⊣ U) : Prop :=
  ∀ {Y : B} {X : C}, (X ⟶ L.obj Y) → IsIso (a.counit.app X)

private theorem comma [L.Full] [L.Faithful] (a : L ⊣ U)
    (h : Supported a) (X : C) : IsCofilteredOrEmpty (StructuredArrow X L) := by
  have leg (Y : StructuredArrow X L) :
      ∃ (W : StructuredArrow X L), IsIso W.hom ∧ Nonempty (W ⟶ Y) := by
    have := h Y.hom
    refine ⟨StructuredArrow.mk (inv (a.counit.app X)), inferInstanceAs
      (IsIso (inv (a.counit.app X))), ⟨StructuredArrow.homMk
        (L.preimage (a.counit.app X ≫ Y.hom)) ?_⟩⟩
    rw [L.map_preimage]
    exact IsIso.inv_hom_id_assoc _ _
  constructor
  · intro Y Z
    obtain ⟨W, hw, ⟨f⟩⟩ := leg Y
    refine ⟨W, f, StructuredArrow.homMk (L.preimage (inv W.hom ≫ Z.hom)) ?_, trivial⟩
    rw [L.map_preimage, IsIso.hom_inv_id_assoc]
  · intro Y Z f g
    obtain ⟨W, hw, ⟨k⟩⟩ := leg Y
    refine ⟨W, k, StructuredArrow.hom_ext _ _ ?_⟩
    apply L.map_injective
    rw [← cancel_epi W.hom, StructuredArrow.w, StructuredArrow.w]

theorem lanExact (A : Type 1) [CommRing A] [L.Full] [L.Faithful]
    (a : L ⊣ U) (h : Supported a) :
    PreservesFiniteLimits (L.op.lan : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ Cᵒᵖ ⥤ ModuleCat.{1} A) := by
  let : ∀ X, IsCofilteredOrEmpty (StructuredArrow X L) := comma a h
  let V := forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}
  let R₁ := (Functor.whiskeringRight Bᵒᵖ _ _).obj V
  let R₂ := (Functor.whiskeringRight Cᵒᵖ _ _).obj V
  let : V.PreservesPointwiseLeftKanExtensions L.op := fun _ => by infer_instance
  let : PreservesFiniteLimits (L.op.lan : (Bᵒᵖ ⥤ AddCommGrpCat.{1}) ⥤ Cᵒᵖ ⥤ _) :=
    Stacks.Sites.LowerShriek.preservesFiniteLimits_lan_ab_of_cofilteredOrEmpty.{1} L
  let : PreservesFiniteLimits (R₁ ⋙ L.op.lan) := comp_preservesFiniteLimits _ _
  let : PreservesFiniteLimits ((L.op.lan :
      (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ Cᵒᵖ ⥤ ModuleCat.{1} A) ⋙ R₂) :=
    preservesFiniteLimits_of_natIso (Functor.lanCompIsoOfPreserves V L.op).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ R₂

theorem extensionExact (K : GrothendieckTopology B) (J : GrothendieckTopology C)
    (A : Type 1) [CommRing A] [L.Full] [L.Faithful] [L.IsContinuous K J]
    (a : L ⊣ U) (h : Supported a) :
    PreservesFiniteLimits (L.sheafPullback (ModuleCat.{1} A) K J) := by
  have := lanExact A a h
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
