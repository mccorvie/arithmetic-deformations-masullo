module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Enlarge
public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Substitution

/-! # Reduced comparisons of the completed PD nerves

Complete I.3.4.2.1 and (I.3.4.2.5), pp. 95–97. The comparison arrows
are the original maps of completed diagrams. Their scalar extensions
satisfy the two tests for lifting descent at the first reduction.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Affine ClassicalCech Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame)
open PDPrism PDFrame
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ

section Frame

/-- Cutting down a mixed map by a section and a retraction gives a
mixed map on the retract. This keeps the forward arrow u fixed. -/
private theorem retractPrism {A B : Δ ⥤ CommRingCat.{0}} (u : A ⟶ B) (v : B ⟶ A)
    (s : A ⟶ B) (hs : s ≫ v = 𝟙 A) (h : Contracts (v ≫ u)) : Contracts (u ≫ v) := by
  obtain ⟨m, l, r⟩ := h
  have he (a : Δ) : s.app a ≫ v.app a = 𝟙 _ := NatTrans.congr_app hs a
  refine ⟨Functor.whiskerLeft double s ≫ m ≫ v, ?_, ?_⟩
  · apply NatTrans.ext
    funext a
    have ht := NatTrans.congr_app l a
    change B.map (first.app a) ≫ m.app a = v.app a ≫ u.app a at ht
    change A.map (first.app a) ≫ s.app _ ≫ m.app a ≫ v.app a = u.app a ≫ v.app a
    rw [← Category.assoc, s.naturality, Category.assoc, ← Category.assoc (B.map _), ht]
    change s.app a ≫ (v.app a ≫ u.app a) ≫ v.app a = _
    rw [Category.assoc, ← Category.assoc, he, Category.id_comp]
  · apply NatTrans.ext
    funext a
    have ht := NatTrans.congr_app r a
    change B.map (second.app a) ≫ m.app a = 𝟙 (B.obj a) at ht
    change A.map (second.app a) ≫ s.app _ ≫ m.app a ≫ v.app a = 𝟙 _
    rw [← Category.assoc, s.naturality, Category.assoc, ← Category.assoc (B.map _), ht]
    change s.app a ≫ 𝟙 _ ≫ v.app a = 𝟙 _
    rw [Category.id_comp, he]

private theorem section_evaluation (U : Sm) (V : generatingSets U.obj) :
    sectionMap U V ≫ PDPrism.evaluation U V = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  exact ConcreteCategory.hom_ext _ _ fun x =>
    CategoryTheory.congr_fun (NatTrans.congr_app
      (completedStageSection_evaluation U V (vertex_eq_tensorInclusion U)) a) x

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Evaluation is the reverse map
for the reduction of the given frame comparison. On the list the composite
substitutes the lifted labels. On the frame use the same mixed PD maps
precomposed with a section of evaluation and postcomposed with evaluation. -/
theorem reduced_bc_frame (F : Frame) (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    (bc (red (frameMap F V hV) 1)).IsEquivalence ∧ H012 (red (frameMap F V hV) 1) := by
  let u := (redFrameIso F).inv ≫ red (frameMap F V hV) 1 ≫ (redListIso F.R V).hom
  let v := PDPrism.evaluation F.R V
  have h : Contracts (v ≫ u) := by
    apply contracts_of_same
    intro a
    let f := pdCompletionFunctor.map (stagePD F.R V a.len)
    let g := extension F V a hV
    refine ⟨f ≫ liftPD g, (liftPD_continuous _).comp (liftPD_continuous _),
      fun x => reduced_frame F V a hV (f x), ?_⟩
    intro j i
    have he : f (variableAt F.R V j i) =
        toPDCompletion _ (vertex F.R j (V.val.equivFin.symm i).val) :=
      (pdCompletion_map_of _ _).trans (congrArg (toPDCompletion _) (stagePD_variable F.R V j i))
    have hv : liftPD g (f (variableAt F.R V j i)) =
        PDFrame.copy F V a hV j (V.val.equivFin.symm i).val :=
      (congrArg (liftPD g) he).trans ((liftPD_apply_of g _).trans (extension_vertex F V a hV j _))
    change liftPD g (f _) - _ ∈ _
    rw [hv]
    exact copy_label F V a hV j i
  exact comparison_iso _ (redFrameIso F) (redListIso F.R V) v
    (retractPrism u v (sectionMap F.R V) (section_evaluation F.R V) h) h

end Frame

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. The two changes of
presentation. Enlargement makes no choice of a frame on the affine. -/
inductive ComparisonArrow where
  | frame (F : Frame) (V : generatingSets F.R.obj) (hV : HasCoords F V)
  | enlarge (U : Sm) (V W : generatingSets U.obj) (hVW : V ≤ W)

namespace ComparisonArrow

/-- The given completed source diagram. -/
@[expose] def source : ComparisonArrow → Δ ⥤ CommAlgCat.{0} S
  | .frame F _ _ => DXalg F
  | .enlarge U V _ _ => DV U V

/-- The target diagram uses the new generating list. -/
@[expose] def target : ComparisonArrow → Δ ⥤ CommAlgCat.{0} S
  | .frame F V _ => DV F.R V
  | .enlarge U _ W _ => DV U W

/-- The natural transformation before reduction, with the prescribed
étale lifts and polynomial substitution in the frame case. -/
@[expose] def map : (u : ComparisonArrow) → u.source ⟶ u.target
  | .frame F V hV => frameMap F V hV
  | .enlarge U _ _ hVW => enlargeMap U hVW

end ComparisonArrow

/-- Paper: Complete Theorem I.3.4.2.1 and (I.3.4.2.5), pp. 95–97.
Reduction of either comparison induces an equivalence on stratifications,
and scalar extension itself induces the isomorphisms on Hom cohomology
in degrees zero, one and two. -/
theorem reduced_bc (u : ComparisonArrow) :
    (bc (red u.map 1)).IsEquivalence ∧ H012 (red u.map 1) := by
  cases u with
  | frame F V hV => exact reduced_bc_frame F V hV
  | enlarge U V W hVW => exact reduced_bc_enlarge U hVW

end Masullo.Complete.Crystals
