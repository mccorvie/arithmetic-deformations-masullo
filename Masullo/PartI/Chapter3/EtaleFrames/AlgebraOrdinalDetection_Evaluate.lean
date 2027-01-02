module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Whisker

/-!
# Evaluation of precomposition

Paper: Complete I.3.5.5.1, pp. 107–108. The edge at the chosen functor is its image of the homotopy.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)


variable {f g : K ⟶ X} (t : SSet.Homotopy f g) (p : X ⟶ Y)

private theorem evaluate_pair :
    (X ◁ (SSet.const ((ihomObj₀Equiv X Y).symm p) : Δ[1] ⟶ _)) ≫ (ihom.ev X).app Y =
      fst X Δ[1] ≫ p := by
  rw [← uncurry_eq, const_ihomObj₀Equiv_symm, uncurry_curry]

theorem whisker_vertex :
    lift (SSet.const ((ihomObj₀Equiv X Y).symm p)) (𝟙 Δ[1]) ≫ whiskerMap Y t =
      curry (t.h ≫ p) := by
  unfold whiskerMap
  rw [← curry_natural_left, ← Category.assoc]
  have h : (K ◁ lift (SSet.const ((ihomObj₀Equiv X Y).symm p)) (𝟙 Δ[1])) ≫
      lift ((K ◁ snd _ _) ≫ t.h) (snd _ _ ≫ fst _ _) =
        lift t.h (snd _ _) ≫ X ◁ (SSet.const ((ihomObj₀Equiv X Y).symm p) : Δ[1] ⟶ _) := by
    ext : 1 <;> simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [h, Category.assoc, evaluate_pair, lift_fst_assoc]

theorem pre_equivalence [Y.Quasicategory] {I A : Type 1} [Category.{0} I] [Category.{0} A]
    (u : nerve A ⟶ Y) {F G : I ⥤ A} (a : F ⟶ G)
    (h : ∀ c, ((nerve.edgeMk (a.app c)).map u).IsEquivalence) :
    (((ihomEdgeEquiv _ _).symm (whiskerHomotopy Y a.nerveHomotopy)).map
      (evalAt ((ihomObj₀Equiv _ _).symm u) _)).IsEquivalence := by
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x ↦ ?_
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective x
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (h c)
  rw [Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge]
  change (evalAt _ _).app _ (SSet.yonedaEquiv
    (lift (SSet.const _) (𝟙 Δ[1]) ≫ whiskerMap Y a.nerveHomotopy)) = _
  rw [whisker_vertex, ← SSet.yonedaEquiv_comp]
  erw [curry_evalAt, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id (X := nerve I) (nerveEquiv.symm c),
    NatTrans.comp_app_apply, NatTrans.nerveHomotopy_h_app_verticalEdge a c]
  rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
