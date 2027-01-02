module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTransport_Families

/-!
# Faithfulness on each fibre

Paper: Complete I.3.5.5.1, pp. 107–108. A homotopy whose edges lie in one fibre lies in that fibre when the base is strict Segal.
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

variable {W : SSet.{1}} {x y : W _⦋0⦌}

lemma vertical_over (i : W ⟶ X) (p : X ⟶ Y) (t : Y _⦋0⦌)
    (hi : i ≫ p = SSet.const t) (g : Edge x y) :
    p.app _ (g.map i).edge = Y.σ 0 (p.app _ (i.app _ x)) := by
  rw [Edge.map_edge, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hi,
    const_app_one]
  simp

lemma mapped_simplex_injective (i : W ⟶ X) [Mono i] {n : ℕ}
    {a b : W _⦋n⦌} (h : i.app _ a = i.app _ b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply (cancel_mono i).mp
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]

@[expose] def LiftsFaces (i : W ⟶ X) (p : X ⟶ Y) (t : Y _⦋0⦌) : Prop :=
  ∀ a : Δ[2] ⟶ X, a ≫ p = SSet.const t → ∃ b : Δ[2] ⟶ W, b ≫ i = a

theorem vertical_faithful [X.Quasicategory] [Y.IsStrictSegal]
    (i : W ⟶ X) [Mono i] (p : X ⟶ Y) (t : Y _⦋0⦌)
    (hi : i ≫ p = SSet.const t) (hl : LiftsFaces i p t)
    (g h : Edge x y) (e : homMk (g.map i) = homMk (h.map i)) :
    homMk g = homMk h := by
  obtain ⟨c⟩ := right_identity_triangle _ _ e
  let a := (Edge.CompStruct.compId g).map i
  have hc : p.app _ c.simplex = p.app _ a.simplex := by
    apply triangle_ext
    · rw [← δ_naturality_apply, ← δ_naturality_apply, c.d₂, a.d₂]
    · rw [← δ_naturality_apply, ← δ_naturality_apply, c.d₀, a.d₀, Edge.map_id]
  have hh : SSet.yonedaEquiv.symm c.simplex ≫ p = SSet.const t := by
    rw [SSet.yonedaEquiv_symm_comp, hc, Edge.CompStruct.map_simplex,
      ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hi, comp_const]
  obtain ⟨b, hb⟩ := hl _ hh
  have bh : i.app _ (SSet.yonedaEquiv b) = c.simplex := by
    rw [← SSet.yonedaEquiv_comp, hb, Equiv.apply_symm_apply]
  have d : Edge.CompStruct g (Edge.id y) h := by
    refine Edge.CompStruct.mk (SSet.yonedaEquiv b) (mapped_simplex_injective i ?_)
      (mapped_simplex_injective i ?_) (mapped_simplex_injective i ?_)
    · rw [δ_naturality_apply, bh, c.d₂, Edge.map_edge]
    · rw [δ_naturality_apply, bh, c.d₀, ← Edge.map_id, Edge.map_edge]
    · rw [δ_naturality_apply, bh, c.d₁, Edge.map_edge]
  simpa only [homMk_id, Category.comp_id] using homMk_comp_homMk d

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
