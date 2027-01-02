module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage

/-!
# Cancellation after a coCartesian arrow

Paper: Complete I.3.5.5.1, pp. 107–108. For a strict Segal base, cancellation holds in the homotopy category for vertical arrows.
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

variable {x y z : X _⦋0⦌}

lemma triangle_ext [Y.IsStrictSegal] {a b : Y _⦋2⦌}
    (h₂ : Y.δ 2 a = Y.δ 2 b) (h₀ : Y.δ 0 a = Y.δ 0 b) : a = b := by
  apply (IsStrictSegal.segal 2).injective
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, spine_arrow, SimplexCategory.mkOfSucc_zero_eq_δ]
    exact h₂
  · change (Y.spine 2 a).arrow 1 = (Y.spine 2 b).arrow 1
    rw [spine_arrow, spine_arrow, SimplexCategory.mkOfSucc_one_eq_δ]
    exact h₀

lemma right_identity_triangle [X.Quasicategory] (f g : Edge x y)
    (h : homMk f = homMk g) : Nonempty (Edge.CompStruct f (.id y) g) := by
  obtain ⟨c⟩ := (homMk_eq_homMk_iff _ _).mp h
  exact ⟨.ofTruncated (Truncated.Edge.HomotopyR.homotopyL
    (f := f.toTruncated) (g := g.toTruncated) c.toTruncated)⟩

lemma vertical_triangle [Y.IsStrictSegal] (p : X ⟶ Y)
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (a : Edge.CompStruct f g h)
    (hg : p.app _ g.edge = Y.σ 0 (p.app _ y)) :
    p.app _ a.simplex = Y.σ 1 (p.app _ f.edge) := by
  apply triangle_ext
  · rw [← δ_naturality_apply, a.d₂]
    exact (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
  · rw [← δ_naturality_apply, a.d₀, hg]
    symm
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).trans ?_
    rw [← δ_naturality_apply, f.tgt_eq]

@[expose] def LiftThree (p : X ⟶ Y) (f : Edge x y) : Prop :=
  let τ := SSet.yonedaEquiv.symm (Y.σ 1 (Y.σ 1 (p.app _ f.edge)))
  ∀ (σ₀ : (Λ[3, 0] : SSet) ⟶ X),
    σ₀.app _ (horn.edge 3 0 0 1 (Fin.zero_le _) (by simp)) = f.edge →
    σ₀ ≫ p = Λ[3, 0].ι ≫ τ →
      ∃ σ : Δ[3] ⟶ X, Λ[3, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ

lemma cancel_vertical [X.Quasicategory] [Y.IsStrictSegal] (p : X ⟶ Y)
    (f : Edge x y) (g h : Edge y z) (hf : LiftThree p f)
    (hg : p.app _ g.edge = Y.σ 0 (p.app _ y))
    (hh : p.app _ h.edge = Y.σ 0 (p.app _ y))
    (he : homMk f ≫ homMk g = homMk f ≫ homMk h) : homMk g = homMk h := by
  let c := f.compStruct g
  let d := f.compStruct h
  obtain ⟨l⟩ := right_identity_triangle (f.comp g) (f.comp h)
    ((homMk_comp_homMk c).symm.trans (he.trans (homMk_comp_homMk d)))
  have mc := vertical_triangle p c hg
  have md := vertical_triangle p d hh
  have ml := vertical_triangle p l (show p.app _ (Edge.id z).edge = _ from
    σ_naturality_apply p 0 z)
  have hc : p.app _ (f.comp g).edge = p.app _ f.edge := by
    rw [← c.d₁, δ_naturality_apply, mc]
    exact δ_comp_σ_self_apply (1 : Fin 2) _
  rw [hc] at ml
  obtain ⟨e, -⟩ := Edge.exists_compStruct_of_exists_lift_horn_three_zero p
    (Y.σ 1 (Y.σ 1 (p.app _ f.edge))) c l d
    ((δ_comp_σ_self_apply (1 : Fin 3) _).trans ml.symm)
    ((δ_comp_σ_succ_apply (1 : Fin 3) _).trans md.symm)
    ((δ_comp_σ_of_gt'_apply (i := (3 : Fin 4)) (j := (1 : Fin 3)) (by decide) _).trans
      ((congrArg (Y.σ 1) (δ_comp_σ_succ_apply (1 : Fin 2) _)).trans mc.symm))
    (fun σ₀ hσ₀ hτ ↦ hf σ₀ hσ₀ hτ)
  simpa only [homMk_id, Category.comp_id] using homMk_comp_homMk e

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
