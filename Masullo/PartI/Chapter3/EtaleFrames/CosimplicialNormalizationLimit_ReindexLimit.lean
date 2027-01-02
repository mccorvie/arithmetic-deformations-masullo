module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexShape

/-!
# Invariance of limits under a change of equivalent indexing categories

Paper: Complete I.2.1.2.1, pp. 55–56. This lets a limit calculated in a small
model give the cone on every affine étale chart.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


/-- A limit remains a limit on precomposing with an equivalence of the shapes. -/
theorem limit [Quasicategory Y] (f : L ⟶ K) (g : K ⟶ L)
    (hf : Alike (f ≫ g) (𝟙 L)) (hg : Alike (g ≫ f) (𝟙 K))
    (c : join Δ[0] K ⟶ Y) (hc : IsLimitCone c) :
    IsLimitCone (join.map (𝟙 Δ[0]) f ≫ c) := by
  rw [isLimitCone_iff] at hc ⊢
  intro n τ hτ
  let p := join.inl _ _ ≫ τ
  let a : L ⟶ coslice p := coslice.homEquiv.symm ⟨τ, rfl⟩
  have ha : (coslice.homEquiv a).val = τ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hp : join.inl _ _ ≫ c = lastVertex n ≫ p := by
    have e := congrArg (join.inl _ _ ≫ ·) hτ
    rw [join.inl_map_assoc, join.inl_map_assoc, Category.id_comp] at e
    exact e.symm
  let b : K ⟶ coslice (lastVertex n ≫ p) := coslice.homEquiv.symm ⟨c, hp⟩
  have hb : (coslice.homEquiv b).val = c := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have he : a ≫ restrict (lastVertex n) p = f ≫ b := by
    apply coslice.hom_ext
    rw [restrict_val, coslice.homEquiv_comp_coe, hb, ha, hτ]
  have : Mono (lastVertex.{u} n) := stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨d, hd, had⟩ := adjust f g hf hg (lastVertex n) a b he
  obtain ⟨σ, hσ⟩ := hc n (coslice.homEquiv d).val (by rw [← restrict_val, hd, hb])
  rw [← ha]
  refine fill_of_alike ∂Δ[n + 1].ι had (join.map (𝟙 _) f ≫ σ) ?_
  rw [coslice.homEquiv_comp_coe, ← hσ, ← join.map_comp_assoc, ← join.map_comp_assoc,
    Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

end Masullo.Complete.EInfinity.SectionLimit.Reindex
