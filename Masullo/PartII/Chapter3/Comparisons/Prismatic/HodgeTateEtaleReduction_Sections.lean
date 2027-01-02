module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance

/-!
# Lifting a map to an étale target

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The section theorem over a universal homeomorphism applies to the source of the given map.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry

/-- Lift to an étale object with a prescribed base map. -/
theorem etaleLift_unique {V₀ V W Y : Scheme.{u}} (i : V₀ ⟶ V)
    [UniversalHomeomorphism i] (b : V ⟶ Y) (q : W ⟶ Y) [Etale q]
    (f : V₀ ⟶ W) (h : f ≫ q = i ≫ b) :
    ∃! k : V ⟶ W, k ≫ q = b ∧ i ≫ k = f := by
  let u := pullback.lift f i h
  obtain ⟨s,⟨hs,hi⟩,he⟩ := Stacks.Etale.existsUnique_section_of_universalHomeomorphism i
    (pullback.snd q b) u (pullback.lift_snd _ _ _)
  refine ⟨s ≫ pullback.fst q b,⟨?_,?_⟩,?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  · rw [← Category.assoc, hi]
    exact pullback.lift_fst _ _ _
  · rintro k ⟨hk,hf⟩
    let t := pullback.lift k (𝟙 V) (hk.trans (Category.id_comp _).symm)
    have h₁ : i ≫ t = u := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hf, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]
    rw [← he t ⟨pullback.lift_snd _ _ _,h₁⟩]
    exact (pullback.lift_fst _ _ _).symm

end Masullo.ADIV.PrimeComparison.HodgeTateChart
