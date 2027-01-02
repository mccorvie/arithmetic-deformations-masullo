module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateAdamsImage_Projection

/-!
# Extending an open subset along an integral injection

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The topological embedding is enough. The ring map inducing it need not be surjective.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry

theorem lift_open {D T : Scheme.{u}} (q : T ⟶ D)
    [IsIntegralHom q] [UniversallyInjective q] (U : T.Opens) :
    ∃ O : D.Opens, q ⁻¹ᵁ O = U := by
  have hq : Topology.IsClosedEmbedding q.base := by
    apply Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    exact ⟨q.continuous,q.injective,q.isClosedMap⟩
  obtain ⟨L,hL,he⟩ := hq.isInducing.isOpen_iff.mp U.is_open'
  exact ⟨⟨L,hL⟩,by ext x; exact Set.ext_iff.mp he x⟩

/-- Represent an open immersion as a pullback of an open on the ambient scheme. -/
theorem extend_open {D T S : Scheme.{u}} (q : T ⟶ D) [IsIntegralHom q]
    [UniversallyInjective q] (j : S ⟶ T) [IsOpenImmersion j] :
    ∃ (O : D.Opens) (b : S ⟶ (O : Scheme)), IsPullback b j O.ι q := by
  obtain ⟨O,hO⟩ := lift_open q j.opensRange
  have hr : Set.range j = Set.range (pullback.snd O.ι q) := by
    rw [IsOpenImmersion.range_pullbackSnd]
    rw [Scheme.Opens.opensRange_ι, hO]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq j (pullback.snd O.ι q) hr
  have he : e.hom ≫ pullback.snd O.ι q = j :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨O,e.hom ≫ pullback.fst _ _,IsPullback.of_iso_pullback ⟨?_⟩ e rfl he⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, he]
end Masullo.ADIV.PrimeComparison.HodgeTateChart
