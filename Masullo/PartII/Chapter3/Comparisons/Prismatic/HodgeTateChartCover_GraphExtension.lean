module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Open
import StacksFrontier.AlgebraicGeometry.Etale.UnramifiedTopological.Sections

/-!
# The open graph over the special fibre

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. A map to an étale scheme along an integral universally injective morphism comes from an étale neighbourhood whose pullback is the whole source.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry

/-- An étale object with a section after base change can be shrunk
to an open with precisely that section as its base change. -/
theorem extend_section {D T U : Scheme.{u}} (d : D ⟶ U) [Etale d] (q : T ⟶ U)
    [IsIntegralHom q] [UniversallyInjective q] (s : T ⟶ D) (hs : s ≫ d = q) :
    ∃ (O : D.Opens) (b : T ⟶ (O : Scheme)), b ≫ O.ι = s ∧
      IsPullback b (𝟙 T) (O.ι ≫ d) q := by
  let j := pullback.lift s (𝟙 T) (hs.trans (Category.id_comp q).symm)
  have hj : j ≫ pullback.snd d q = 𝟙 T := pullback.lift_snd _ _ _
  have : IsOpenImmersion j := Unramified.section_isOpenImmersion _ j hj
  have : UniversallyInjective (pullback.fst d q) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback d q).flip
      (show UniversallyInjective q by infer_instance)
  obtain ⟨O,b,hb⟩ := extend_open (pullback.fst d q) j
  refine ⟨O,b,hb.w.trans (pullback.lift_fst _ _ _),?_⟩
  have H := hb.paste_vert (IsPullback.of_hasPullback d q)
  rw [hj] at H
  exact H

/-- The graph construction for two étale objects over the ambient base. -/
theorem extend_graph {X T U V : Scheme.{u}} (f : U ⟶ X) (g : V ⟶ X)
    [Etale f] [Etale g] (q : T ⟶ U) [IsIntegralHom q] [UniversallyInjective q]
    (t : T ⟶ V) (ht : q ≫ f = t ≫ g) :
    ∃ (L : Scheme.{u}) (l : L ⟶ U) (r : L ⟶ V) (b : T ⟶ L),
      Etale (l ≫ f) ∧ l ≫ f = r ≫ g ∧ b ≫ r = t ∧ IsPullback b (𝟙 T) l q := by
  obtain ⟨O,b,hb,hpb⟩ := extend_section (pullback.fst f g) q
    (pullback.lift q t ht) (pullback.lift_fst _ _ _)
  refine ⟨O,O.ι ≫ pullback.fst f g,O.ι ≫ pullback.snd f g,b,inferInstance,?_,?_,hpb⟩
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · rw [← Category.assoc, hb, pullback.lift_snd]
end Masullo.ADIV.PrimeComparison.HodgeTateChart
