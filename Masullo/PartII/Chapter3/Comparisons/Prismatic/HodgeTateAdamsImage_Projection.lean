module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateAdamsImage_Adams
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateAdamsImage_Power

/-!
# The projection to the original scheme

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The level-zero morphism from the Adams pullback is integral and universally injective for every scheme.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti Masullo.Foundations.PrismaticSite Prismatic

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  [Fact p.val.Prime] (N : Normalization G)

local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "L" => (Ideal.span {(p.val : C)}) ^ (0 + 1)

open Masullo.Foundations.PrismaticSite.ContinuousForms
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "Y" => adamsOver p N f

/-- The projection of the special fibre of the Adams pullback. -/
@[expose] def adamsProjection : (Y).level 0 ⟶ X :=
  letI := adamsAlgebra p N
  completionProj (completedBP p N) f 0

theorem adamsProjection_cartesian :
    IsPullback (adamsProjection p N f) ((Y).proj 0)
      f (Spec.map (CommRingCat.ofHom (adamsZero p N))) := by
  let := adamsAlgebra p N
  have e : Spec.map (CommRingCat.ofHom (adamsZero p N)) =
      baseMap (completedBP p N) 0 ≫ Spec.map (CommRingCat.ofHom (completedResidue G p)) :=
    Spec.map_comp (CommRingCat.ofHom (completedResidue G p))
      (CommRingCat.ofHom (Ideal.Quotient.mk L))
  rw [e]
  exact completionProj_cartesian (completedBP p N) f 0

theorem adamsProjection_integral : IsIntegralHom (adamsProjection p N f) :=
  MorphismProperty.of_isPullback (adamsProjection_cartesian p N f).flip
    (power_integral (adamsZero p N) p.val (adamsZero_power p N))

theorem adamsProjection_universallyInjective : UniversallyInjective (adamsProjection p N f) :=
  MorphismProperty.of_isPullback (adamsProjection_cartesian p N f).flip
    (power_universallyInjective (adamsZero p N) p.val (adamsZero_p p N) (adamsZero_power p N))

theorem adamsProjection_closedEmbedding : Topology.IsClosedEmbedding (adamsProjection p N f).base := by
  have := adamsProjection_integral p N f
  have := adamsProjection_universallyInjective p N f
  apply Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  exact ⟨(adamsProjection p N f).continuous, (adamsProjection p N f).injective,
    (adamsProjection p N f).isClosedMap⟩

end Masullo.ADIV.PrimeComparison.HodgeTateChart
