module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_RationalLifting
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Pair

/-!
# The actual completed rational localization is a rational leg
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum Huber.PairOfDefinition

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- The completed rational pair in TauCeti satisfies the point and
extension tests, for all continuous valuations of all ranks. -/
theorem rational_leg (D : PairOfDefinition A) (S : Huber.Pair A)
    (h : D.ringOfDefinition ≤ S.plus) (t : Finset A) (s : A)
    (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away s B]
    (hd : HasDenominatorPower D t s B) :
    let := locUniformSpace D t s B hd
    let := isUniformAddGroup_locUniformSpace D t s B hd
    let := isTopologicalRing_locUniformSpace D t s B hd
    let := isHuberRing_completion_locTopology D t s B hd
    RationalLeg (toCompletionLocHom D S h t s B hd) := by
  let := locUniformSpace D t s B hd
  let := isUniformAddGroup_locUniformSpace D t s B hd
  let := isTopologicalRing_locUniformSpace D t s B hd
  let := isHuberRing_completion_locTopology D t s B hd
  refine ⟨t, s, ?_, ?_⟩
  · intro w
    have hw : w.val ∈ spa (completedPlusSubring D S.plus t s B hd) := by
      simpa only [rationalLocalizationPair_plus] using w.property
    simpa only [Huber.Pair.Hom.spaComap_val, toRingHom_toCompletionLocHom,
      ← spaComapLoc_val D S.plus t s B hd ⟨w.val, hw⟩] using
      spaComapLoc_mem_rationalSubset D S.plus t s B hd ⟨w.val, hw⟩
  · intro C _ _ _ _ _ _ _ E d hf
    exact existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset D S h t s B hd d hf

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
