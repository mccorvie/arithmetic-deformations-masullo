module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompleteChart
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Henselian.Basic
import TauCeti.RingTheory.Huber.Henselian.Independence
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# The original plus ring of a complete Huber pair
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

universe u
open TauCeti TauCeti.Huber

variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsHuberRing R]
variable (p : ℕ) (P : Huber.Pair R)

/-- A complete Huber ring makes its open plus ring p-henselian even
when the plus ring is unbounded or p-adically nonseparated. -/
theorem plus_henselian [CompleteSpace R] [T0Space R] (hp : IsPseudoUniformizer (p : R)) :
    HenselianPair P.plus (Ideal.span {(p : P.plus)}) := by
  have ht : IsTopologicallyNilpotent ((p : P.plus) : R) := by
    simpa only [Subring.coe_natCast] using hp.isTopologicallyNilpotent
  have := henselianRing_span_singleton_of_isOpen_subring P.isRingOfIntegralElements.isOpen
    P.isRingOfIntegralElements.le_powerBoundedSubring (p : P.plus) ht
  exact henselianPair_of_henselianRing _ _

omit [IsUniformAddGroup R] in
theorem plus_away (hp : IsPseudoUniformizer (p : R)) :
    IsLocalization.Away (p : P.plus) R := by
  apply P.plus.isLocalizationAway_of_isOpen P.isRingOfIntegralElements.isOpen
  · simpa only [Subring.coe_natCast] using hp.isTopologicallyNilpotent
  · simpa only [Subring.coe_natCast] using hp.isUnit

omit [IsUniformAddGroup R] in
theorem plus_regular (hp : IsPseudoUniformizer (p : R)) :
    IsRegular (p : P.plus) := by
  have := plus_away p P hp
  apply (IsLocalization.Away.injective_iff_isRegular (S := R) (p : P.plus)).mp
  exact Subtype.val_injective

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
