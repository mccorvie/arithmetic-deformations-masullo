module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityAdmissible
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Charts
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Affinoids
import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower

/-!
# The perfectoid circle as an object of the pro-étale site

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5.1. The object `U∞ = circleCover c` is the limit
of the Kummer tower of the circle, whose stages are affinoid with finite étale surjective transition
maps.

* `circleCover_quasiCompact`: `U∞` is a quasi-compact object of the pro-étale site.
* `torus_perfectoidPlus`: the integral torus `B∞⁺` is a perfectoid model in the sense of
  `PerfectoidPlus`.
* `circleCover_admissible`: `U∞` is affinoid perfectoid in the sense of `AdmissibleAffinoidPerfectoid`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
open KummerCircle AnalyticASRoot ArtinSchreier
open scoped NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Dc" => fibreTest c circleRing

section Torus

private theorem torus_regular (d : ℕ) :
    (q : Torus(q, O, lattice q d)) ∈ (Torus(q, O, lattice q d))⁰ := regular _ (prime_norm c).1

/-- Paper: BMS §9 and §5.1; BS Theorem 17.2. The integral perfectoid torus is a perfectoid model: it is
integral perfectoid, `p`-adically complete and `p`-torsion free, it is integrally closed in its
localization at `p`, and this localization is a perfectoid Tate ring. -/
theorem torus_perfectoidPlus (d : ℕ) : PerfectoidPlus q Torus(q, O, lattice q d) := by
  refine ⟨cycloPerfectoid c d, complete q _, torus_regular c d, ?_, cycloTate c d⟩
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · have h := (GenericRing.pair q Torus(q, O, lattice q d)).isRingOfIntegralElements.le_powerBoundedSubring hx
    rwa [(cycloGauss c d (lattice q d)).2.1] at h
  · rintro _ ⟨x, rfl⟩
    exact GenericRing.map_mem q _ x

end Torus

section Circle
variable [PeriodPair c]

private theorem circleCover_charts : circleCover c ∈
    charts (analyticData (Test.space Dc) (test_noetherian Dc)) (affinoids (Test.space Dc)) :=
  ⟨ℕᵒᵖ, inferInstance, inferInstance, towerStages (circleTower c).spaces,
    fun r ↦ (circleTower c).spaces_transition r, fun i ↦ (circleTower c).spaces_affinoid i.unop⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. **The perfectoid circle `U∞` is a quasi-compact object of
the pro-étale site.** -/
theorem circleCover_quasiCompact :
    (ProEtale.analyticTopology (Test.space Dc) (test_noetherian Dc)).IsQuasiCompactObject
      (circleCover c) :=
  chart_qc _ (analyticGeometry _ (test_noetherian Dc)) (analytic_charts _ (test_noetherian Dc))
    (circleCover_charts c)

/-- The power-bounded elements of `B∞` are the integral torus. -/
private theorem torus_to_plus : Nonempty ((circlePair c).plus ≃+* Torus(q, O, lattice q 1)) := by
  have hi : Function.Injective (algebraMap Torus(q, O, lattice q 1) (TorusRing c 1)) :=
    IsLocalization.injective (M := Submonoid.powers (q : Torus(q, O, lattice q 1)))
      (GenericRing q Torus(q, O, lattice q 1)) (Submonoid.powers_le.mpr (torus_regular c 1))
  let f : Torus(q, O, lattice q 1) →+* (circlePair c).plus :=
    (algebraMap Torus(q, O, lattice q 1) (TorusRing c 1)).codRestrict (circlePair c).plus fun x ↦ by
      rw [circlePair, Pair.powerBounded_plus]
      exact (TorusRing.mem_powerBounded_iff c 1 _).mpr ⟨x, rfl⟩
  refine ⟨(RingEquiv.ofBijective f ⟨fun x y h ↦ hi (congrArg Subtype.val h), ?_⟩).symm⟩
  rintro ⟨y, hy⟩
  have hy' := hy
  rw [circlePair, Pair.powerBounded_plus] at hy'
  obtain ⟨x, hx⟩ := (TorusRing.mem_powerBounded_iff c 1 y).mp hy'
  exact ⟨x, Subtype.ext hx⟩

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5.1. **The perfectoid circle is affinoid
perfectoid.** The Kummer tower is a presentation of `U∞` by affinoids with finite étale surjective
transition maps, and the completed integral functions on `U∞` are the integral torus. -/
theorem circleCover_admissible :
    AdmissibleAffinoidPerfectoid (test_noetherian Dc) q (circleCover c) := by
  refine ⟨⟨ℕᵒᵖ, inferInstance, inferInstance, towerStages (circleTower c).spaces,
    fun r ↦ (circleTower c).spaces_transition r, fun i ↦ ?_⟩, ?_⟩
  · obtain ⟨A, -, h⟩ := (circleTower c).spaces_affinoid i.unop
    exact ⟨A, h⟩
  · obtain ⟨e⟩ := torus_to_plus c
    exact ⟨CommRingCat.of Torus(q, O, lattice q 1),
      ⟨((circleBridge c).trans e).toCommRingCatIso⟩, torus_perfectoidPlus c 1⟩

end Circle
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
