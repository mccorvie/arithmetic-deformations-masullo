module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeLocal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentFactor
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentDensity

/-!
# Universal properties of the three primitive Laurent charts

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5.
The numerator s² on the overlap recovers s after cancellation of the
unit denominator. All targets are allowed to be trivial.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber Perfectoid SharpResidue UniformSpace Ordinary
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {B : MixedPair.{0} p} [IsTateRing (uniformTilt p B.carrier)]
  (b : Base B) (P : PairOfDefinition (uniformTilt p B.carrier))
  (s : uniformTilt p B.carrier) (S : Type) [CommRing S] [Algebra (uniformTilt p B.carrier) S]

local notation "A" => uniformTilt p B.carrier
local notation "Q" => B.pair.tilt (p := p)
local notation "σ" => uniformTilt.coeff p B.carrier 0
local notation "Tl" => (Singleton.singleton s : Finset (A))
local notation "Tr" => ({1} : Finset (A))
local notation "To" => ({1, s * s} : Finset (A))

private theorem unit_inverse {D : Type} [CommRing D] {x : D} {V : Subring D}
    (h : ∃ t ∈ V, x * t = 1) : IsUnit x ∧ Ring.inverse x ∈ V := by
  obtain ⟨t, ht, he⟩ := h
  have hu := IsUnit.of_mul_eq_one t he
  exact ⟨hu, by rwa [hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans he.symm)]⟩

/-- Mixed Laurent localization on the left chart. -/
theorem specLeft [IsLocalization.Away (1 : A) S]
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower Tl 1 S) :
    letI := P.locUniformSpace Tl 1 S d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 S d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 S d
    letI := P.perfectRing_completion_locTopology Tl 1 S d (tiltZero B)
    let f := toLocal P Q Tl 1 S hI d
    MixedLocalization (B := B) (D := (b.chart f).mixed) (b.structureMap f) .left (σ s) := by
  let _ := P.locUniformSpace Tl 1 S d
  have := P.isUniformAddGroup_locUniformSpace Tl 1 S d
  have := P.isTopologicalRing_locUniformSpace Tl 1 S d
  have := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 S d
  have := P.perfectRing_completion_locTopology Tl 1 S d (tiltZero B)
  intro f
  constructor
  · obtain ⟨_, y, he⟩ := sharpFractions b P hI Tl 1 S d s (Finset.mem_singleton_self _)
    rw [map_one, map_one, one_mul] at he
    exact (show (b.structureMap f).toRingHom (σ s) ∈ (b.chart f).mixed.pair.plus by
      rw [he]
      exact y.property)
  · exact fun _ u h ↦ toLocalFactorLeft b P s S hI d u h
  · have gen := toLocalClosedSubring_eq_top b P Tl 1 S hI d
    intro H hc hB _
    apply gen H hc hB
    rw [map_one, map_one, Ring.inverse_one]
    exact H.one_mem

/-- Mixed Laurent localization on the right chart. -/
theorem specRight [IsLocalization.Away s S]
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower Tr s S) :
    letI := P.locUniformSpace Tr s S d
    letI := P.isUniformAddGroup_locUniformSpace Tr s S d
    letI := P.isTopologicalRing_locUniformSpace Tr s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tr s S d
    letI := P.perfectRing_completion_locTopology Tr s S d (tiltZero B)
    let f := toLocal P Q Tr s S hI d
    MixedLocalization (B := B) (D := (b.chart f).mixed) (b.structureMap f) .right (σ s) := by
  let _ := P.locUniformSpace Tr s S d
  have := P.isUniformAddGroup_locUniformSpace Tr s S d
  have := P.isTopologicalRing_locUniformSpace Tr s S d
  have := P.isTateRing_completion_locTopology_of_isTateRing Tr s S d
  have := P.perfectRing_completion_locTopology Tr s S d (tiltZero B)
  intro f
  constructor
  · obtain ⟨_, y, he⟩ := sharpFractions b P hI Tr s S d 1 (Finset.mem_singleton_self _)
    rw [map_one, map_one] at he
    exact ⟨_, y.property, he.symm⟩
  · intro E u h
    obtain ⟨hu, hi⟩ := unit_inverse h
    exact toLocalFactorRight b P s S hI d u hu hi
  · exact toLocalClosedSubring_eq_top b P Tr s S hI d

/-- Mixed Laurent localization on the overlap. -/
theorem specOverlap [IsLocalization.Away s S]
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ (Q).plus)
    (d : P.HasDenominatorPower To s S) :
    letI := P.locUniformSpace To s S d
    letI := P.isUniformAddGroup_locUniformSpace To s S d
    letI := P.isTopologicalRing_locUniformSpace To s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing To s S d
    letI := P.perfectRing_completion_locTopology To s S d (tiltZero B)
    let f := toLocal P Q To s S hI d
    MixedLocalization (B := B) (D := (b.chart f).mixed) (b.structureMap f) .meet (σ s) := by
  let _ := P.locUniformSpace To s S d
  have := P.isUniformAddGroup_locUniformSpace To s S d
  have := P.isTopologicalRing_locUniformSpace To s S d
  have := P.isTateRing_completion_locTopology_of_isTateRing To s S d
  have := P.perfectRing_completion_locTopology To s S d (tiltZero B)
  intro f
  constructor
  · obtain ⟨hu, y, he⟩ := sharpFractions b P hI To s S d 1 (by simp)
    obtain ⟨_, z, hz⟩ := sharpFractions b P hI To s S d (s * s) (by simp)
    rw [map_one, map_one] at he
    rw [map_mul, map_mul] at hz
    refine ⟨?_, _, y.property, he.symm⟩
    rw [hu.mul_left_cancel hz]
    exact z.property
  · intro E u h
    obtain ⟨hu, hi⟩ := unit_inverse h.2
    exact toLocalFactorOverlap b P s S hI d u hu h.1 hi
  · exact toLocalClosedSubring_eq_top b P To s S hI d

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
