module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Prism

/-!
# The interval as q-divided-power pair

Paper: Complete I.3.5.3.1, p. 102. The two projections and the diagonal are maps of bounded
prisms. The ideal is the common preimage of the given q-divided-power ideal.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

private theorem qideal_transport (p : ℕ) {q : R} {S : Type} [CommRing S]
    (f : R →+* S) (M : Ideal S)
    (h : IsDerivedComplete (Ideal.span {f (p : R), f (qInteger q p)}) M) :
    IsDerivedComplete (Ideal.span {(p : S), qInteger (f q) p}) M := by
  rwa [map_natCast, map_qInteger] at h

private theorem qregular {q : R} (ht : IsRegular (q - 1)) :
    IsRegular (algebraMap R (pairs (q - 1)) q - 1) := by
  have h := regular (q - 1) ht
  rwa [map_sub, map_one] at h

variable {p : ℕ} [Fact p.Prime] {P : BP.{0} p}
  {q : P.obj.carrier} {J : Ideal P.obj.carrier}
local notation "A" => P.obj.carrier
local notation "E" => pairs (q - 1)
local notation "ι" => algebraMap A E
local notation "d₀" => qInteger q p

open CategoryTheory

theorem pair (s : IsQPD P q J) (ht : IsRegular (q - 1)) :
    IsQPD (bp s ht) (ι q) (ideal (q - 1) J) where
  delta_q := by
    change (deltaStructure s.delta_q s.pRegular).delta (ι q) = 0
    rw [diagonal_delta s.delta_q s.pRegular, s.delta_q, map_zero]
  sub_one := s.sub_one
  prismIdeal := by
    change Ideal.span {ι d₀} = Ideal.span {qInteger (ι q) p}
    rw [map_qInteger]
  regular := regular_qInteger s.regular
  ringComplete := by
    change IsDerivedComplete (Ideal.span {(p : E), qInteger (ι q) p}) E
    rw [← map_qInteger]
    simpa only [map_natCast] using ring_complete (q - 1) ht s.ringComplete
  idealComplete := qideal_transport p ι (ideal (q - 1) J)
    (ideal_complete (q - 1) ht s.ringComplete s.idealComplete)
  frobenius := frobenius_le s.delta_q s.pRegular s.frobenius
  gamma_mem := gamma_stable s.delta_q s.pRegular s.regular s.frobenius s.gamma_mem
  pRegular := by
    change IsLeftRegular (p : E ⧸ Ideal.span {ι q - 1})
    rw [← map_one ι, ← map_sub]
    exact p_regular (q - 1) ht s.pRegular
  tor := finiteCompleteTor_regular (qregular ht) _

@[expose] def diagonal (s : IsQPD P q J) (ht : IsRegular (q - 1)) : P ⟶ bp s ht :=
  ObjectProperty.homMk
    (show Prism.Hom P.obj.prism (bp s ht).obj.prism from
      ⟨ι, diagonal_isDeltaMap s, (diagonal_ideal s).le⟩)

@[expose] def first (s : IsQPD P q J) (ht : IsRegular (q - 1)) : bp s ht ⟶ P :=
  ObjectProperty.homMk
    (show Prism.Hom (bp s ht).obj.prism P.obj.prism from
      ⟨(left _).toRingHom, ⟨left_delta s.delta_q s.pRegular⟩, by
        change (Ideal.span {ι d₀}).map (left (q - 1)).toRingHom ≤ P.obj.prism.ideal
        rw [Ideal.map_span, Set.image_singleton, s.prismIdeal]
        exact le_rfl⟩)

@[expose] def last (s : IsQPD P q J) (ht : IsRegular (q - 1)) : bp s ht ⟶ P :=
  ObjectProperty.homMk
    (show Prism.Hom (bp s ht).obj.prism P.obj.prism from
      ⟨(right _).toRingHom, ⟨right_delta s.delta_q s.pRegular⟩, by
        change (Ideal.span {ι d₀}).map (right (q - 1)).toRingHom ≤ P.obj.prism.ideal
        rw [Ideal.map_span, Set.image_singleton, s.prismIdeal]
        exact le_rfl⟩)

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
