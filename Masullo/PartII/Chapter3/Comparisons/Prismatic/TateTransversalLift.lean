module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
public import TauCeti.RingTheory.DeltaRing.PowerSeries
public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Orientation
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot

/-!
# A transversal prism over the completed coefficient ring

Complete, Theorem II.3.8.1.2, p. 207. For the Breuil–Kisin line we construct
an oriented transversal prism mapping to the bounded prism on B. In B⟦X⟧
we use the Frobenius lift with δ(X) = 0. Evaluation at zero carries X + d
to the chosen generator d. Evaluation at -d identifies the quotient by X + d
with B, so only B itself needs to be p-torsion-free.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTransversalLift

open TauCeti PrimeComparison PrimeComparison.Prismatic CompletedSupplements
open scoped PowerSeries

universe u

section Series

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]

/-- An oriented transversal lift by power series, including the evaluation
map of prisms and the identification of the source residue ring. -/
structure Cover (P : Prism p B) (d : B) where
  target : P.Orientation
  target_gen : target.gen = d
  regular : IsRegular (p : B)
  noetherian : IsNoetherianRing B⟦X⟧
  [delta : DeltaRing p B⟦X⟧]
  delta_eq : delta = DeltaRing.powerSeries p B regular
  source : Prism p B⟦X⟧
  orientation : source.Orientation
  gen_eq : orientation.gen = PowerSeries.X + PowerSeries.C d
  residue : (B⟦X⟧ ⧸ source.ideal) ≃ₐ[B] B
  transversal : source.IsTransversal
  hom : Prism.Hom source P
  evaluation : hom.toRingHom = PowerSeries.constantCoeff
  map_gen : hom orientation.gen = d

variable {P : Prism p B}

/-- The lifted variable has rank one in the sense that its δ vanishes. -/
theorem Cover.delta_X {d : B} (L : Cover P d) : L.delta.delta PowerSeries.X = 0 := by
  rw [L.delta_eq]
  exact DeltaRing.delta_X_powerSeries L.regular

/-- The underlying ring map is split by the inclusion of constants. -/
theorem Cover.surjective {d : B} (L : Cover P d) : Function.Surjective L.hom := by
  let := L.delta
  intro b
  refine ⟨PowerSeries.C b, ?_⟩
  change L.hom.toRingHom (PowerSeries.C b) = b
  rw [L.evaluation, PowerSeries.constantCoeff_C]

variable (o : P.Orientation)

private theorem series_regular : IsRegular (PowerSeries.X + PowerSeries.C o.gen) := by
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff
  change PowerSeries.constantCoeff (PowerSeries.X + PowerSeries.C o.gen) ∈ nonZeroDivisors B
  rw [map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add]
  exact o.isRegular.mem_nonZeroDivisors

private theorem series_complete (hb : P.IsBounded) :
    IsDerivedComplete (Ideal.span {(p : B⟦X⟧)} ⊔
      Ideal.span {PowerSeries.X + PowerSeries.C o.gen}) B⟦X⟧ := by
  let I := Ideal.span {(p : B)} ⊔ P.ideal
  have : IsAdicComplete I B := boundedPrism_complete P hb o
  have : IsAdicComplete (I.comap PowerSeries.constantCoeff) B⟦X⟧ :=
    PowerSeries.isAdicComplete_comap_constantCoeff I
  apply (IsDerivedComplete.of_isAdicComplete (I := I.comap PowerSeries.constantCoeff)
    (M := B⟦X⟧)).of_le
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
  constructor
  · rw [Ideal.mem_comap, map_natCast]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · rw [Ideal.mem_comap, map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add]
    exact Ideal.mem_sup_right o.gen_mem

private def series_residue (hb : P.IsBounded) :
    (B⟦X⟧ ⧸ Ideal.span {PowerSeries.X + PowerSeries.C o.gen}) ≃ₐ[B] B := by
  have := boundedPrism_complete P hb o
  have h : -o.gen ∈ Ideal.span {(p : B)} ⊔ P.ideal :=
    Ideal.mem_sup_right (P.ideal.neg_mem o.gen_mem)
  exact (Ideal.quotientEquivAlgOfEq B (by rw [map_neg, sub_neg_eq_add])).trans
    (TauCeti.PowerSeries.quotientSpanXSubCAlgEquiv h)

private theorem regular_quotient {S : Type u} [CommRing S] [Algebra B S]
    (e : S ≃ₐ[B] B) (hp : IsRegular (p : B)) : IsLeftRegular (p : S) := by
  intro x y h
  apply e.injective
  apply hp.left
  simpa only [map_mul, map_natCast] using congrArg e h

/-- A bounded oriented prism with Noetherian p-torsion-free underlying ring
admits the transversal lift with equation X + d. -/
def powerSeriesCover [IsNoetherianRing B] (hb : P.IsBounded) (hp : IsRegular (p : B)) :
    Cover P o.gen := by
  let := DeltaRing.powerSeries p B hp
  let t := PowerSeries.X + PowerSeries.C o.gen
  have ht : PowerSeries.constantCoeff t = o.gen := by
    simp only [t, map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add]
  have hd : DeltaRing.IsDistinguished p t :=
    (DeltaRing.isDistinguished_powerSeries_iff hp t).mpr (by rw [ht]; exact o.isDistinguished)
  let Q := Prism.ofIsDistinguished (series_regular o) hd (series_complete o hb)
  have hQ : Q.ideal = Ideal.span {t} := Prism.ofIsDistinguished_ideal _ _ _
  let e : (B⟦X⟧ ⧸ Q.ideal) ≃ₐ[B] B :=
    (Ideal.quotientEquivAlgOfEq B hQ).trans (series_residue o hb)
  have hm : Q.ideal.map PowerSeries.constantCoeff ≤ P.ideal := by
    rw [hQ, Ideal.map_span, Set.image_singleton, ht, o.ideal_eq]
  exact {
    target := o
    target_gen := rfl
    regular := hp
    noetherian := inferInstance
    delta := DeltaRing.powerSeries p B hp
    delta_eq := rfl
    source := Q
    orientation := ⟨t, hQ⟩
    gen_eq := rfl
    residue := e
    transversal := Q.isTransversal_iff.mpr (regular_quotient e hp)
    hom := ⟨PowerSeries.constantCoeff, DeltaRing.isDeltaMap_constantCoeff_powerSeries hp, hm⟩
    evaluation := rfl
    map_gen := ht
  }

end Series

section Completed

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (J : JointCompletion N) (p : Nat.Primes)

local notation "B" => CompletedBase J.prism p

local instance instPrimeLift : Fact p.val.Prime := ⟨p.property⟩

private theorem regular_flat {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (n : ℕ) (h : IsLeftRegular (n : R)) :
    IsLeftRegular (n : S) := by
  simpa only [map_natCast] using
    (show IsLeftRegular (algebraMap R S (n : R)) from h.isSMulRegular.of_flat (S := S))

/-- Paper: Complete Theorem II.3.8.1.2, p. 207 (setup). Multiplication by p
is injective after both flat completions of the normalized base. -/
theorem completedBase_regular : IsRegular (p.val : B) := by
  have := N.noetherian
  have := N.torsionFree
  have h : IsLeftRegular (p.val : A) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
  have hI := regular_flat (S := AdicCompletion G.I A) p.val h
  have : Module.Flat (AdicCompletion G.I A) B :=
    Module.Flat.of_linearEquiv (completedBaseEquiv J.prism p).toLinearEquiv
  exact isLeftRegular_iff_isRegular.mp (regular_flat (S := B) p.val hI)

/-- Paper: Complete Theorem II.3.8.1.2, p. 207 (setup). The Noetherian
transversal prism mapping to the actual bounded prism on the completed
base, with orientation mapping to the image of the normalized generator. -/
def completedCover :
    Cover (completedBP p J.normalization).obj.prism
      (toCompletedBase J.prism p (J.normalization.d p)) := by
  have := N.noetherian
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv _
    (completedBaseEquiv J.prism p).symm.toRingEquiv
  let P := completedBP p J.normalization
  have : IsNoetherianRing P.obj.carrier := ‹IsNoetherianRing B›
  let o : P.obj.prism.Orientation :=
    ⟨toCompletedBase J.prism p (J.normalization.d p), by
      change (J.prism.J p).map (toCompletedBase J.prism p) =
        Ideal.span {toCompletedBase J.prism p (J.normalization.d p)}
      rw [← J.normalization.generates p, Ideal.map_span, Set.image_singleton]⟩
  exact powerSeriesCover o P.property (completedBase_regular J p)

end Completed

end Masullo.ADIV.TateTransversalLift
