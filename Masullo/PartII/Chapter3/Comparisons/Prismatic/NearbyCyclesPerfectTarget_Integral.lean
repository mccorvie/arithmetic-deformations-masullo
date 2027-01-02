module

public import TauCeti.RingTheory.Prismatic.Orientation
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.DeltaRing.Torsion
import TauCeti.RingTheory.DeltaRing.WittVector
import TauCeti.RingTheory.WittVector.AdicLift
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.Perfectoid.Integral.Map
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.PrismTilt
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Integral perfectoid residues for the perfect target of the Adams comparison

The Witt lift from the characteristic-p reduction is bijective. Under this
lift a generator of the prism ideal becomes a distinguished Witt vector.
The completeness at the zeroth coordinate uses derived completeness and
reducedness of the reduction, without any regularity assumption on that
coordinate.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectTarget

open TauCeti Ideal
open Masullo.ADIV.Interpolation.NearbyCycles
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]

private theorem complete (P : Prism p T) (hp : DeltaRing.IsPerfect p T) :
    IsAdicComplete (span {(p : T)}) T := by
  have h : IsDerivedComplete (span {(p : T)}) T := P.isDerivedComplete.of_le le_sup_left
  exact (isAdicComplete_iff_isDerivedComplete_and_isHausdorff (Submodule.fg_span_singleton _)).2
    ⟨h, h.isHausdorff_span_singleton_of_isSMulRegular hp.isRegular_natCast.left⟩

section Witt

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

private theorem injective (f : WittVector p S →+* T) (hp : IsRegular (p : T))
    (hf : ∀ x, f x = 0 → x.coeff 0 = 0) : Function.Injective f := by
  have hc : IsDerivedComplete (span {(p : WittVector p S)}) (WittVector p S) :=
    IsDerivedComplete.of_isAdicComplete
  apply (RingHom.injective_iff_ker_eq_bot f).2
  apply hc.eq_bot_of_le_pointwise_smul (mem_span_singleton_self _)
  intro x hx
  have hx' : x ∈ span {(p : WittVector p S)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
    exact hf x hx
  obtain ⟨y, rfl⟩ := mem_span_singleton.mp hx'
  apply (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
  refine ⟨y, ?_, rfl⟩
  rw [RingHom.mem_ker, map_mul, map_natCast] at hx
  exact hp.left (hx.trans (mul_zero _).symm)

private theorem surjective (f : WittVector p S →+* T)
    [IsAdicComplete (span {(p : T)}) T]
    (hf : Function.Surjective ((Ideal.Quotient.mk (span {(p : T)})).comp f)) :
    Function.Surjective f := by
  let K := span {(p : WittVector p S)}
  have he : K.map f = span {(p : T)} := by
    simp only [K, Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsHausdorff (K.map f) T := by rw [he]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := K) f
  rwa [he]

end Witt

/-- Paper: Complete II.3.8.4.1, p. 211. The quotient of an oriented perfect
prism is integral perfectoid. This includes the zero quotient. -/
theorem integral (P : Prism p T) (o : P.Orientation) (hp : DeltaRing.IsPerfect p T) :
    Perfectoid.IsIntegralPerfectoid p (T ⧸ P.ideal) := by
  rcases subsingleton_or_nontrivial (T ⧸ P.ideal) with h | h
  · exact Perfectoid.IsIntegralPerfectoid.of_subsingleton p _
  have : Fact (¬IsUnit (p : T)) :=
    ⟨fun hu => PrismTilt.nonunit P (by simpa only [map_natCast] using hu.map (Ideal.Quotient.mk P.ideal))⟩
  let S := ModP T p
  have : PerfectRing S p := PrismTilt.perfect hp.bijective
  have := complete P hp
  let π := Ideal.Quotient.mk (span {(p : T)})
  let f : WittVector p S →+* T :=
    WittVector.adicLift (span {(p : T)}) (RingHom.id S)
  have red (x : WittVector p S) : π (f x) = x.coeff 0 :=
    WittVector.mk_adicLift (RingHom.id S) x
  have hi := injective f hp.isRegular_natCast fun x hx => by
    rw [← red x, hx, map_zero]
  have hs : Function.Surjective f := by
    apply surjective f
    intro y
    refine ⟨WittVector.teichmuller p y, ?_⟩
    exact (red _).trans (WittVector.teichmuller_coeff_zero _ _)
  let e := RingEquiv.ofBijective f ⟨hi, hs⟩
  let ξ := e.symm o.gen
  have hξ : f ξ = o.gen := e.apply_symm_apply o.gen
  have hd : ξ.IsDistinguished := by
    apply (DeltaRing.isDistinguished_iff_isDistinguished_wittVector ξ).mp
    apply DeltaRing.isDistinguished_iff.mpr
    apply (isUnit_map_iff e _).mp
    change IsUnit (f (DeltaRing.delta p ξ))
    rw [(isDeltaMap_of_wittVector hp.isRegular_natCast f).map_delta ξ, hξ]
    exact DeltaRing.isDistinguished_iff.mp o.isDistinguished
  have : IsAdicComplete (span {ξ.coeff 0}) S := by
    have hc := PrismTilt.reduction_complete P o hp.bijective
    rw [o.ideal_eq, Ideal.map_span, Set.image_singleton] at hc
    rw [← red ξ, hξ]
    exact hc
  have := hd.isIntegralPerfectoid_quotient
  apply Perfectoid.IsIntegralPerfectoid.of_ringEquiv (p := p)
    (Ideal.quotientEquiv (span {ξ}) P.ideal e ?_)
  rw [o.ideal_eq, Ideal.map_span, Set.image_singleton]
  change span {o.gen} = span {f ξ}
  rw [hξ]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectTarget
