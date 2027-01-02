module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Target
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.EnvelopeFlat
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Fractions
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import Masullo.PartII.Chapter3.PrimewiseComparison.Toric
import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeFunctoriality
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete II.3.8.2.5, p. 208. The Adams diagonal maps to the completed
PD envelopes over a crystalline target, with the same unraised variables. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison
namespace CrystallineTarget

open Crystalline CategoryTheory MvPolynomial TauCeti DeltaRing CrystallineChange
open Interpolation.CrystallinePullback
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G}
    {p : Nat.Primes} [Fact p.val.Prime]
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (V : Chart G R)
    {D : Type u} [CommRing D] [DeltaRing p.val D] (S : CrystallineTarget N p D)

local notation "B" => CompletedBase G p
local notation "β" => RingHom.comp (CrystallineTarget.b S) (toCompletedBase G p)

theorem base_frobenius (a : A) : S.b (toCompletedBase G p (G.phi p a)) =
    DeltaRing.frobenius p.val D (S.b (toCompletedBase G p a)) := by
  rw [← S.frobenius]
  apply congrArg S.b
  let e := completedBaseEquiv G p
  let := G.completedDeltaRing p (N.bounded p)
  change _ = e.symm (DeltaRing.frobenius p.val _ (e (toCompletedBase G p a)))
  apply e.injective
  rw [e.apply_symm_apply]
  have h (x : A) : e (toCompletedBase G p x) = algebraMap A _ x := e.commutes x
  rw [h, h, frobenius_apply, GlobalPrism.phi, G.special.coe_adamsRingHom,
    adams_eq_pow_add_delta G.lambda G.special, map_add, map_pow, map_mul, map_natCast,
    ← G.completedDeltaRing_apply p (N.bounded p)]

theorem base_generator : ∃ v : D, IsUnit v ∧ S.b (toCompletedBase G p (N.d p)) = p.val * v := by
  have h := S.ideal
  rw [← N.generates p, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at h
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (h.le (Ideal.mem_span_singleton_self _))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (h.ge (Ideal.mem_span_singleton_self _))
  refine ⟨v, IsUnit.of_mul_eq_one w (S.regular.left ?_), hv⟩
  change (p.val : D) * (v * w) = p.val * 1
  rw [← mul_assoc, ← hv, ← hw, mul_one]

theorem base_nilpotent (a : A) (ha : a ∈ G.I) : (p.val : D) ∣ S.b (toCompletedBase G p a) ^ p.val := by
  have h : S.b (toCompletedBase G p a) ∈ S.H := S.le ha
  rw [← S.powers.factorial_mul_dpow_eq_pow h, ← Nat.mul_factorial_pred p.property.ne_zero,
    Nat.cast_mul, mul_assoc]
  exact dvd_mul_right _ _

section Conditions

variable {T : Type u} [CommRing T] [DeltaRing p.val T]

theorem poly_adams
    (c : D →+* T) (hc : IsDeltaMap p.val c) (n : ℕ)
    (f : MvPolynomial (Fin (n+1) × V.generators) A →+* T)
    (hC : ∀ a, f (C a) = c (S.b (toCompletedBase G p a)))
    (hX : ∀ i, DeltaRing.frobenius p.val T (f (X i)) = f (X i) ^ p.val) (x) : f ((V.toric n).lambda.adams p.val x) = DeltaRing.frobenius p.val T (f x) := by
  have h : f.comp ((V.toric n).special.adamsRingHom p.property.ne_zero) =
      (DeltaRing.frobenius p.val T).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, (V.toric n).special.coe_adamsRingHom]
      have ha := adams_base (V.toric n) p.val a
      change (V.toric n).lambda.adams p.val (C a) = C _ at ha
      have he : G.lambda.adams p.val a = G.phi p a := by
        rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
      rw [ha, he, hC, hC, S.base_frobenius, hc.map_frobenius]
    · intro i
      simp only [RingHom.comp_apply, (V.toric n).special.coe_adamsRingHom]
      rw [V.adams n p.val p.property.ne_zero, map_pow, hX]
  have := RingHom.congr_fun h x
  simpa only [RingHom.comp_apply, (V.toric n).special.coe_adamsRingHom] using this

theorem poly_delta
    (c : D →+* T) (hc : IsDeltaMap p.val c) (hr : IsLeftRegular (p.val : T)) (n : ℕ)
    (f : MvPolynomial (Fin (n+1) × V.generators) A →+* T)
    (hC : ∀ a, f (C a) = c (S.b (toCompletedBase G p a)))
    (hX : ∀ i, DeltaRing.frobenius p.val T (f (X i)) = f (X i) ^ p.val) (x) : f (canonicalDelta (V.toric n).lambda p x) = delta p.val (f x) := by
  apply hr
  have h := S.poly_adams V c hc n f hC hX x
  rw [adams_eq_pow_add_delta _ (V.toric n).special, frobenius_apply, map_add, map_pow, map_mul,
    map_natCast] at h
  exact add_left_cancel h

theorem poly_generator
    (c : D →+* T) (n : ℕ) (f : MvPolynomial (Fin (n+1) × V.generators) A →+* T)
    (hC : ∀ a, f (C a) = c (S.b (toCompletedBase G p a))) : ∃ v : T, IsUnit v ∧ f (algebraMap A _ (N.d p)) = p.val * v := by
  obtain ⟨v, hv, h⟩ := S.base_generator
  refine ⟨c v, hv.map c, ?_⟩
  change f (C _) = _
  rw [hC, h, map_mul, map_natCast]

theorem poly_nilpotent
    (c : D →+* T) (n : ℕ) (f : MvPolynomial (Fin (n+1) × V.generators) A →+* T)
    (hC : ∀ a, f (C a) = c (S.b (toCompletedBase G p a))) :
    (G.I.map (algebraMap A (MvPolynomial (Fin (n+1) × V.generators) A))).map f ^ p.val ≤
      Ideal.span {(p.val : T)} := by
  have hx : ∃ d ∈ G.I, G.I = Ideal.span {d} := by
    rcases N.principal with h | ⟨d, _, h⟩
    · exact ⟨0, G.I.zero_mem, h.trans Ideal.span_singleton_zero.symm⟩
    · exact ⟨d, h ▸ Ideal.mem_span_singleton_self d, h⟩
  obtain ⟨d, hd, h⟩ := hx
  have he : (G.I.map (algebraMap A (MvPolynomial (Fin (n+1) × V.generators) A))).map f =
      Ideal.span {f (C d)} := by
    rw [Ideal.map_map, h, Ideal.map_span, Set.image_singleton]
    rfl
  rw [he, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, hC,
    ← map_pow, ← map_natCast c]
  exact map_dvd c (S.base_nilpotent d hd)

end Conditions

section Envelope

variable (n : ℕ)

local notation "𝓢" => CrystallineTarget.situation S R
local notation "ε" => CrystallineTarget.presentation S V
local notation "hε" => CrystallineTarget.presentation_surjective S V
local notation "T" => pAdicCompletedTensorPowerEnvelope 𝓢 ε hε n
local notation "Vn" => Fin (n+1) × Chart.generators V

theorem envelope_regular : IsLeftRegular (p.val : (S.diagram V).obj ⦋n⦌) := by
  apply completedEnvelope_regular 𝓢 ε hε n
  · let := S.u.toAlgebra
    have := V.smooth
    have h : Algebra.Smooth (D ⧸ S.H) ((D ⧸ S.H) ⊗[A ⧸ G.I] R) := inferInstance
    have e (h') : Ideal.Quotient.lift S.H ((algebraMap (D ⧸ S.H) (fibre S.u R)).comp
        (Ideal.Quotient.mk S.H)) h' = algebraMap (D ⧸ S.H) (fibre S.u R) :=
      Ideal.Quotient.ringHom_ext rfl
    exact (congrArg RingHom.Smooth (e _)).mpr (RingHom.smooth_algebraMap.mpr h)
  · exact S.regular

theorem envelope_complete :
    IsAdicComplete (Ideal.span {(p.val : (S.diagram V).obj ⦋n⦌)}) ((S.diagram V).obj ⦋n⦌) :=
  HodgeTateZero.complete_hat p.val (tensorPowerEnvelope 𝓢 ε n).object.carrier

theorem poly_C (x : D) : S.poly V n (C x) = algebraMap D ((S.diagram V).obj ⦋n⦌) x :=
  congrArg (algebraMap (tensorPowerEnvelope 𝓢 ε n).object T)
    (RingHom.congr_fun (tensorPowerEnvelope 𝓢 ε n).algebraMap_comp x)

/-- The δ-structure on the completed PD envelope with δ zero on every
variable. Its Frobenius sends the residue ideal into (p). -/
theorem envelope_delta : ∃ δ : DeltaRing p.val ((S.diagram V).obj ⦋n⦌), letI := δ
    IsDeltaMap p.val (algebraMap D ((S.diagram V).obj ⦋n⦌)) ∧
    (∀ i, δ.delta (S.poly V n (X i)) = 0) ∧
    ∀ x ∈ RingHom.ker (tensorPowerPresentation 𝓢 ε n).toRingHom,
      (p.val : (S.diagram V).obj ⦋n⦌) ∣ DeltaRing.frobenius p.val _ (S.poly V n x) := by
  let : DeltaRing p.val (𝓢).A := inferInstanceAs (DeltaRing p.val D)
  obtain ⟨δ, h, hx, hI⟩ := pdEnvelope_delta (p := p.val) (S := (𝓢).A) (tensorPowerEnvelope 𝓢 ε n)
    (S.envelope_regular V n) (fun _ => 0)
  refine ⟨δ, h, hx, fun x hx => Ideal.mem_span_singleton.mp (hI ?_)⟩
  exact Ideal.mem_map_of_mem _ ((tensorPowerEnvelope 𝓢 ε n).algebraMap.ideal_comp
    (Ideal.mem_map_of_mem _ hx))

end Envelope

end CrystallineTarget
end Masullo.ADIV.PrimeComparison
