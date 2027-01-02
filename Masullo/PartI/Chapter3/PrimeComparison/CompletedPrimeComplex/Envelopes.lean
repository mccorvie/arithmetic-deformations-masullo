module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Finite
public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Smooth.Flat
import Masullo.PartI.Chapter1.Envelopes.LocalEquationsExact
import Masullo.ForMathlib.RingTheory.DividedPowers.PrimePowerPresentation
import StacksFrontier.RingTheory.Koszul.FlatBaseChange
import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Quotient
import TauCeti.RingTheory.Regular.Pair
import TauCeti.Algebra.Regular.NatCast
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction.Adic

/-!
# The single-prime q-PD envelopes of a polynomial presentation

Complete, Corollary I.3.3.2.1, p. 90. Fix a prime `p` and a finite polynomial presentation.
We keep only the factor at `p` of its coefficient algebra and complete it at `(p,h)`.

* `ToricPresentation.primeEnvelope` is the completed factor. The theorems
  `primeEnvelope_qPD` and `primeEnvelope_universal` say that it is the q-PD envelope.
* `ToricPresentation.primeEnvelopeNerve` is the cosimplicial algebra of these envelopes on
  the block presentations, and `ToricPresentation.primeCechAlexander` its normalization.
* `ToricPresentation.primeEnvelopeNerveIso` identifies it with the completion of the
  coefficient algebras containing the factors at all primes.
-/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory Limits TauCeti
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

local instance instFactPrimeCompletedPrimeComplex (p : Nat.Primes) :
    Fact p.val.Prime := ⟨p.property⟩

namespace ToricPresentation

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

open scoped TensorProduct nonZeroDivisors

section AugmentationHelpers

private theorem specialFibre_torsionFree (U : ToricPresentation e R) :
    Module.IsTorsionFree ℤ (red(R)) := by
  let _ : Algebra.Smooth S R := U.smooth
  let I : Ideal S := Ideal.span {h}
  have he : I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by
    simp only [I, h, map_one]
  let eq := (Ideal.quotEquivOfEq he).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have : Module.Flat ℤ (S ⧸ I) := Module.Flat.of_linearEquiv eq.toIntAlgEquiv.toLinearEquiv
  have : Module.Flat (S ⧸ I) ((S ⧸ I) ⊗[S] R) := Module.Flat.baseChange S _ R
  have : Module.Flat ℤ ((S ⧸ I) ⊗[S] R) := Module.Flat.trans ℤ (S ⧸ I) _
  have he' : Ideal.span {algebraMap S R h} = I.map (algebraMap S R) := by
    simp only [I, Ideal.map_span, Set.image_singleton]
  let eq' := (Ideal.quotEquivOfEq he').trans
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).toRingEquiv
  have : Module.Flat ℤ (red(R)) := Module.Flat.of_linearEquiv eq'.toIntAlgEquiv.toLinearEquiv
  infer_instance

-- At q = 1, every Frobenius translate of the q-integer evaluates to p.
private theorem factor_denominator_regular {P A : Type*} [CommRing P] [Algebra S P]
    [CommRing A] [HasUniqueDiv A] (L : Ambient P) (p : Nat.Primes) (c : P →+* A)
    (hc : c (algebraMap S P h) = 0) :
    ∀ s ∈ L.denoms p, c s ∈ nonZeroDivisors A := by
  have hq : c (algebraMap S P Polynomial.X) = 1 := by
    rw [h, map_sub, map_one, map_sub, map_one] at hc
    exact sub_eq_zero.mp hc
  let φ := L.special.adamsRingHom p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hφq (i : ℕ) : φ^[i] (algebraMap S P Polynomial.X) =
      algebraMap S P Polynomial.X ^ p.val ^ i := by
    induction i with
    | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, congrFun hφ,
        L.adams_q _ p.property.ne_zero, ← pow_mul, pow_succ']
  have hqInt (j : ℕ) : c ((L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val))) =
      (p.val : A) := by
    rw [← hφ, qInt_eq_sum, map_sum, ← RingHom.coe_pow, map_sum, map_sum]
    have hone : ∀ i ∈ Finset.range p.val,
        c ((φ ^ j) (algebraMap S P (Polynomial.X ^ i))) = 1 := fun i _ => by
      rw [map_pow, map_pow, map_pow, RingHom.coe_pow, hφq, map_pow, hq, one_pow, one_pow]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_one]
  have hreg (z : ℤ) (hz : z ≠ 0) : (z : A) ∈ nonZeroDivisors A := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    apply zsmul_right_injective hz (a₂ := 0)
    change z • x = z • (0 : A)
    rw [zsmul_eq_mul, zsmul_zero, mul_comm, hx]
  have hle : L.denoms p ≤ (nonZeroDivisors A).comap c.toMonoidHom := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      change c (z : P) ∈ nonZeroDivisors A
      rw [map_intCast]
      exact hreg z (nonZeroDivisors.ne_zero hz)
    · rintro _ ⟨j, rfl⟩
      change c _ ∈ nonZeroDivisors A
      rw [hqInt, ← Int.cast_natCast]
      exact hreg p.val (Int.natCast_ne_zero.mpr p.property.ne_zero)
  exact fun s hs => hle hs

private theorem factor_aug_hom_ext {A : Type*} [CommRing A] [HasUniqueDiv A]
    (U : ToricPresentation e R) (p : Nat.Primes) {f g : U.Ef U.J p →+* A}
    (he : f.comp (algebraMap P[e] (U.Ef U.J p)) = g.comp (algebraMap P[e] (U.Ef U.J p)))
    (hh : f (algebraMap P[e] (U.Ef U.J p) (algebraMap S P[e] h)) = 0) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (U.denoms p) x.val
  have hx : x * algebraMap P[e] (U.Ef U.J p) s = algebraMap P[e] (U.Ef U.J p) a :=
    Subtype.ext hs
  have hr := factor_denominator_regular U.toAmbient p
    (f.comp (algebraMap P[e] (U.Ef U.J p))) hh s s.property
  apply (mul_cancel_right_mem_nonZeroDivisors hr).mp
  have hc (t : P[e]) : f (algebraMap P[e] (U.Ef U.J p) t) =
      g (algebraMap P[e] (U.Ef U.J p) t) := RingHom.congr_fun he t
  change f x * f (algebraMap P[e] (U.Ef U.J p) s) =
    g x * f (algebraMap P[e] (U.Ef U.J p) s)
  rw [← map_mul, hx, hc a, hc s, ← map_mul, hx]

end AugmentationHelpers

section Envelope

variable (U : ToricPresentation e R) (p : Nat.Primes)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The factor at `p` of the coefficient algebra
of a polynomial presentation, generated by the fractions `φ_p(x)/[p]_q` for `x ∈ J` and
their iterated `δ_p`-images. -/
@[expose] def primeFactor : CommAlgCat.{0} P[e] := CommAlgCat.of P[e] (U.Ef U.J p)

/-- The δ-structure of the single-prime factor extends the one of the toric ambient ring. -/
@[instance_reducible, expose] def primeFactorDelta : DeltaRing p.val (U.primeFactor p) :=
  instDeltaRingEfSec2 U.toAmbient U.J p

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The `(p,h)`-completed q-PD envelope of a
polynomial presentation. -/
@[expose] def primeEnvelope : CommAlgCat.{0} P[e] := primeCompletion p (U.primeFactor p)

/-- The δ-structure on the completed envelope, continuous for the `(p,h)`-adic topology. -/
@[instance_reducible, expose] def primeEnvelopeDelta : DeltaRing p.val (U.primeEnvelope p) :=
  letI := U.primeFactorDelta p
  primeCompletionDelta p (U.primeFactor p)

section EnvelopeComparisonHelpers

open Masullo.ADII.Affine Masullo.ADII.Scholze

private theorem envelope_completion_bijective {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (f : A →ₐ[ℤ] B) (hm : I.map f = J)
    (hrep : ∀ n b, ∃ a, b - f a ∈ J ^ n)
    (hext : ∀ n, ∃ g : B →+* A ⧸ I ^ n, ∀ a, g (f a) = Ideal.Quotient.mk _ a) :
    Function.Bijective (AdicCompletion.mapₐ f (Ideal.map_le_iff_le_comap.mp hm.le)) := by
  apply AdicCompletion.mapₐ_bijective
  intro n
  obtain ⟨g, hg⟩ := hext n
  have hk : J ^ n ≤ RingHom.ker g := by
    rw [← hm, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro a ha
    change g (f a) = 0
    exact (hg a).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  let gbar := Ideal.Quotient.lift (J ^ n) g (fun _ hx => hk hx)
  constructor
  · apply Function.LeftInverse.injective (g := gbar)
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hg a
  · intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := hrep n b
    exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.eq.mpr ha).symm⟩

private def envelopeInclude (U : ToricPresentation e R) (p : Nat.Primes) :
    U.primeFactor p →ₐ[ℤ] coefficient U :=
  (show U.primeFactor p →+* coefficient U from PrimeAction.includeAt U p).toIntAlgHom

private theorem envelope_include_ideal (U : ToricPresentation e R) (p : Nat.Primes) :
    (primeIdeal p (U.primeFactor p)).map
      (envelopeInclude U p) = primeIdeal p (coefficient U) := by
  let F := U.primeFactor p
  let B := coefficient U
  let f : F →+* B := PrimeAction.includeAt U p
  have ht : f (parameter F) = parameter B := PrimeAction.includeAt_scalar U p h
  change (Ideal.span {(p.val : F), parameter F}).map f = Ideal.span {(p.val : B), parameter B}
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, ht]

private theorem envelope_include_bijective (U : ToricPresentation e R) (p : Nat.Primes) :
    Function.Bijective (AdicCompletion.mapₐ (envelopeInclude U p)
      (Ideal.map_le_iff_le_comap.mp (envelope_include_ideal U p).le)) := by
  let F := U.primeFactor p
  let B := coefficient U
  let I := primeIdeal p F
  let J := primeIdeal p B
  let f : F →ₐ[ℤ] B := envelopeInclude U p
  have hm : I.map f = J := envelope_include_ideal U p
  apply envelope_completion_bijective I J f hm (PrimeAction.represent_pow U p)
  intro n
  have hnil (x : F) (hx : x ∈ I) : IsNilpotent (Ideal.Quotient.mk (I ^ n) x) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hx n
  have hp : IsNilpotent (p.val : F ⧸ I ^ n) := by
    have h := hnil (p.val : F) (Ideal.subset_span (Set.mem_insert _ _))
    rwa [map_natCast] at h
  have hh : IsNilpotent (Ideal.Quotient.mk (I ^ n) (parameter F)) :=
    hnil _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  exact PrimeAction.extendAt U p (Ideal.Quotient.mk (I ^ n)) hp hh

private def envelopeComparisonRing (U : ToricPresentation e R) (p : Nat.Primes) :
    U.primeEnvelope p →+* primeCompletion p (coefficient U) :=
  (AdicCompletion.mapₐ (envelopeInclude U p)
    (Ideal.map_le_iff_le_comap.mp (envelope_include_ideal U p).le)).toRingHom

private theorem envelopeComparisonRing_of (U : ToricPresentation e R) (p : Nat.Primes)
    (x : U.primeFactor p) :
    envelopeComparisonRing U p (AdicCompletion.of (primeIdeal p (U.primeFactor p)) _ x) =
      AdicCompletion.of (primeIdeal p (coefficient U)) _ (PrimeAction.includeAt U p x) :=
  AdicCompletion.mapₐ_of (envelopeInclude U p) _ x

end EnvelopeComparisonHelpers

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The augmentation of the completed envelope to
the p-adic completion of the special fibre is determined by its values on polynomials. -/
theorem exists_primeEnvelopeAug :
    ∃! a : U.primeEnvelope p →+* AdicCompletion (Ideal.span {(p.val : red(R))}) (red(R)),
      ∀ x : P[e], a (algebraMap P[e] (U.primeEnvelope p) x) =
        algebraMap (red(R)) _ (Ideal.Quotient.mk _ (U.ε x)) := by
  let F := U.primeFactor p
  let I := primeIdeal p F
  let R₀ := red(R)
  let J : Ideal R₀ := Ideal.span {(p.val : R₀)}
  let T := AdicCompletion J R₀
  let poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P[e]) := ⟨e, ⟨AlgEquiv.refl⟩⟩
  have hlevel : level (algebraMap S R h) 1 = Ideal.span {algebraMap S R h} := by
    rw [level, pow_one]
  let eq := Ideal.quotEquivOfEq hlevel
  let β : U.toAmbient.Bf U.J →+* R₀ := eq.toRingHom.comp (U.toPresentation.localAugmentationB poly)
  let α : F →+* R₀ := β.comp (U.toAmbient.includeFraction U.J p).toRingHom
  have hα (x : P[e]) : α (algebraMap P[e] F x) = Ideal.Quotient.mk _ (U.ε x) := by
    change β (U.toAmbient.includeFraction U.J p (algebraMap P[e] F x)) = _
    rw [show U.toAmbient.includeFraction U.J p (algebraMap P[e] F x) =
      algebraMap P[e] (U.toAmbient.Bf U.J) x from (U.toAmbient.includeFraction U.J p).commutes x]
    exact (congrArg eq (RingHom.congr_fun (U.toPresentation.localAugmentationB_spec poly) x)).trans
      (Ideal.quotEquivOfEq_mk hlevel _)
  have hαh : α (parameter F) = 0 := by
    rw [parameter, hα, U.ε.commutes, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hI : I ≤ J.comap α.toIntAlgHom := by
    change Ideal.span {(p.val : F), parameter F} ≤ _
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · change α (p.val : F) ∈ J
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _
    · change α (parameter F) ∈ J
      rw [hαh]
      exact Ideal.zero_mem _
  change ∃! a : AdicCompletion I F →+* T, ∀ x : P[e],
    a (algebraMap P[e] (AdicCompletion I F) x) = algebraMap R₀ T (Ideal.Quotient.mk _ (U.ε x))
  let a : AdicCompletion I F →+* T := (AdicCompletion.mapₐ α.toIntAlgHom hI).toRingHom
  have ha (x : P[e]) : a (algebraMap P[e] (AdicCompletion I F) x) =
      algebraMap R₀ T (Ideal.Quotient.mk _ (U.ε x)) := by
    rw [IsScalarTower.algebraMap_apply P[e] F (AdicCompletion I F)]
    exact (AdicCompletion.mapₐ_of α.toIntAlgHom hI _).trans (congrArg _ (hα x))
  refine ⟨a, ha, fun b hb => ?_⟩
  let i := algebraMap F (AdicCompletion I F)
  let J' := J.map (algebraMap R₀ T)
  let _ := AdicCompletion.isAdicComplete_self J (Submodule.fg_span_singleton _)
  let _ := specialFibre_torsionFree U
  let _ := AdicCompletion.isTorsionFree_int_span_natCast (R := R₀) (M := R₀) p.val
  let _ : HasUniqueDiv T := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have he : b.comp i = a.comp i := by
    apply factor_aug_hom_ext U p
    · exact RingHom.ext fun x => (hb x).trans (ha x).symm
    · change b (algebraMap P[e] (AdicCompletion I F) (algebraMap S P[e] h)) = 0
      rw [hb, U.ε.commutes, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have hm : I.map i ≤ J'.comap a := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_le_iff_le_comap]
    change Ideal.span {(p.val : F), parameter F} ≤ _
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · change a (i (p.val : F)) ∈ J'
      rw [map_natCast, map_natCast, ← map_natCast (algebraMap R₀ T)]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    · change a (algebraMap P[e] (AdicCompletion I F) (algebraMap S P[e] h)) ∈ J'
      rw [ha, U.ε.commutes, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
      exact Ideal.zero_mem _
  refine AdicCompletion.ringHom_ext (J := J') (I := I) (Submodule.fg_span (Set.toFinite _)) ?_ hm he
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he, ← Ideal.map_map, Ideal.map_le_iff_le_comap]
  exact hm

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The augmentation of the completed envelope. -/
def primeEnvelopeAug :
    U.primeEnvelope p →+* AdicCompletion (Ideal.span {(p.val : red(R))}) (red(R)) :=
  (U.exists_primeEnvelopeAug p).exists.choose

/-- The augmentation evaluates polynomials in the special fibre. -/
theorem primeEnvelopeAug_algebraMap (x : P[e]) :
    U.primeEnvelopeAug p (algebraMap P[e] (U.primeEnvelope p) x) =
      algebraMap (red(R)) _ (Ideal.Quotient.mk _ (U.ε x)) :=
  (U.exists_primeEnvelopeAug p).exists.choose_spec x

section QPDHelpers

open Masullo.ADII.Affine Masullo.ADII.Scholze

private theorem envelope_coeff_delta :
    letI := U.toAmbient.deltaRing p
    letI := U.primeFactorDelta p
    DeltaRing.IsDeltaMap p.val (algebraMap P[e] (U.primeFactor p)) := by
  let _ := U.toAmbient.deltaRing p
  let _ := U.toAmbient.localizationDelta p
  let _ := U.primeFactorDelta p
  have hv : DeltaRing.IsDeltaMap p.val (U.Ef U.J p).val.toRingHom :=
    DeltaRing.isDeltaMap_subtype_subring (U.Ef U.J p).toSubring (U.delta_mem_Ef U.J p)
  refine ⟨fun x => Subtype.ext ?_⟩
  exact ((U.localizationCoeff_isDeltaMap p).map_delta x).trans
    (hv.map_delta (algebraMap P[e] (U.primeFactor p) x)).symm

private theorem envelope_completed_coeff_delta :
    letI := U.toAmbient.deltaRing p
    letI := U.primeEnvelopeDelta p
    DeltaRing.IsDeltaMap p.val (algebraMap P[e] (U.primeEnvelope p)) := by
  let _ := U.toAmbient.deltaRing p
  let _ := U.primeFactorDelta p
  let _ := U.primeEnvelopeDelta p
  let F := U.primeFactor p
  let I := primeIdeal p F
  let j := algebraMap F (AdicCompletion I F)
  let _ : DeltaRing p.val (AdicCompletion I F) :=
    DeltaRing.adicCompletion (I := I) (show (p.val : F) ∈ I from Ideal.subset_span (Set.mem_insert _ _))
  have hj : DeltaRing.IsDeltaMap p.val j :=
    ⟨fun x => (DeltaRing.delta_adicCompletion_algebraMap
      (I := I) (show (p.val : F) ∈ I from Ideal.subset_span (Set.mem_insert _ _)) x).symm⟩
  exact hj.comp (envelope_coeff_delta U p)

private theorem envelope_frobenius_coeff (x : P[e]) :
    letI := U.primeEnvelopeDelta p
    DeltaRing.frobenius p.val (U.primeEnvelope p) (algebraMap P[e] (U.primeEnvelope p) x) =
      algebraMap P[e] (U.primeEnvelope p) (U.lambda.adams p.val x) := by
  let _ := U.toAmbient.deltaRing p
  let _ := U.primeEnvelopeDelta p
  exact ((envelope_completed_coeff_delta U p).map_frobenius x).symm.trans
    (congrArg (algebraMap P[e] (U.primeEnvelope p)) (U.frobenius_deltaRing p x))

private theorem envelope_qInteger_eq :
    QCrys.qInteger (algebraMap P[e] (U.primeEnvelope p) (algebraMap S P[e] Polynomial.X)) p.val =
      algebraMap P[e] (U.primeEnvelope p) (algebraMap S P[e] (qInt p.val)) := by
  rw [QCrys.qInteger_eq_sum, qInt_eq_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_pow, map_pow]

private theorem envelope_frobenius_fraction (x : P[e]) (hx : x ∈ U.J) :
    letI := U.primeEnvelopeDelta p
    QCrys.qInteger (algebraMap P[e] (U.primeEnvelope p) (algebraMap S P[e] Polynomial.X)) p.val ∣
      DeltaRing.frobenius p.val (U.primeEnvelope p) (algebraMap P[e] (U.primeEnvelope p) x) := by
  let _ := U.primeEnvelopeDelta p
  rw [envelope_qInteger_eq, envelope_frobenius_coeff]
  let F := U.primeFactor p
  let j := algebraMap F (AdicCompletion (primeIdeal p F) F)
  refine ⟨j (U.fractionGenerator U.J p x hx 0), ?_⟩
  have hrel : algebraMap P[e] (U.Ef U.J p) (algebraMap S P[e] (qInt p.val)) *
      U.fractionGenerator U.J p x hx 0 = algebraMap P[e] (U.Ef U.J p) (U.lambda.adams p.val x) := by
    apply Subtype.ext
    change algebraMap P[e] (Localization (U.denoms p)) (algebraMap S P[e] (qInt p.val)) *
      U.fraction p x = algebraMap P[e] (Localization (U.denoms p)) (U.lambda.adams p.val x)
    rw [Ambient.fraction, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec' (Localization (U.denoms p)) _ _
  exact (congrArg j hrel).symm.trans (map_mul j
    (algebraMap P[e] F (algebraMap S P[e] (qInt p.val))) (show F from U.fractionGenerator U.J p x hx 0))

private theorem envelope_joint_regular :
    let D := U.primeEnvelope p
    Function.Injective (parameter D * ·) ∧
      (∀ x y : D, (p.val : D) * x = parameter D * y → parameter D ∣ x) := by
  let B := coefficient U
  let D := U.primeEnvelope p
  let C := primeCompletion p B
  let i : B →+* C := algebraMap B (AdicCompletion (primeIdeal p B) B)
  let f : D ≃+* C := RingEquiv.ofBijective (envelopeComparisonRing U p)
    (envelope_include_bijective U p)
  have ht : f (parameter D) = i (parameter B) := by
    change envelopeComparisonRing U p (AdicCompletion.of (primeIdeal p (U.primeFactor p)) _
      (parameter (U.primeFactor p))) = _
    rw [envelopeComparisonRing_of]
    exact congrArg i (PrimeAction.includeAt_scalar U p h)
  have hr := PrimeAction.completed_regular _ _ (PrimeAction.toric_regular U) (PrimeAction.cancel_mod U p)
    (primeIdeal p B) rfl
  refine ⟨fun x y hxy => f.injective (hr.1 ?_), fun x y hxy => ?_⟩
  · have hh := congrArg f hxy
    rwa [map_mul, map_mul, ht] at hh
  · have hh := congrArg f hxy
    rw [map_mul, map_mul, map_natCast, ht, ← map_natCast i] at hh
    obtain ⟨z, hz⟩ := hr.2 _ _ hh
    refine ⟨f.symm z, f.injective ?_⟩
    rw [map_mul, ht]
    exact hz.trans (congrArg (i (parameter B) * ·) (f.apply_symm_apply (show C from z)).symm)

private theorem envelope_padic_complete :
    IsAdicComplete (Ideal.span {(p.val : U.primeEnvelope p)}) (U.primeEnvelope p) := by
  let B := coefficient U
  let C := primeCompletion p B
  let D := U.primeEnvelope p
  let f : D ≃+* C := RingEquiv.ofBijective (envelopeComparisonRing U p)
    (envelope_include_bijective U p)
  let E := f.trans (PrimeAction.toricPadicEquiv U p).symm.toRingEquiv
  have he : (Ideal.span {(p.val : D)}).map E =
      (Ideal.span {(p.val : B)}).map (algebraMap B _) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_span, Set.image_singleton, map_natCast]
  apply (IsAdicComplete.congr_ringEquiv _ E).mp
  rw [he]
  exact AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton _)

-- The weakly regular pair (q - 1, p) gives a p-adically complete,
-- integer-torsion-free quotient by [p]q.
private theorem qInteger_adic_quotient {D : Type*} [CommRing D] (p : Nat.Primes) (q : D)
    (hr : Function.Injective ((q - 1) * ·))
    (hc : ∀ x y : D, (p.val : D) * x = (q - 1) * y → q - 1 ∣ x)
    (hcomplete : IsAdicComplete (Ideal.span {(p.val : D)}) D)
    (hsep : ∀ x : D, (∀ n : ℕ, x ∈ Ideal.span {(q - 1) ^ n}) → x = 0) :
    let t := QCrys.qInteger q p.val
    IsRegular t ∧ HasUniqueDiv (D ⧸ Ideal.span {t}) ∧
      IsAdicComplete (Ideal.span {(p.val : D ⧸ Ideal.span {t})}) (D ⧸ Ideal.span {t}) := by
  intro t
  let Pp : Ideal D := Ideal.span {(p.val : D)}
  let π := Ideal.Quotient.mk Pp
  have hpreg : Function.Injective ((p.val : D) * ·) := by
    have H : ∀ n (z : D), (p.val : D) * z = 0 → z ∈ Ideal.span {(q - 1) ^ n} := by
      intro m
      induction m with
      | zero => intro z hz; rw [pow_zero, Ideal.span_singleton_one]; trivial
      | succ m hm =>
        intro z hz
        obtain ⟨w, hw⟩ := hc z 0 (hz.trans (mul_zero _).symm)
        have hw0 : (p.val : D) * w = 0 := hr (by calc
          (q - 1) * ((p.val : D) * w) = (p.val : D) * ((q - 1) * w) := by ring
          _ = 0 := by rw [← hw, hz]
          _ = (q - 1) * 0 := (mul_zero _).symm)
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hm w hw0)
        exact Ideal.mem_span_singleton.mpr ⟨u, by rw [hw, hu, pow_succ', mul_assoc]⟩
    intro x y hxy
    change (p.val : D) * x = (p.val : D) * y at hxy
    exact sub_eq_zero.mp (hsep _ (fun n => H n _ (by rw [mul_sub, hxy, sub_self])))
  have hswap : ∀ z : D, (q - 1) * z ∈ Pp → z ∈ Pp := by
    apply TauCeti.mem_span_singleton_of_mul_mem_swap hr
    intro x hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    exact Ideal.mem_span_singleton.mpr (hc x y hy)
  have hreg : Function.Injective (π (q - 1) * ·) := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    change π (q - 1) * π u = π (q - 1) * π v at hxy
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hxy
    exact Ideal.Quotient.eq.mpr (hswap _ hxy)
  have hmod : π t = (π (q - 1)) ^ (p.val - 1) := by
    rcases subsingleton_or_nontrivial (D ⧸ Pp) with hs | hn
    · exact Subsingleton.elim _ _
    let _ : CharP (D ⧸ Pp) p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr (by
      rw [← map_natCast π]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    apply hreg
    change π (q - 1) * π (QCrys.qInteger q p.val) = π (q - 1) * π (q - 1) ^ (p.val - 1)
    rw [← map_mul, mul_comm (q - 1), QCrys.qInteger_mul_sub_one, map_sub, map_pow, map_one,
      ← pow_succ', Nat.sub_add_cancel p.property.pos, map_sub, map_one, sub_pow_char, one_pow]
  have htmod : ∀ z : D, t * z ∈ Pp → z ∈ Pp := by
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [map_mul, hmod] at hh
    exact (IsLeftRegular.pow (p.val - 1) hreg) (hh.trans (mul_zero _).symm)
  have htmodpow : ∀ n (z : D), t * z ∈ Pp ^ n → z ∈ Pp ^ n := by
    intro n
    induction n with
    | zero => intro z hz; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro z hz
      have hz1 := htmod z (Ideal.pow_le_self (Nat.succ_ne_zero n) hz)
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz1
      rw [Ideal.span_singleton_pow] at hz ⊢
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hz
      have hw : t * w ∈ Pp ^ n := by
        rw [Ideal.span_singleton_pow]
        refine Ideal.mem_span_singleton.mpr ⟨v, hpreg ?_⟩
        calc (p.val : D) * (t * w) = t * ((p.val : D) * w) := by ring
          _ = (p.val : D) ^ (n + 1) * v := hv
          _ = (p.val : D) * ((p.val : D) ^ n * v) := by rw [pow_succ', mul_assoc]
      have hw' : w ∈ Ideal.span {(p.val : D) ^ n} := by
        have he := ih w hw
        change w ∈ (Ideal.span {(p.val : D)}) ^ n at he
        rwa [Ideal.span_singleton_pow] at he
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hw'
      exact Ideal.mem_span_singleton.mpr ⟨v, by rw [hv, pow_succ', mul_assoc]⟩
  have htreg : IsRegular t := by
    apply (Commute.isRegular_iff fun _ => Commute.all _ _).mpr
    intro x y hxy
    change t * x = t * y at hxy
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I := Pp) (M := D)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    exact htmodpow n _ (by rw [mul_sub, hxy, sub_self]; exact Ideal.zero_mem _)
  let Q := D ⧸ Ideal.span {t}
  have hcomp : IsAdicComplete (Ideal.span {(p.val : Q)}) Q := by
    have hh := IsAdicComplete.quotient_span_singleton (I := Pp) htmodpow
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hh
  have hpQ : Function.Injective ((p.val : Q) * ·) := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    change (p.val : Q) * Ideal.Quotient.mk (Ideal.span {t}) u =
      (p.val : Q) * Ideal.Quotient.mk (Ideal.span {t}) v at hxy
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {t})), ← map_mul, ← map_mul,
      Ideal.Quotient.eq, ← mul_sub] at hxy
    have hh := TauCeti.mem_span_singleton_of_mul_mem_swap hpreg htmod hxy
    exact Ideal.Quotient.eq.mpr hh
  have hunit (l : ℕ) (hl : l.Prime) (hne : l ≠ p.val) : IsUnit (l : Q) := by
    have hc := (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hl p.property).mpr hne)).map
      (Int.castRingHom Q)
    simp only [map_natCast] at hc
    obtain ⟨u, v, he⟩ := hc
    apply isUnit_of_mul_isUnit_right (x := u)
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [show u * (l : Q) - 1 = -(v * p.val) by rw [← he, sub_add_cancel_left]]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p.val : Q)})
      (neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  have hnat (n : ℕ) (hn : n ≠ 0) : Function.Injective ((n : Q) * ·) := by
    induction n using Nat.recOnMul with
    | zero => exact (hn rfl).elim
    | one => intro x y hxy; simpa only [Nat.cast_one, one_mul] using hxy
    | prime l hl =>
      by_cases he : l = p.val
      · rw [he]; exact hpQ
      · exact (hunit l hl he).mul_right_injective
    | mul m n hm hnn =>
      rw [Nat.cast_mul]
      exact fun x y hxy => hnn (right_ne_zero_of_mul hn) (hm (left_ne_zero_of_mul hn) (by simpa only [mul_assoc] using hxy))
  refine ⟨htreg, hasUniqueDiv_iff_isSMulRegular.mpr (fun n hn => ?_), hcomp⟩
  exact TauCeti.isSMulRegular_natCast_iff.mp (show IsSMulRegular Q (n : Q) from hnat n hn)

private theorem envelope_joint_complete : IsAdicComplete (primeIdeal p (U.primeEnvelope p)) (U.primeEnvelope p) := by
  let F := U.primeFactor p
  let D := AdicCompletion (primeIdeal p F) F
  let i := algebraMap F D
  have he : (primeIdeal p F).map i = primeIdeal p (U.primeEnvelope p) := by
    change (Ideal.span {(p.val : F), parameter F}).map i =
      Ideal.span {(p.val : D), parameter (U.primeEnvelope p)}
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
    rfl
  exact he ▸ AdicCompletion.isAdicComplete_self (primeIdeal p F) (Submodule.fg_span (Set.toFinite _))

end QPDHelpers


/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The kernel of the augmentation is a closed
ideal containing `(h,J)` and stable under q-divided powers, and `[p]_q` is regular on the
completed envelope. Here `J` has regular generators only locally on the special fibre. -/
theorem primeEnvelope_qPD :
    letI := U.primeEnvelopeDelta p
    let D := U.primeEnvelope p
    let q := algebraMap P[e] D (algebraMap S P[e] Polynomial.X)
    let K := RingHom.ker (U.primeEnvelopeAug p)
    IsRegular (QCrys.qInteger q p.val) ∧ U.toPresentation.a.map (algebraMap P[e] D) ≤ K ∧
      K ≤ QCrys.frobeniusPreimageIdeal p.val q ∧ (∀ x ∈ K, QCrys.gamma p.val q x ∈ K) ∧
      (⨅ n : ℕ, K ⊔ primeIdeal p D ^ n) = K := by
  let D := U.primeEnvelope p
  let _ := U.primeEnvelopeDelta p
  let q := algebraMap P[e] D (algebraMap S P[e] Polynomial.X)
  let t := QCrys.qInteger q p.val
  let aug := U.primeEnvelopeAug p
  let K := RingHom.ker aug
  let F := U.primeFactor p
  let I := primeIdeal p F
  let i := algebraMap P[e] D
  let j := algebraMap F (AdicCompletion I F)
  let R₀ := red(R)
  let J : Ideal R₀ := Ideal.span {(p.val : R₀)}
  let T := AdicCompletion J R₀
  let _ := envelope_joint_complete U p
  have hpar : parameter D = q - 1 := by simp only [parameter, h, map_sub, map_one, q]
  obtain ⟨hr, hc⟩ := envelope_joint_regular U p
  have hsep (x : D) (hx : ∀ n : ℕ, x ∈ Ideal.span {(q - 1) ^ n}) : x = 0 := by
    apply IsHausdorff.haus' (I := primeIdeal p D) (M := D)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have hle : Ideal.span {q - 1} ≤ primeIdeal p D := by
      rw [Ideal.span_singleton_le_iff_mem, ← hpar]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    apply Ideal.pow_right_mono hle n
    rw [Ideal.span_singleton_pow]
    exact hx n
  rw [hpar] at hr hc
  obtain ⟨htreg, hQfree, hQcomplete⟩ := qInteger_adic_quotient p q hr hc
    (envelope_padic_complete U p) hsep
  let Q := D ⧸ Ideal.span {t}
  let π : D →+* Q := Ideal.Quotient.mk _
  let _ : HasUniqueDiv Q := hQfree
  let _ : IsAdicComplete (Ideal.span {(p.val : Q)}) Q := hQcomplete
  let f := π.comp (DeltaRing.frobenius p.val D)
  have hfJ (x : P[e]) (hx : x ∈ U.J) : f (i x) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (envelope_frobenius_fraction U p x hx))
  have hfq : f q = 1 := by
    have he := envelope_frobenius_coeff U p (algebraMap S P[e] Polynomial.X)
    rw [U.adams_q _ p.property.ne_zero, map_pow] at he
    change π (DeltaRing.frobenius p.val D q) = 1
    rw [he, ← map_one π, ← sub_eq_zero, ← map_sub, ← QCrys.qInteger_mul_sub_one,
      map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t), zero_mul]
  have hfh : f (parameter D) = 0 := by rw [hpar, map_sub, hfq, map_one, sub_self]
  let c : P[e] →+* R₀ := (Ideal.Quotient.mk _).comp U.ε.toRingHom
  have hc_surj : Function.Surjective c := Ideal.Quotient.mk_surjective.comp U.onto
  have hker : RingHom.ker c ≤ RingHom.ker (f.comp i) := by
    intro x hx
    have hx' : U.ε x ∈ Ideal.span {algebraMap S R h} := Ideal.Quotient.eq_zero_iff_mem.mp hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx'
    obtain ⟨y, hy⟩ := U.onto r
    have hxJ : x - algebraMap S P[e] h * y ∈ U.J := by
      change U.ε (x - algebraMap S P[e] h * y) = 0
      rw [map_sub, map_mul, U.ε.commutes, hy, hr, sub_self]
    have he := hfJ _ hxJ
    rw [map_sub, map_sub, map_mul, map_mul, show i (algebraMap S P[e] h) = parameter D from rfl,
      hfh, zero_mul, sub_zero] at he
    exact he
  -- The Frobenius modulo the q-integer kills the equations and the parameter.
  let b := c.liftOfSurjective hc_surj ⟨f.comp i, hker⟩
  let L : Ideal Q := Ideal.span {(p.val : Q)}
  have hb : J.map b ≤ L := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let bHat : T →+* Q := AdicCompletion.liftOfComplete b hb
  have hmap (x : P[e]) : (bHat.comp aug) (i x) = f (i x) := by
    change bHat (aug (i x)) = _
    rw [U.primeEnvelopeAug_algebraMap]
    exact (AdicCompletion.liftOfComplete_of b hb _).trans
      (c.liftOfSurjective_comp_apply hc_surj ⟨f.comp i, hker⟩ x)
  -- Compare the two maps by cancellation on fractions and then by adic extensionality.
  have hfg : f = bHat.comp aug := by
    let g := bHat.comp aug
    let f' : AdicCompletion I F →+* Q := f
    let g' : AdicCompletion I F →+* Q := g
    have he : f'.comp j = g'.comp j := by
      apply factor_aug_hom_ext U p
      · exact RingHom.ext fun x => (hmap x).symm
      · exact hfh
    have hm : I.map j ≤ L.comap f' := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_le_iff_le_comap]
      change Ideal.span {(p.val : F), parameter F} ≤ _
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · change f' (j (p.val : F)) ∈ L
        rw [map_natCast j, map_natCast f']
        exact Ideal.mem_span_singleton_self _
      · change f (parameter D) ∈ L
        rw [hfh]
        exact Ideal.zero_mem _
    show f' = g'
    refine AdicCompletion.ringHom_ext (J := L) (I := I) (Submodule.fg_span (Set.toFinite _)) hm ?_ he
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← he, ← Ideal.map_map, Ideal.map_le_iff_le_comap]
    exact hm
  have hKpre : K ≤ QCrys.frobeniusPreimageIdeal p.val q := by
    intro x hx
    apply QCrys.mem_frobeniusPreimageIdeal.mpr
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f x = 0
    change aug x = 0 at hx
    rw [hfg, RingHom.comp_apply, hx, map_zero]
  have haug_h : aug (parameter D) = 0 := by
    change aug (i (algebraMap S P[e] h)) = 0
    rw [U.primeEnvelopeAug_algebraMap, U.ε.commutes,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have ha_le : U.toPresentation.a.map i ≤ K := by
    rw [Ideal.map_le_iff_le_comap, Presentation.a, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    refine ⟨fun x hx => ?_, haug_h⟩
    change aug (i x) = 0
    rw [U.primeEnvelopeAug_algebraMap]
    change U.ε x = 0 at hx
    rw [hx, map_zero, map_zero]
  have hKγ (x : D) (hx : x ∈ K) : QCrys.gamma p.val q x ∈ K := by
    let _ := specialFibre_torsionFree U
    let _ := AdicCompletion.isTorsionFree_int_span_natCast (R := R₀) (M := R₀) p.val
    let _ : HasUniqueDiv T := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    have hp_reg : Function.Injective ((p.val : T) * ·) := by
      exact (TauCeti.isSMulRegular_natCast_iff (R := T) (M := T)).mpr
        (HasUniqueDiv.nsmul_right_injective (M := T) p.property.ne_zero)
    change aug (QCrys.gamma p.val q x) = 0
    have hq : aug q = 1 := by
      rw [hpar, map_sub, map_one, sub_eq_zero] at haug_h
      exact haug_h
    have ht : aug t = (p.val : T) := by
      simp only [t, QCrys.qInteger_eq_sum, map_sum, map_pow, hq, one_pow,
        Finset.sum_const, Finset.card_range, nsmul_one]
    have hh := congrArg aug (QCrys.pAnalog_mul_gamma (hKpre hx))
    rw [map_mul, map_add, ht, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      map_natCast, hx, zero_pow p.property.ne_zero, zero_add, mul_add] at hh
    apply hp_reg
    change (p.val : T) * aug (QCrys.gamma p.val q x) = (p.val : T) * 0
    rw [mul_zero]
    exact add_right_cancel (hh.trans (zero_add _).symm)
  have hKclosed : (⨅ n : ℕ, K ⊔ primeIdeal p D ^ n) = K := by
    refine le_antisymm ?_ (le_iInf fun _ => le_sup_left)
    intro x hx
    rw [Ideal.mem_iInf] at hx
    let J' := J.map (algebraMap R₀ T)
    let _ := AdicCompletion.isAdicComplete_self J (Submodule.fg_span_singleton _)
    have hk : K.map aug = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      exact fun y hy => Ideal.mem_bot.mpr hy
    have hmapI : (primeIdeal p D).map aug ≤ J' := by
      rw [Ideal.map_le_iff_le_comap, primeIdeal, Ideal.span_le]
      rintro z (rfl | rfl)
      · change aug (p.val : D) ∈ J'
        rw [map_natCast, ← map_natCast (algebraMap R₀ T)]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
      · change aug (parameter D) ∈ J'
        rw [haug_h]
        exact Ideal.zero_mem _
    change aug x = 0
    apply IsHausdorff.haus' (I := J') (M := T)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have he := Ideal.mem_map_of_mem aug (hx n)
    rw [Ideal.map_sup, hk, bot_sup_eq, Ideal.map_pow] at he
    exact Ideal.pow_right_mono hmapI n he
  exact ⟨htreg, ha_le, hKpre, hKγ, hKclosed⟩

section DivisionCharts

/- Pair each fraction and its proposed value in the target, along with all
their δ-iterates. The projection of this graph to the actual fractions is
surjective. To descend the second projection it suffices to control the
kernel of the first modulo h, since h is regular on the actual fractions
and the target is separated.

Modulo h, the recursive divisions generate the graph. At a prime over p
the local equations in I.1.2.4.3 give a saturated presentation for these
divisions. We clear chart denominators inside the graph, so no Frobenius
translate of the q-integer needs to be cancelled in the target. -/

open DeltaRing

-- The division recursion on the special fibre is integral even before proving
-- that p is regular. We use the recursion from the proof of I.1.2.4.3.
section
variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]

private theorem delta_mul_frobenius (x y : A) :
    delta p (x * y) = x ^ p * delta p y + delta p x * frobenius p A y := by
  rw [delta_mul, frobenius_apply]
  ring

private theorem delta_pow_of_division {x b v : A}
    (hf : frobenius p A x = p * b) (hx : x ^ p = p * v) (hd : delta p x = b - v) (n : ℕ) :
    delta p (x ^ (n + 1)) = (p : A) ^ n * (b ^ (n + 1) - v ^ (n + 1)) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero, one_mul] using hd
  | succ n ih =>
    rw [pow_succ x (n + 1), delta_mul_frobenius, ih, ← pow_mul, Nat.mul_comm (n + 1),
      pow_mul, hx, mul_pow, hd, hf, pow_succ (p : A) n, pow_succ b (n + 1), pow_succ v (n + 1)]
    ring

private theorem frobenius_next_division {x b : A} (hx : frobenius p A x = p * b) :
    let v := b - delta p x
    x ^ p = p * v ∧ frobenius p A v = p * ((p : A) ^ (p - 2) * b ^ p) := by
  let v := b - delta p x
  have hv : x ^ p = (p : A) * v := by
    rw [frobenius_apply] at hx
    dsimp only [v]
    linear_combination hx
  refine ⟨hv, ?_⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hp2 : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
  have hd := delta_pow_of_division hx hv (show delta p x = b - v by dsimp [v]; ring) (p - 1)
  rw [hp1, hv, delta_mul_frobenius, delta_natCast_self, frobenius_apply] at hd
  change frobenius p A v = _
  rw [frobenius_apply]
  have he : (p : A) ^ p = (p : A) ^ (p - 1) * p := by rw [← pow_succ, hp1]
  rw [he] at hd
  have he' : (p : A) ^ (p - 1) = p * (p : A) ^ (p - 2) := by rw [← pow_succ', hp2]
  rw [he'] at hd
  linear_combination hd

-- Track both v and the integral element representing φ(v)/p. The recursion never
-- divides in the quotient, so it applies before p-regularity has been established.
private def divisions (x b : A) : ℕ → A × A
  | 0 => (x, b)
  | n + 1 => let t := divisions x b n
           (t.2 - delta p t.1, (p : A) ^ (p - 2) * t.2 ^ p)

private theorem divisions_spec (x b : A) (h : frobenius p A x = p * b) (n : ℕ) :
    frobenius p A (divisions (p := p) x b n).1 = p * (divisions (p := p) x b n).2 ∧
    (divisions (p := p) x b n).1 ^ p = p * (divisions (p := p) x b (n + 1)).1 := by
  have hf : ∀ j, frobenius p A (divisions (p := p) x b j).1 = p * (divisions (p := p) x b j).2 := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact (frobenius_next_division ih).2
  exact ⟨hf n, (frobenius_next_division (hf n)).1⟩

end

private theorem chart_closed_point (p : Nat.Primes) :
    (Ideal.span {h, (p.val : S)}).IsMaximal := by
  let ev : S →+* ℤ := Polynomial.evalRingHom 1
  have he : Function.Surjective ev := fun z => ⟨Polynomial.C z, Polynomial.eval_C⟩
  have hpZ : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  have hp : (Ideal.span {(p.val : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ).isMaximal_of_ne_bot
      (Ideal.span_singleton_eq_bot.not.mpr hpZ.ne_zero)
  have heq := Ideal.comap_map_of_surjective' ev he (Ideal.span {(p.val : S)})
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at heq
  have hker : RingHom.ker ev = Ideal.span {h} := by
    rw [Polynomial.ker_evalRingHom, h, map_one]
  rw [Ideal.span_insert, sup_comm, ← hker, ← heq]
  exact Ideal.comap_isMaximal_of_surjective ev he

private theorem weaklyRegular_mod_h_prime {B : Type*} [CommRing B] [Algebra S B]
    (p : Nat.Primes) (xs : List B) (hreg : RelativelyRegular B xs) :
    let B₀ := B ⧸ Ideal.span {algebraMap S B h}
    let qh := Ideal.Quotient.mk (Ideal.span {algebraMap S B h})
    let qp := Ideal.Quotient.mk (Ideal.span {(p.val : B₀)})
    RingTheory.Sequence.IsWeaklyRegular (B₀ ⧸ Ideal.span {(p.val : B₀)})
      (xs.map (qp.comp qh)) := by
  intro B₀ qh qp
  let B_p := B₀ ⧸ Ideal.span {(p.val : B₀)}
  let p' := Ideal.span {h, (p.val : S)}
  have hp' : p'.IsMaximal := chart_closed_point p
  let I := Ideal.span {algebraMap S B h}
  let N := Ideal.span {(p.val : B)}
  let J := p'.map (algebraMap S B)
  have hJ : I ⊔ N = J := by
    simp only [J, p', Ideal.map_span, Set.image_pair, map_natCast, Ideal.span_insert, I, N]
  have hN : Ideal.span {(p.val : B₀)} = N.map qh := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e₁ : B_p ≃+* B ⧸ J := (Ideal.quotEquivOfEq hN).trans
    ((DoubleQuot.quotQuotEquivQuotSup I N).trans (Ideal.quotEquivOfEq hJ))
  let eκ : (S ⧸ p') ≃ₐ[S] p'.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom S (S ⧸ p') p'.ResidueField)
      p'.bijective_algebraMap_quotient_residueField
  let e : B_p ≃+* p'.Fiber B :=
    e₁.trans ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B p').toRingEquiv.trans
      (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : B ≃ₐ[S] B)).toRingEquiv)
  have he (y : B) : e (qp (qh y)) = (1 : p'.ResidueField) ⊗ₜ[S] y := by
    have he₁ : e₁ (qp (qh y)) = Ideal.Quotient.mk J y := by
      exact (congrArg ((DoubleQuot.quotQuotEquivQuotSup I N).trans (Ideal.quotEquivOfEq hJ))
        (Ideal.quotEquivOfEq_mk hN (qh y))).trans
          ((congrArg (Ideal.quotEquivOfEq hJ) (DoubleQuot.quotQuotEquivQuotSup_quotQuotMk I N y)).trans
            (Ideal.quotEquivOfEq_mk hJ y))
    rw [RingEquiv.trans_apply, he₁]
    change (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : B ≃ₐ[S] B))
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B p' (Ideal.Quotient.mk J y)) = _
    change (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : B ≃ₐ[S] B)) (1 ⊗ₜ[S] y) = _
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, map_one, AlgEquiv.coe_refl, id_eq]
  apply (Koszul.isWeaklyRegular_ringEquiv e _).mpr
  rw [List.map_map]
  have hm : (⇑e ∘ ⇑(qp.comp qh)) =
      ⇑(Algebra.TensorProduct.includeRight (R := S) (A := p'.ResidueField) (B := B)) :=
    funext fun y => he y
  rw [hm]
  exact hreg.2 ⟨p', hp'.isPrime⟩

private theorem chart_special_flat (B : Type*) [CommRing B] [Algebra S B] [Algebra.Smooth S B] :
    Module.Flat ℤ (red(B)) := by
  let I : Ideal S := Ideal.span {h}
  have hI : I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by
    simp only [I, h, map_one]
  let eq := (Ideal.quotEquivOfEq hI).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have : Module.Flat ℤ (S ⧸ I) := Module.Flat.of_linearEquiv eq.toIntAlgEquiv.toLinearEquiv
  have : Module.Flat (S ⧸ I) ((S ⧸ I) ⊗[S] B) := Module.Flat.baseChange S _ B
  have : Module.Flat ℤ ((S ⧸ I) ⊗[S] B) := Module.Flat.trans ℤ (S ⧸ I) _
  have he : Ideal.span {algebraMap S B h} = I.map (algebraMap S B) := by
    simp only [I, Ideal.map_span, Set.image_singleton]
  let eq' := (Ideal.quotEquivOfEq he).trans
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv
  exact Module.Flat.of_linearEquiv eq'.toIntAlgEquiv.toLinearEquiv

private theorem division_sat {B : Type*} [CommRing B] [Algebra S B] [Algebra.Smooth S B]
    (p : Nat.Primes) (xs : List B) (hr : RelativelyRegular B xs) :
    let A := red(B)
    let x : Set.Iio xs.length → A := fun s => Ideal.Quotient.mk _ (xs.get ⟨s.val, s.property⟩)
    ∀ f : MvPolynomial (Set.Iio xs.length × ℕ) A,
      (p.val : MvPolynomial _ A) * f ∈ PrimePowerPresentation.divisionIdeal p.val x →
        f ∈ PrimePowerPresentation.divisionIdeal p.val x := by
  intro A x
  have hpA : IsRegular (p.val : A) := by
    have : Module.Flat ℤ A := chart_special_flat B
    apply isLeftRegular_iff_isRegular.mp
    have hreg := Module.Flat.isSMulRegular_of_isRegular (M := A)
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℤ) ≠ 0))
    simpa only [IsLeftRegular, IsSMulRegular, zsmul_eq_mul, Int.cast_natCast] using hreg
  apply PrimePowerPresentation.cancel_divisionIdeal (IsLowerSet.Iio xs.length)
    p.val p.property.pos hpA x
  intro k hk
  let fAp := (Ideal.Quotient.mk (Ideal.span {(p.val : A)})).comp
    (Ideal.Quotient.mk (Ideal.span {algebraMap S B h}))
  have hreg_Ap := weaklyRegular_mod_h_prime p xs hr
  have htake : RingTheory.Sequence.IsWeaklyRegular (A ⧸ Ideal.span {(p.val : A)})
      ((xs.map fAp).take k) :=
    ((RingTheory.Sequence.isWeaklyRegular_append_iff _ ((xs.map fAp).take k)
      ((xs.map fAp).drop k)).mp (by rw [List.take_append_drop]; exact hreg_Ap)).1
  have hkn : k ≤ xs.length := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' => exact hk ⟨k', Nat.lt_succ_self k'⟩
  have hofFn : (xs.map fAp).take k =
      List.ofFn (fun i : Fin k => Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (x ⟨i.val, hk i⟩)) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_map, List.length_ofFn, min_eq_left hkn]
    · intro i hi₁ hi₂
      simp only [List.getElem_take, List.getElem_map, List.getElem_ofFn]
      rfl
  rw [hofFn] at htake
  apply (Koszul.isKoszulRegularOn_self_iff _).mp
  exact (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular
    (M := A ⧸ Ideal.span {(p.val : A)})).1 htake

open MvPolynomial

-- Only the evaluated subring needs to be generated by the chosen divisions.
private theorem division_range_inj {B : Type*} [CommRing B] [Algebra S B] [Algebra.Smooth S B]
    {Q Z : Type*} [CommRing Q] [CommRing Z] (p : Nat.Primes)
    (xs : List B) (hr : RelativelyRegular B xs) (c : B →+* Q) (k : Q →+* Z)
    (hc : c (algebraMap S B h) = 0)
    (hk : ∀ a, k (c a) = 0 → a ∈ Ideal.span {algebraMap S B h})
    (w : Set.Iio xs.length → ℕ → Q)
    (h₀ : ∀ s, w s 0 = c (xs.get ⟨s.val, s.property⟩))
    (hw : ∀ s n, w s n ^ p.val = p.val * w s (n + 1)) :
    ∀ z ∈ (eval₂Hom c (fun j : Set.Iio xs.length × ℕ => w j.1 (j.2 + 1))).range,
      k z = 0 → z = 0 := by
  let A := red(B)
  let D := Set.Iio xs.length
  let x : D → A := fun s => Ideal.Quotient.mk _ (xs.get ⟨s.val, s.property⟩)
  let c' : A →+* Q := Ideal.Quotient.lift _ c (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hc, zero_mul])
  let G := eval₂Hom c' (fun j : D × ℕ => w j.1 (j.2 + 1))
  let I := PrimePowerPresentation.divisionIdeal p.val x
  have hI : I ≤ RingHom.ker G := by
    apply Ideal.span_le.mpr
    rintro _ (⟨s, rfl⟩ | ⟨j, rfl⟩)
    · change G _ = 0
      rw [map_sub, map_mul, map_natCast, map_pow, eval₂Hom_C, eval₂Hom_X']
      exact sub_eq_zero.mpr (by rw [← hw, h₀]; rfl)
    · change G _ = 0
      rw [map_sub, map_mul, map_natCast, map_pow, eval₂Hom_X', eval₂Hom_X', hw, sub_self]
  let H := Ideal.Quotient.lift I G hI
  have hreg : IsRegular (p.val : MvPolynomial (D × ℕ) A ⧸ I) := by
    apply isLeftRegular_iff_isRegular.mp
    intro a b hab
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    apply division_sat p xs hr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, map_natCast, mul_sub, sub_eq_zero]
    exact hab
  have hle : (eval₂Hom c (fun j : D × ℕ => w j.1 (j.2 + 1))).range ≤ H.range := by
    rintro _ ⟨f, rfl⟩
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [eval₂Hom_C]
      exact ⟨Ideal.Quotient.mk I (C (Ideal.Quotient.mk _ a)), eval₂Hom_C ..⟩
    | add a b ha hb => rw [map_add]; exact H.range.add_mem ha hb
    | mul_X a j ha =>
      rw [map_mul, eval₂Hom_X']
      exact H.range.mul_mem ha ⟨Ideal.Quotient.mk I (X j), eval₂Hom_X' ..⟩
  intro z hz hz'
  obtain ⟨y, rfl⟩ := hle hz
  obtain ⟨m, a, ha⟩ := PrimePowerPresentation.clear_division_denominators p.val x y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have he : k (c a) = 0 := by
    have hm := congrArg (k.comp H) ha.symm
    rw [map_mul, RingHom.comp_apply _ _ y, hz', mul_zero, RingHom.comp_apply] at hm
    exact (congrArg k (eval₂Hom_C c' (fun j : D × ℕ => w j.1 (j.2 + 1))
      (Ideal.Quotient.mk _ a))).symm.trans hm
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hk a he), map_zero, map_zero] at ha
  exact (congrArg H ((hreg.pow m).left (ha.trans (mul_zero _).symm))).trans (map_zero _)

variable {P Q Z : Type*} [CommRing P] [CommRing Q] [CommRing Z]

private theorem delta_mem_evaluation {ι : Type*} (p : Nat.Primes)
    [DeltaRing p.val P] [DeltaRing p.val Q] (c : P →+* Q) (hc : IsDeltaMap p.val c)
    (v : ι → Q) (hv : ∀ i, delta p.val (v i) ∈ (eval₂Hom c v).range) :
    ∀ z ∈ (eval₂Hom c v).range, delta p.val z ∈ (eval₂Hom c v).range := by
  let E := eval₂Hom c v
  let G := E.range
  rintro _ ⟨f, rfl⟩
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [show E (C r) = c r from eval₂Hom_C .., ← hc.map_delta]
    exact ⟨C _, eval₂Hom_C ..⟩
  | add f g hf hg =>
    rw [map_add, delta_add]
    exact G.add_mem (G.add_mem hf hg) ⟨_, map_addCorrection E f g⟩
  | mul_X f i hf =>
    have hi : v i ∈ G := ⟨X i, eval₂Hom_X' ..⟩
    rw [map_mul, show E (X i) = v i from eval₂Hom_X' .., delta_mul]
    exact G.add_mem (G.add_mem (G.mul_mem (G.pow_mem ⟨_, rfl⟩ _) (hv i))
      (G.mul_mem (G.pow_mem hi _) hf)) (G.mul_mem (G.mul_mem (natCast_mem G _) hf) (hv i))

private theorem generate_divisions {ι : Type*} (p : Nat.Primes)
    [DeltaRing p.val P] [DeltaRing p.val Q]
    (c : P →+* Q) (hc : IsDeltaMap p.val c) (y : ι → P) (b : ι → Q)
    (hbase : ∀ i, frobenius p.val Q (c (y i)) = p.val * b i) :
    ∃ w : ι → ℕ → Q, (∀ i, w i 0 = c (y i)) ∧
      (∀ i n, w i n ^ p.val = p.val * w i (n + 1)) ∧
      let H := (eval₂Hom c (fun j : ι × ℕ => w j.1 (j.2 + 1))).range
      (∀ i, b i ∈ H) ∧ (∀ z ∈ H, delta p.val z ∈ H) := by
  let w (x : ι) (n : ℕ) := (divisions (p := p.val) (c (y x)) (b x) n).1
  let G := MvPolynomial.eval₂Hom c (fun j : ι × ℕ => w j.1 (j.2 + 1))
  refine ⟨w, fun _ => rfl, fun x n => (divisions_spec _ _ (hbase x) n).2, ?_⟩
  have hw (x : ι) (n : ℕ) : w x (n + 1) ∈ G.range :=
    ⟨MvPolynomial.X (x, n), MvPolynomial.eval₂Hom_X' ..⟩
  have coeff (z : P) : c z ∈ G.range := ⟨MvPolynomial.C z, MvPolynomial.eval₂Hom_C ..⟩
  have hb (x : ι) : b x ∈ G.range := by
    have he : b x = w x 1 + c (delta p.val (y x)) := by
      change b x = b x - delta p.val (c (y x)) + c (delta p.val (y x))
      rw [hc.map_delta, sub_add_cancel]
    rw [he]
    exact G.range.add_mem (hw x 0) (coeff _)
  have hβ (x : ι) (n : ℕ) : (divisions (p := p.val) (c (y x)) (b x) n).2 ∈ G.range := by
    induction n with
    | zero => exact hb x
    | succ n ih => exact G.range.mul_mem (G.range.pow_mem (natCast_mem G.range _) _) (G.range.pow_mem ih _)
  refine ⟨hb, delta_mem_evaluation p c hc _ ?_⟩
  rintro ⟨x, n⟩
  have he : w x (n + 1 + 1) =
      (divisions (p := p.val) (c (y x)) (b x) (n + 1)).2 - delta p.val (w x (n + 1)) := rfl
  have hmem := G.range.sub_mem (hβ x (n + 1)) (hw x (n + 1))
  rw [he, sub_sub_cancel] at hmem
  exact hmem

-- If the coefficients and fractions generate as a δ-algebra, clearing a
-- denominator outside a prime over p is preserved by δ.
private theorem clear_at_prime (p : Nat.Primes) [DeltaRing p.val Q] (m : Ideal Q)
    [m.IsPrime] (hp : (p.val : Q) ∈ m) (H : Subring Q)
    (hd : ∀ z ∈ H, delta p.val z ∈ H) :
    ∃ L : Subring Q, H ≤ L ∧ (∀ z ∈ L, delta p.val z ∈ L) ∧
      ∀ z, z ∈ L ↔ ∃ s ∈ H, s ∉ m ∧ s * z ∈ H := by
  let L : Subring Q :=
    { carrier := {z | ∃ s ∈ H, s ∉ m ∧ s * z ∈ H}
      zero_mem' := ⟨1, H.one_mem, m.primeCompl.one_mem, by rw [one_mul]; exact H.zero_mem⟩
      one_mem' := ⟨1, H.one_mem, m.primeCompl.one_mem, by rw [one_mul]; exact H.one_mem⟩
      neg_mem' := by
        rintro x ⟨s, hs, hs', hx⟩
        exact ⟨s, hs, hs', by rw [mul_neg]; exact H.neg_mem hx⟩
      add_mem' := by
        rintro x y ⟨s, hs, hs', hx⟩ ⟨t, ht, ht', hy⟩
        refine ⟨s * t, H.mul_mem hs ht, m.primeCompl.mul_mem hs' ht', ?_⟩
        rw [mul_add, mul_right_comm s t x, mul_assoc s t y]
        exact H.add_mem (H.mul_mem hx ht) (H.mul_mem hs hy)
      mul_mem' := by
        rintro x y ⟨s, hs, hs', hx⟩ ⟨t, ht, ht', hy⟩
        exact ⟨s * t, H.mul_mem hs ht, m.primeCompl.mul_mem hs' ht', by
          rw [mul_mul_mul_comm]; exact H.mul_mem hx hy⟩ }
  have hle : H ≤ L := fun x hx => ⟨1, H.one_mem, m.primeCompl.one_mem, by rwa [one_mul]⟩
  refine ⟨L, hle, ?_, fun _ => Iff.rfl⟩
  rintro z ⟨s, hs, hs', hsz⟩
  have hf : frobenius p.val Q s ∉ m := by
    rw [frobenius_apply]
    intro hm
    exact hs' ((Ideal.IsPrime.mem_of_pow_mem (I := m) inferInstance) p.val
      ((m.add_mem_iff_left (m.mul_mem_right _ hp)).mp hm))
  have hfH : frobenius p.val Q s ∈ H := by
    rw [frobenius_apply]
    exact H.add_mem (H.pow_mem hs _) (H.mul_mem (natCast_mem H _) (hd _ hs))
  have he : frobenius p.val Q s * delta p.val z = delta p.val (s * z) - z ^ p.val * delta p.val s := by
    rw [frobenius_apply, delta_mul]
    ring
  have hz : z ∈ L := ⟨s, hs, hs', hsz⟩
  have hm : frobenius p.val Q s * delta p.val z ∈ L := by
    rw [he]
    exact L.sub_mem (hle (hd _ hsz)) (L.mul_mem (L.pow_mem hz _) (hle (hd _ hs)))
  obtain ⟨t, ht, ht', htδ⟩ := hm
  exact ⟨t * frobenius p.val Q s, H.mul_mem ht hfH, m.primeCompl.mul_mem ht' hf,
    by rwa [mul_assoc]⟩

-- To use a chart we only localize ordinary rings. Scale the nth division
-- by the (p^n)th power of the denominator of its equation.
private theorem localized_divisions [Algebra S P] [Algebra.Smooth S P]
    (p : Nat.Primes) (c : P →+* Q) (k : Q →+* Z)
    (hc : c (algebraMap S P h) = 0)
    (hk : ∀ a, k (c a) = 0 → a ∈ Ideal.span {algebraMap S P h})
    (g : P) (xs : List (Localization.Away g)) (hr : RelativelyRegular (Localization.Away g) xs)
    (y : Set.Iio xs.length → P) (d : Set.Iio xs.length → Submonoid.powers g)
    (hy : ∀ i, xs.get ⟨i.val, i.property⟩ * algebraMap P (Localization.Away g) (d i) =
      algebraMap P (Localization.Away g) (y i))
    (w : Set.Iio xs.length → ℕ → Q)
    (h₀ : ∀ i, w i 0 = c (y i)) (hw : ∀ i n, w i n ^ p.val = p.val * w i (n + 1)) :
    ∀ z ∈ (eval₂Hom c (fun j : Set.Iio xs.length × ℕ => w j.1 (j.2 + 1))).range,
      k z = 0 → algebraMap Q (Localization.Away (c g)) z = 0 := by
  let B := Localization.Away g
  let Q' := Localization.Away (c g)
  let Z' := Localization.Away (k (c g))
  let j := algebraMap Q Q'
  let l := algebraMap Z Z'
  let i := algebraMap P B
  let C' := IsLocalization.Away.map B Q' c g
  let K' := IsLocalization.Away.map Q' Z' k (c g)
  have hC (a : P) : C' (i a) = j (c a) := IsLocalization.map_eq ..
  have hK (a : Q) : K' (j a) = l (k a) := IsLocalization.map_eq ..
  have hpar : algebraMap S B h = i (algebraMap S P h) := IsScalarTower.algebraMap_apply S P B _
  have hzero : C' (algebraMap S B h) = 0 := by rw [hpar, hC, hc, map_zero]
  have hker (a : B) (ha : K' (C' a) = 0) : a ∈ Ideal.span {algebraMap S B h} := by
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (Submonoid.powers g) a
    have he : l (k (c x)) = 0 := by
      rw [← hK, ← hC, ← hx, map_mul, map_mul, ha, zero_mul]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (k (c g))) Z' _).mp he
    have hm := hk (g ^ n * x) (by rw [map_mul, map_mul, map_pow, map_pow]; exact hn)
    have hm' := Ideal.mem_map_of_mem i hm
    rw [Ideal.map_span, Set.image_singleton, map_mul, ← hx, map_pow, ← hpar] at hm'
    have hg : IsUnit (i g) := IsLocalization.Away.algebraMap_isUnit g
    rw [Ideal.unit_mul_mem_iff_mem _ (hg.pow n),
      Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units B s)] at hm'
    exact hm'
  let D := Set.Iio xs.length
  have hu (s : D) : IsUnit (C' (i (d s))) := (IsLocalization.map_units B (d s)).map C'
  let v (s : D) (n : ℕ) := j (w s n) * (↑(hu s).unit⁻¹ : Q') ^ (p.val ^ n)
  have hv₀ (s : D) : v s 0 = C' (xs.get ⟨s.val, s.property⟩) := by
    dsimp only [v]
    rw [h₀, ← hC, ← hy, map_mul, pow_zero, pow_one, mul_assoc, IsUnit.mul_val_inv, mul_one]
  have hv (s : D) (n : ℕ) : v s n ^ p.val = p.val * v s (n + 1) := by
    dsimp only [v]
    rw [mul_pow, ← map_pow, hw, map_mul, map_natCast, ← pow_mul, pow_succ, mul_assoc]
  let G := eval₂Hom C' (fun t : D × ℕ => v t.1 (t.2 + 1))
  have hcoeff (a : B) : C' a ∈ G.range := ⟨C a, eval₂Hom_C ..⟩
  have hmem (s : D) (n : ℕ) : j (w s (n + 1)) ∈ G.range := by
    have h1 : v s (n + 1) ∈ G.range := ⟨X (s, n), eval₂Hom_X' ..⟩
    have h2 := G.range.mul_mem h1 (G.range.pow_mem (hcoeff (i (d s))) (p.val ^ (n + 1)))
    dsimp only [v] at h2
    rwa [mul_assoc, ← mul_pow, IsUnit.val_inv_mul, one_pow, mul_one] at h2
  have : Algebra.Smooth P B := Algebra.Smooth.of_isLocalization_Away g
  have : Algebra.Smooth S B := Algebra.Smooth.comp S P B
  rintro _ ⟨f, rfl⟩ hz
  refine division_range_inj p xs hr C' K' hzero hker v hv₀ hv _ ?_ (by rw [hK, hz, map_zero])
  clear hz
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C, ← hC]; exact hcoeff _
  | add a b ha hb => rw [map_add, map_add]; exact G.range.add_mem ha hb
  | mul_X a t ha => rw [map_mul, map_mul, eval₂Hom_X']; exact G.range.mul_mem ha (hmem _ _)

private theorem chart_numerators (J : Ideal P) (g : P)
    (xs : List (Localization.Away g))
    (he : Ideal.ofList xs = J.map (algebraMap P (Localization.Away g))) :
    ∃ (y : Set.Iio xs.length → J) (d : Set.Iio xs.length → Submonoid.powers g),
      (∀ i, xs.get ⟨i.val, i.property⟩ * algebraMap P (Localization.Away g) (d i) =
        algebraMap P (Localization.Away g) (y i)) ∧
      ∀ x : J, ∃ n : ℕ, g ^ n * x.val ∈ Ideal.span (Set.range fun i => (y i).val) := by
  let B := Localization.Away g
  let i := algebraMap P B
  have h (s : Set.Iio xs.length) : xs.get ⟨s.val, s.property⟩ ∈ J.map i := by
    rw [← he]
    exact Ideal.subset_span (List.get_mem ..)
  choose u hu using fun s => (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) B).mp (h s)
  let Y := Ideal.span (Set.range fun s => (u s).1.val)
  refine ⟨fun s => (u s).1, fun s => (u s).2, hu, fun x => ?_⟩
  have hle : J.map i ≤ Y.map i := by
    rw [← he, Ideal.ofList, Ideal.span_le]
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    let s : Set.Iio xs.length := ⟨j.val, j.isLt⟩
    change xs.get ⟨s.val, s.property⟩ ∈ Y.map i
    rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units B (u s).2), hu s]
    exact Ideal.mem_map_of_mem i (Ideal.subset_span (Set.mem_range_self s))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers g) B Y x.val).mp (hle (Ideal.mem_map_of_mem i x.property))
  exact ⟨n, hn⟩

private theorem global_divisions (p : Nat.Primes) [DeltaRing p.val P] [DeltaRing p.val Q]
    (c : P →+* Q) (hc : IsDeltaMap p.val c) (J : Ideal P) (b : J → Q)
    (hf : ∀ x : J, frobenius p.val Q (c x) = p.val * b x)
    (hgen : ∀ H : Subring Q, (∀ a, c a ∈ H) → (∀ x, b x ∈ H) →
      (∀ z ∈ H, delta p.val z ∈ H) → ∀ z, z ∈ H) :
    ∃ w : J → ℕ → Q, (∀ x, w x 0 = c x) ∧ (∀ x n, w x n ^ p.val = p.val * w x (n + 1)) ∧
      Function.Surjective (eval₂Hom c (fun j : J × ℕ => w j.1 (j.2 + 1))) := by
  obtain ⟨w, h₀, hw, hb, hd⟩ := generate_divisions p c hc (fun x : J => x.val) b hf
  exact ⟨w, h₀, hw, hgen (eval₂Hom c (fun j : J × ℕ => w j.1 (j.2 + 1))).range
    (fun a => ⟨C a, eval₂Hom_C ..⟩) hb hd⟩

private theorem clear_divisions (p : Nat.Primes) (c : P →+* Q) {ι : Type*} (y : ι → P)
    (w : ι → ℕ → Q) (h₀ : ∀ i, w i 0 = c (y i))
    (hw : ∀ i n, w i n ^ p.val = p.val * w i (n + 1))
    (hs : Function.Surjective (eval₂Hom c (fun j : ι × ℕ => w j.1 (j.2 + 1)))) (z : Q) :
    ∃ (n : ℕ) (a : P), (p.val : Q) ^ n * z = c a := by
  have h (i : ι) (n : ℕ) : ∃ (m : ℕ) (a : P), (p.val : Q) ^ m * w i n = c a := by
    induction n with
    | zero => exact ⟨0, y i, by rw [pow_zero, one_mul, h₀]⟩
    | succ n ih =>
      obtain ⟨m, a, hm⟩ := ih
      exact ⟨m * p.val + 1, a ^ p.val, by rw [pow_succ, mul_assoc, ← hw, pow_mul, ← mul_pow, hm, map_pow]⟩
  obtain ⟨f, rfl⟩ := hs z
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, a, by rw [pow_zero, one_mul, eval₂Hom_C]⟩
  | add f g hf hg =>
    obtain ⟨m, a, ha⟩ := hf
    obtain ⟨n, b, hb⟩ := hg
    refine ⟨m + n, (p.val : P) ^ n * a + (p.val : P) ^ m * b, ?_⟩
    simp only [pow_add, map_add, map_mul, map_pow, map_natCast, mul_add, ← ha, ← hb]
    ring
  | mul_X f j hf =>
    obtain ⟨m, a, ha⟩ := hf
    obtain ⟨n, b, hb⟩ := h j.1 (j.2 + 1)
    refine ⟨m + n, a * b, ?_⟩
    rw [map_mul, eval₂Hom_X', map_mul, ← ha, ← hb, pow_add]
    ring

-- Semilinearity lets us replace every fraction by the fractions of
-- the chart numerators after clearing a denominator away from m.
private theorem chart_fraction_clear {ι : Type*} (p : Nat.Primes) [DeltaRing p.val P]
    [DeltaRing p.val Q] (c : P →+* Q) (hc : IsDeltaMap p.val c)
    (J : Ideal P) (b : J → Q) (hb : ∀ x y, b (x + y) = b x + b y)
    (hm : ∀ (a : P) (x : J), b (a • x) = frobenius p.val Q (c a) * b x)
    (m : Ideal Q) [hmax : m.IsMaximal] (hp : (p.val : Q) ∈ m) (g : P) (hg : c g ∉ m)
    (y : ι → J) (hy' : ∀ x : J, ∃ n : ℕ, g ^ n * x.val ∈ Ideal.span (Set.range fun i => (y i).val))
    (H : Subring Q) (hcoeff : ∀ a, c a ∈ H) (hb' : ∀ i, b (y i) ∈ H) (x : J) :
    ∃ s ∈ H, s ∉ m ∧ s * b x ∈ H := by
  have hφ (a) : frobenius p.val Q (c a) ∈ H := by rw [← hc.map_frobenius]; exact hcoeff _
  let I : Ideal P :=
    { carrier := {a | ∃ x : J, x.val = a ∧ b x ∈ H}
      zero_mem' := ⟨0, rfl, by
        have hh' := hb 0 0
        rw [zero_add] at hh'
        rw [show b 0 = 0 from (add_left_cancel (hh'.symm.trans (add_zero _).symm))]
        exact H.zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
        exact ⟨x + y, rfl, by rw [hb]; exact H.add_mem hx hy⟩
      smul_mem' := by
        rintro a _ ⟨x, rfl, hx⟩
        exact ⟨a • x, rfl, by rw [hm]; exact H.mul_mem (hφ _) hx⟩ }
  have hspan : Ideal.span (Set.range fun i => (y i).val) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, rfl, hb' i⟩
  obtain ⟨n, hn⟩ := hy' x
  obtain ⟨a, ha, ha'⟩ := hspan hn
  rw [show a = (g ^ n) • x from Subtype.ext ha, hm] at ha'
  refine ⟨_, hφ _, ?_, ha'⟩
  rw [frobenius_apply, m.add_mem_iff_left (m.mul_mem_right _ hp), map_pow]
  exact fun h => hg (hmax.isPrime.mem_of_pow_mem n (hmax.isPrime.mem_of_pow_mem p.val h))

-- The local descriptions suffice for injectivity. Away from p all
-- generator denominators can be cleared by a single power of p.
private theorem graph_special_injective (U : ToricPresentation e R) (p : Nat.Primes)
    [DeltaRing p.val P[e]] [DeltaRing p.val Q]
    (c : P[e] →+* Q) (hc : IsDeltaMap p.val c) (hh : c (algebraMap S P[e] h) = 0)
    (k : Q →+* Z) (hk : ∀ a, k (c a) = 0 → a ∈ Ideal.span {algebraMap S P[e] h})
    (b : U.J → Q) (hf : ∀ x : U.J, frobenius p.val Q (c x) = p.val * b x)
    (hb : ∀ x y, b (x + y) = b x + b y)
    (hm : ∀ (a : P[e]) (x : U.J), b (a • x) = frobenius p.val Q (c a) * b x)
    (hgen : ∀ H : Subring Q, (∀ a, c a ∈ H) → (∀ x, b x ∈ H) →
      (∀ z ∈ H, delta p.val z ∈ H) → ∀ z, z ∈ H) :
    ∀ z, k z = 0 → z = 0 := by
  intro z hz
  apply eq_zero_of_localization
  intro m hmax
  let l := algebraMap Q (Localization.AtPrime m)
  have cancel (s : Q) (hs : s ∉ m) (he : s * z = 0) : l z = 0 := by
    have hu : IsUnit (l s) := IsLocalization.map_units _ (⟨s, hs⟩ : m.primeCompl)
    exact hu.mul_right_eq_zero.mp (by rw [← map_mul, he, map_zero])
  by_cases hp : (p.val : Q) ∈ m
  · let t : PrimeSpectrum P[e] := ⟨m.comap c, inferInstance⟩
    have ht : U.J ≤ t.asIdeal := by
      intro x hx
      change c x ∈ m
      apply hmax.isPrime.mem_of_pow_mem p.val
      have hd := (divisions_spec _ _ (hf ⟨x, hx⟩) 0).2
      change (c x) ^ p.val = _ at hd
      rw [hd]
      exact m.mul_mem_right _ hp
    obtain ⟨g, hg, xs, he, hr⟩ := polynomial_local_equations U.toPresentation
      ⟨e, ⟨AlgEquiv.refl⟩⟩ t ht
    obtain ⟨y, d, hy, hy'⟩ := chart_numerators U.J g xs he
    obtain ⟨w, h₀, hw, hb', hd⟩ := generate_divisions p c hc (fun i => (y i).val) (b ∘ y) (fun i => hf _)
    let H := (eval₂Hom c (fun j : Set.Iio xs.length × ℕ => w j.1 (j.2 + 1))).range
    have hcoeff (a) : c a ∈ H := ⟨C a, eval₂Hom_C ..⟩
    obtain ⟨L, hle, hδ, hL⟩ := clear_at_prime p m hp H hd
    have hbg (x) : b x ∈ L := (hL _).mpr
      (chart_fraction_clear p c hc U.J b hb hm m hp g hg y hy' H hcoeff hb' x)
    obtain ⟨s, hs, hs', hsz⟩ := (hL _).mp (hgen L (fun a => hle (hcoeff a)) hbg hδ z)
    have he' := localized_divisions p c k hh hk g xs hr (fun i => (y i).val) d hy w h₀ hw _
      hsz (by rw [map_mul, hz, mul_zero])
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c g))
      (Localization.Away (c g)) _).mp he'
    exact cancel _ (m.primeCompl.mul_mem (m.primeCompl.pow_mem hg n) hs') (by rwa [mul_assoc])
  · obtain ⟨w, h₀, hw, hs⟩ := global_divisions p c hc U.J b hf hgen
    obtain ⟨n, a, ha⟩ := clear_divisions p c (fun x : U.J => x.val) w h₀ hw hs z
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hk a (by rw [← ha, map_mul, hz, mul_zero]))
    exact cancel _ (m.primeCompl.pow_mem hp n) (by rw [ha, hr, map_mul, hh, zero_mul])

-- On any δ-algebra generated by Frobenius-linear fractions, reduction
-- modulo h gives the same special fibre as the actual fractions.
private theorem graph_kernel_parameter (U : ToricPresentation e R) (p : Nat.Primes)
    [DeltaRing p.val P[e]] [DeltaRing p.val Q]
    (c : P[e] →+* Q) (hc : IsDeltaMap p.val c)
    (hd : delta p.val (algebraMap S P[e] h) ∈ Ideal.span {algebraMap S P[e] h})
    (b : U.J → Q)
    (hf : ∀ x : U.J, frobenius p.val Q (c x) = c (algebraMap S P[e] (qInt p.val)) * b x)
    (hr : IsRegular (c (algebraMap S P[e] (qInt p.val))))
    (hgen : ∀ H : Subring Q, (∀ a, c a ∈ H) → (∀ x, b x ∈ H) →
      (∀ z ∈ H, delta p.val z ∈ H) → ∀ z, z ∈ H)
    (f : Q →+* Z) (hker : ∀ a, f (c a) = 0 → a ∈ Ideal.span {algebraMap S P[e] h})
    (hh : f (c (algebraMap S P[e] h)) = 0) :
    ∀ z, f z = 0 → c (algebraMap S P[e] h) ∣ z := by
  let I := Ideal.span {c (algebraMap S P[e] h)}
  have hs : ∀ z ∈ I, delta p.val z ∈ I := by
    rw [forall_delta_mem_span_iff]
    rintro _ ⟨⟩
    rw [← hc.map_delta]
    exact Ideal.mem_span_singleton.mpr (map_dvd c (Ideal.mem_span_singleton.mp hd))
  let _ := quotient _ hs
  let π := Ideal.Quotient.mk I
  let a := π.comp c
  have hπ : IsDeltaMap p.val π := isDeltaMap_quotient_mk hs
  let k := Ideal.Quotient.lift I f (by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hh, zero_mul])
  have ha : a (algebraMap S P[e] h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have ht : a (algebraMap S P[e] (qInt p.val)) = (p.val : Q ⧸ I) := by
    rw [h, map_sub, map_one, map_sub, map_one, sub_eq_zero] at ha
    simp only [qInt_eq_sum, map_sum, map_pow, ha, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_one]
  have hmul (r : P[e]) (x : U.J) : b (r • x) = frobenius p.val Q (c r) * b x := by
    apply hr.left
    dsimp only
    rw [← hf, mul_left_comm, ← hf]
    change frobenius p.val Q (c (r * x.val)) = _
    rw [map_mul, map_mul]
  have hadd (x y : U.J) : b (x + y) = b x + b y := by
    apply hr.left
    dsimp only
    rw [← hf, mul_add, ← hf, ← hf]
    change frobenius p.val Q (c (x.val + y.val)) = _
    rw [map_add, map_add]
  intro z hz
  refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (graph_special_injective U p a (hπ.comp hc) ha k hker (π ∘ b) ?_ ?_ ?_ ?_ (π z) hz))
  · intro x
    rw [RingHom.comp_apply, ← hπ.map_frobenius, hf, map_mul, ← RingHom.comp_apply, ht]
    rfl
  · intro x y
    simp only [Function.comp_apply, hadd, map_add]
  · intro r x
    simp only [Function.comp_apply, hmul, map_mul, hπ.map_frobenius, RingHom.comp_apply, a]
  · intro H Hc Hb Hd y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hgen (H.comap π) Hc Hb (fun z hz => by
      rw [Subring.mem_comap, hπ.map_delta]; exact Hd _ hz) y

-- Use the product only within the construction of the graph.
private theorem delta_graph (p : Nat.Primes) {A T : Type*} [CommRing A] [CommRing T]
    [DeltaRing p.val A] [DeltaRing p.val T] [DeltaRing p.val P]
    (J : Ideal P) (a : P →+* A) (t : P →+* T) (ha : IsDeltaMap p.val a) (ht : IsDeltaMap p.val t)
    (x : J → A) (y : J → T) :
    ∃ (G : Subring (A × T)) (_ : DeltaRing p.val G) (c : P →+* G) (b : J → G),
      IsDeltaMap p.val c ∧
      IsDeltaMap p.val ((RingHom.fst A T).comp G.subtype) ∧
      IsDeltaMap p.val ((RingHom.snd A T).comp G.subtype) ∧
      (∀ r, (c r).val = (a r, t r)) ∧ (∀ i, (b i).val = (x i, y i)) ∧
      ∀ H : Subring G, (∀ r, c r ∈ H) → (∀ i, b i ∈ H) →
        (∀ z ∈ H, delta p.val z ∈ H) → ∀ z, z ∈ H := by
  let _ : DeltaRing p.val (A × T) :=
    { delta := fun z => (delta p.val z.1, delta p.val z.2)
      delta_zero := Prod.ext delta_zero delta_zero
      delta_one := Prod.ext delta_one delta_one
      delta_add := fun z w => Prod.ext
        ((delta_add z.1 w.1).trans (congrArg (_ + ·) (map_addCorrection (p := p.val)
          (RingHom.fst A T) z w).symm))
        ((delta_add z.2 w.2).trans (congrArg (_ + ·) (map_addCorrection (p := p.val)
          (RingHom.snd A T) z w).symm))
      delta_mul := fun z w => Prod.ext (delta_mul z.1 w.1) (delta_mul z.2 w.2) }
  let u (i : J) := (x i, y i)
  let j := a.prod t
  have hj : IsDeltaMap p.val j := ⟨fun r => Prod.ext (ha.map_delta r) (ht.map_delta r)⟩
  let v (i : J × ℕ) := (delta p.val)^[i.2] (u i.1)
  let E := eval₂Hom j v
  let G := E.range
  have hg (r) : j r ∈ G := ⟨C r, eval₂Hom_C ..⟩
  have hv (i) : v i ∈ G := ⟨X i, eval₂Hom_X' ..⟩
  have hd : ∀ z ∈ G, delta p.val z ∈ G := by
    refine delta_mem_evaluation p j hj v (fun i => ?_)
    rw [show delta p.val (v i) = v (i.1, i.2 + 1) from (Function.iterate_succ_apply' ..).symm]
    exact hv _
  let _ := subring G hd
  let b (i : J) : G := ⟨u i, hv (i, 0)⟩
  refine ⟨G, inferInstance, j.codRestrict G hg, b, hj.codRestrict G hd hg,
    ⟨fun z => congrArg Prod.fst (coe_delta_subring G hd z)⟩,
    ⟨fun z => congrArg Prod.snd (coe_delta_subring G hd z)⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  intro H Hc Hb Hd
  have hvH (i : J) (n : ℕ) : (⟨v (i, n), hv (i, n)⟩ : G) ∈ H := by
    induction n with
    | zero => exact Hb i
    | succ n ih =>
      have he : (⟨v (i, n + 1), hv (i, n + 1)⟩ : G) = delta p.val (⟨v (i, n), hv (i, n)⟩ : G) :=
        Subtype.ext ((Function.iterate_succ_apply' (delta p.val) n (u i)).trans
          (coe_delta_subring G hd ⟨v (i, n), hv (i, n)⟩).symm)
      rw [he]
      exact Hd _ ih
  rintro ⟨_, f, rfl⟩
  change E.rangeRestrict f ∈ H
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [show E.rangeRestrict (C r) = j.codRestrict G hg r from Subtype.ext (eval₂Hom_C ..)]
    exact Hc _
  | add f g hf hg => rw [map_add]; exact H.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, show E.rangeRestrict (X i) = (⟨v i, hv i⟩ : G) from Subtype.ext (eval₂Hom_X' ..)]
    exact H.mul_mem hf (hvH _ _)

private theorem fraction_h_delta_stable [Algebra S P] (L : Ambient P) (p : Nat.Primes) :
    letI := L.deltaRing p
    delta p.val (algebraMap S P h) ∈ Ideal.span {algebraMap S P h} := by
  let := L.deltaRing p
  let q := algebraMap S P Polynomial.X
  let t := algebraMap S P h
  have hqt : q = t + 1 := by dsimp [q, t, h]; rw [map_sub, map_one, sub_add_cancel]
  have hf : frobenius p.val P q = q ^ p.val :=
    (L.frobenius_deltaRing p q).trans (L.adams_q _ p.property.ne_zero)
  have hd : delta p.val q = 0 := (L.prime_regular p).left (by
    change (p.val : P) * delta p.val q = (p.val : P) * 0
    rw [mul_zero, ← frobenius_sub_pow, hf, sub_self])
  rw [hqt, delta_add, delta_one, add_zero] at hd
  change delta p.val t ∈ Ideal.span {t}
  rw [eq_neg_of_add_eq_zero_left hd]
  exact (Ideal.span {t}).neg_mem (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self t))

private theorem factor_parameter_kernel (U : ToricPresentation e R) (p : Nat.Primes) :
    let F := U.primeFactor p
    let i := algebraMap P[e] F
    ∀ a, i a ∈ Ideal.span {i (algebraMap S P[e] h)} → a ∈ Ideal.span {algebraMap S P[e] h} := by
  intro F i a ha
  let M := U.denoms p
  let B := Localization M
  let j := algebraMap P[e] B
  let t := algebraMap S P[e] h
  let π := Ideal.Quotient.mk (Ideal.span {t})
  have : Module.Flat ℤ (red(P[e])) := chart_special_flat P[e]
  have : HasUniqueDiv (red(P[e])) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have hm : j a ∈ (Ideal.span {t}).map j := by
    rw [Ideal.map_span, Set.image_singleton]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
    exact Ideal.mem_span_singleton.mpr ⟨(U.Ef U.J p).val b, congrArg (U.Ef U.J p).val hb⟩
  obtain ⟨s, hs, hs'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B _ a).mp hm
  have hreg := factor_denominator_regular U.toAmbient p π
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) s hs
  have he : π (s * a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hs'
  rw [map_mul] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((mul_cancel_left_mem_nonZeroDivisors hreg).mp
    (he.trans (mul_zero _).symm))

private theorem factor_regular (U : ToricPresentation e R) (p : Nat.Primes) :
    let i := algebraMap P[e] (U.primeFactor p)
    IsRegular (i (algebraMap S P[e] h)) ∧ IsRegular (i (algebraMap S P[e] (qInt p.val))) := by
  intro i
  let B := Localization (U.denoms p)
  have : Module.Flat P[e] B := IsLocalization.flat _ (U.denoms p)
  have : Module.Flat S B := Module.Flat.trans S P[e] B
  have hh : IsRegular h := IsRegular.of_ne_zero (by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ))
  have hj : IsRegular (algebraMap P[e] B (algebraMap S P[e] h)) := by
    rw [← IsScalarTower.algebraMap_apply S P[e] B]
    apply isLeftRegular_iff_isRegular.mp
    simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using
      Module.Flat.isSMulRegular_of_isRegular (M := B) hh
  have ht : algebraMap S P[e] (qInt p.val) ∈ U.denoms p :=
    (le_sup_right : Submonoid.closure _ ≤ U.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)
  have hu := IsLocalization.map_units B (⟨_, ht⟩ : U.denoms p)
  exact ⟨isLeftRegular_iff_isRegular.mp fun _ _ he => Subtype.ext
      (hj.left (congrArg (U.Ef U.J p).val he)),
    isLeftRegular_iff_isRegular.mp fun _ _ he => Subtype.ext
      (hu.isRegular.left (congrArg (U.Ef U.J p).val he))⟩

private theorem factor_generated (U : ToricPresentation e R) (p : Nat.Primes) :
    letI := U.primeFactorDelta p
    let F := U.primeFactor p
    ∀ H : Subring F, (∀ x, algebraMap P[e] F x ∈ H) →
      (∀ x : U.J, U.fractionGenerator U.J p x x.property 0 ∈ H) →
      (∀ z ∈ H, delta p.val z ∈ H) → ∀ z, z ∈ H := by
  let _ := U.primeFactorDelta p
  let _ := U.localizationDelta p
  intro F H hC hb hd
  rintro ⟨z, hz⟩
  refine Algebra.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : U.Ef U.J p) ∈ H) ?_ hC ?_ ?_ hz
  · rintro _ ⟨x, hx, n, rfl⟩
    change U.fractionGenerator U.J p x hx n ∈ H
    induction n with
    | zero => exact hb ⟨x, hx⟩
    | succ n ih =>
      have he : U.fractionGenerator U.J p x hx (n + 1) = delta p.val (U.fractionGenerator U.J p x hx n) :=
        Subtype.ext ((Function.iterate_succ_apply' (U.localizationDelta p).delta n (U.fraction p x)).trans
          (coe_delta_subring (U.Ef U.J p).toSubring (U.delta_mem_Ef U.J p) (U.fractionGenerator U.J p x hx n)).symm)
      rw [he]
      exact hd _ ih
  · exact fun _ _ _ _ ha hb => H.add_mem ha hb
  · exact fun _ _ _ _ ha hb => H.mul_mem ha hb

private theorem factor_initial_relation (U : ToricPresentation e R) (p : Nat.Primes)
    (x : U.J) :
    let i := algebraMap P[e] (U.primeFactor p)
    let b : U.primeFactor p := U.fractionGenerator U.J p x x.property 0
    i (algebraMap S P[e] (qInt p.val)) * b =
      i (U.lambda.adams p.val x) := by
  apply Subtype.ext
  change algebraMap P[e] (Localization (U.denoms p)) (algebraMap S P[e] (qInt p.val)) *
    U.fraction p x = algebraMap P[e] (Localization (U.denoms p)) (U.lambda.adams p.val x)
  rw [Ambient.fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' (Localization (U.denoms p)) _ _

-- If an element of the graph projects to zero, it is divisible by h
-- inside the kernel. Its second coordinate therefore vanishes by separation.
private theorem descend_graph {F T : Type*} [CommRing F] [CommRing T] (p : Nat.Primes)
    [DeltaRing p.val F] [DeltaRing p.val T] [DeltaRing p.val Q]
    (f : Q →+* F) (g : Q →+* T) (hf : IsDeltaMap p.val f) (hg : IsDeltaMap p.val g)
    (hs : Function.Surjective f) (u : Q) (hr : IsRegular (f u))
    (hd : ∀ z, f z = 0 → u ∣ z)
    (I : Ideal T) (hi : g u ∈ I) (hcomp : IsAdicComplete I T) :
    ∃ l : F →+* T, IsDeltaMap p.val l ∧ l.comp f = g := by
  have hpow (n : ℕ) (z : Q) (hz : f z = 0) : g z ∈ I ^ n := by
    induction n generalizing z with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      obtain ⟨y, rfl⟩ := hd z hz
      rw [map_mul] at hz
      have hy : f y = 0 := hr.left (hz.trans (mul_zero _).symm)
      rw [map_mul, pow_succ']
      exact Ideal.mul_mem_mul hi (ih y hy)
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    intro z hz
    apply IsHausdorff.haus' (I := I) (M := T)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    exact hpow n z hz
  let l := f.liftOfSurjective hs ⟨g, hker⟩
  have hl (z) : l (f z) = g z := f.liftOfSurjective_comp_apply hs ⟨g, hker⟩ z
  refine ⟨l, ⟨fun z => ?_⟩, RingHom.ext hl⟩
  obtain ⟨y, rfl⟩ := hs z
  rw [← hf.map_delta, hl, hl, hg.map_delta]

private theorem dense_delta_lift (U : ToricPresentation e R) (p : Nat.Primes)
    {T : Type*} [CommRing T] [DeltaRing p.val T] (t : P[e] →+* T)
    (ht : letI := U.toAmbient.deltaRing p
          IsDeltaMap p.val t)
    (I : Ideal T) (hi : t (algebraMap S P[e] h) ∈ I) (hc : IsAdicComplete I T)
    (hr : IsRegular (t (algebraMap S P[e] (qInt p.val))))
    (hy : ∀ x : U.J, t (algebraMap S P[e] (qInt p.val)) ∣ frobenius p.val T (t x)) :
    letI := U.primeFactorDelta p
    ∃ l : U.primeFactor p →+* T, IsDeltaMap p.val l ∧
      ∀ a, l (algebraMap P[e] (U.primeFactor p) a) = t a := by
  let _ := U.primeFactorDelta p
  let _ := U.toAmbient.deltaRing p
  let F := U.primeFactor p
  let i := algebraMap P[e] F
  let d := algebraMap S P[e] (qInt p.val)
  let u := algebraMap S P[e] h
  let x (r : U.J) : F := U.fractionGenerator U.J p r r.property 0
  have hx (r : U.J) : frobenius p.val F (i r) = i d * x r := by
    rw [← (envelope_coeff_delta U p).map_frobenius, U.toAmbient.frobenius_deltaRing]
    exact (factor_initial_relation U p r).symm
  choose y hy' using hy
  obtain ⟨G, dG, c, b, hcδ, hf, hg, hc', hb, hgen⟩ := delta_graph p U.J i t
    (envelope_coeff_delta U p) ht x y
  let f := (RingHom.fst F T).comp G.subtype
  let g := (RingHom.snd F T).comp G.subtype
  have hfc (a) : f (c a) = i a := congrArg Prod.fst (hc' a)
  have hgc (a) : g (c a) = t a := congrArg Prod.snd (hc' a)
  have hfb (r) : f (b r) = x r := congrArg Prod.fst (hb r)
  have hgb (r) : g (b r) = y r := congrArg Prod.snd (hb r)
  have he {v w : G} (h₁ : f v = f w) (h₂ : g v = g w) : v = w :=
    Subtype.ext (Prod.ext h₁ h₂)
  have hrel (r : U.J) : frobenius p.val G (c r) = c d * b r := by
    apply he
    · rw [map_mul, hf.map_frobenius, hfc, hfc, hfb, hx]
    · rw [map_mul, hg.map_frobenius, hgc, hgc, hgb, hy']
  obtain ⟨hu, hd⟩ := factor_regular U p
  have hreg : IsRegular (c d) := by
    apply isLeftRegular_iff_isRegular.mp
    intro v w hv
    have h₁ := congrArg f hv
    have h₂ := congrArg g hv
    rw [map_mul, map_mul, hfc] at h₁
    rw [map_mul, map_mul, hgc] at h₂
    exact he (hd.left h₁) (hr.left h₂)
  let π := Ideal.Quotient.mk (Ideal.span {i u})
  have hdiv : ∀ z, f z = 0 → c u ∣ z := by
    have hk (a) : (π.comp f) (c a) = 0 → a ∈ Ideal.span {u} := by
      rw [RingHom.comp_apply, hfc, Ideal.Quotient.eq_zero_iff_mem]
      exact factor_parameter_kernel U p a
    have hz : (π.comp f) (c u) = 0 := by
      rw [RingHom.comp_apply, hfc, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    exact fun z h => graph_kernel_parameter U p c hcδ (fraction_h_delta_stable U.toAmbient p)
      b hrel hreg hgen (π.comp f) hk hz z (by rw [RingHom.comp_apply, h, map_zero])
  have hs : Function.Surjective f := by
    refine factor_generated U p f.range (fun a => ⟨c a, hfc a⟩) (fun r => ⟨b r, hfb r⟩) ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨_, hf.map_delta z⟩
  obtain ⟨l, hl, hl'⟩ := descend_graph p f g hf hg hs (c u) (by rw [hfc]; exact hu) hdiv I
    (by rw [hgc]; exact hi) hc
  exact ⟨l, hl, fun a => (congrArg l (hfc a).symm).trans
    ((RingHom.congr_fun hl' (c a)).trans (hgc a))⟩

/-- Paper: Complete, Corollary I.3.3.2.1, p. 90. The dense factor already
admits an evaluation into an adically complete target if the coefficient
q-integer is regular and divides the Frobenius images of the relations. -/
theorem exists_primeFactorEvaluation (U : ToricPresentation e R) (p : Nat.Primes)
    {T : Type*} [CommRing T] [DeltaRing p.val T] (t : P[e] →+* T)
    (ht : letI := U.toAmbient.deltaRing p
          IsDeltaMap p.val t)
    (I : Ideal T) (hi : t (algebraMap S P[e] h) ∈ I) (hc : IsAdicComplete I T)
    (hr : IsRegular (t (algebraMap S P[e] (qInt p.val))))
    (hy : ∀ x : U.J, t (algebraMap S P[e] (qInt p.val)) ∣ frobenius p.val T (t x)) :
    ∃ l : U.primeFactor p →+* T, ∀ a, l (algebraMap P[e] (U.primeFactor p) a) = t a := by
  obtain ⟨l, _, hl⟩ := dense_delta_lift U p t ht I hi hc hr hy
  exact ⟨l, hl⟩

end DivisionCharts

section EnvelopePairHelpers

open DeltaRing MvPolynomial

private theorem factor_inclusion_delta (U : ToricPresentation e R) (p : Nat.Primes) :
    letI := U.primeFactorDelta p
    letI := U.primeEnvelopeDelta p
    let F := U.primeFactor p
    let j : F →+* U.primeEnvelope p := algebraMap F (AdicCompletion (primeIdeal p F) F)
    IsDeltaMap p.val j := by
  let _ := U.primeFactorDelta p
  let F := U.primeFactor p
  let I := primeIdeal p F
  let _ : DeltaRing p.val (AdicCompletion I F) := DeltaRing.adicCompletion
    (I := I) (show (p.val : F) ∈ I from Ideal.subset_span (Set.mem_insert _ _))
  show IsDeltaMap p.val (algebraMap F (AdicCompletion I F))
  exact ⟨fun x => (delta_adicCompletion_algebraMap
    (I := I) (show (p.val : F) ∈ I from Ideal.subset_span (Set.mem_insert _ _)) x).symm⟩

-- Iterated p-divisions lift into any q-PD ideal containing the initial
-- element and h. Cancellation takes place in the source modulo h.
private theorem divisions_in_pair {D : Type*} [CommRing D] (p : Nat.Primes) [DeltaRing p.val D]
    (q u : D) (hu : u = q - 1)
    (hr : ∀ x y : D, (p.val : D) * x = u * y → u ∣ x)
    (L : Ideal D) (hpre : L ≤ QCrys.frobeniusPreimageIdeal p.val q)
    (hγ : ∀ x ∈ L, QCrys.gamma p.val q x ∈ L)
    (w : ℕ → D ⧸ Ideal.span {u})
    (hw : ∀ n, w n ^ p.val = p.val * w (n + 1))
    (h₀ : ∃ x ∈ L, Ideal.Quotient.mk _ x = w 0) :
    ∀ n, ∃ x ∈ L, Ideal.Quotient.mk _ x = w n := by
  let B := D ⧸ Ideal.span {u}
  let π := Ideal.Quotient.mk (Ideal.span {u})
  have hq : π q = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub, ← hu]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have ht : π (QCrys.qInteger q p.val) = (p.val : B) := by
    simp only [QCrys.qInteger_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_one]
  have hinj : Function.Injective ((p.val : B) * ·) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    have he : π ((p.val : D) * (a - b)) = 0 := by
      rw [map_mul, map_natCast, map_sub, mul_sub, sub_eq_zero]
      exact hab
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
    exact hr _ y hy
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    obtain ⟨x, hx, he⟩ := ih
    refine ⟨_, hγ x hx, hinj ?_⟩
    have hm := congrArg π (QCrys.pAnalog_mul_gamma (hpre hx))
    rw [map_mul, map_add, ht, frobenius_apply, map_add, map_pow, map_mul, map_natCast, mul_add] at hm
    change (p.val : B) * π (QCrys.gamma p.val q x) = (p.val : B) * w (n + 1)
    rw [← hw, ← he]
    exact add_right_cancel hm

-- Reduction modulo h leaves only the iterated p-divisions to adjoin.
private theorem envelope_special_generators (U : ToricPresentation e R) (p : Nat.Primes) :
    let F := U.primeFactor p
    let D := U.primeEnvelope p
    let j : F →+* D := algebraMap F (AdicCompletion (primeIdeal p F) F)
    let i := algebraMap P[e] D
    let I := Ideal.span {parameter D}
    let π := Ideal.Quotient.mk I
    ∃ w : U.J → ℕ → D ⧸ I, (∀ x, w x 0 = π (i x)) ∧
      (∀ x n, w x n ^ p.val = p.val * w x (n + 1)) ∧
      ∀ z : F, π (j z) ∈ (eval₂Hom (π.comp i) (fun t : U.J × ℕ => w t.1 (t.2 + 1))).range := by
  let _ := U.primeEnvelopeDelta p
  let _ := U.toAmbient.deltaRing p
  let _ := U.primeFactorDelta p
  intro F D j i
  let q := i (algebraMap S P[e] Polynomial.X)
  let u := parameter D
  have hu : u = q - 1 := by simp only [u, q, i, parameter, h, map_sub, map_one]
  intro I π
  let B := D ⧸ I
  have hi : IsDeltaMap p.val i := (factor_inclusion_delta U p).comp (envelope_coeff_delta U p)
  have hs : ∀ y ∈ I, delta p.val y ∈ I := by
    rw [forall_delta_mem_span_iff]
    rintro _ ⟨⟩
    change delta p.val (i (algebraMap S P[e] h)) ∈ I
    rw [← hi.map_delta]
    exact Ideal.mem_span_singleton.mpr (map_dvd i
      (Ideal.mem_span_singleton.mp (fraction_h_delta_stable U.toAmbient p)))
  let _ := quotient _ hs
  have hπ : IsDeltaMap p.val π := isDeltaMap_quotient_mk hs
  let c := π.comp i
  let b (x : U.J) : B := π (j (U.fractionGenerator U.J p x x.property 0))
  have hbase (x : U.J) : frobenius p.val B (c x) = p.val * b x := by
    have hq : π q = 1 := by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, ← hu]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have ht : c (algebraMap S P[e] (qInt p.val)) = (p.val : B) := by
      have he : c (algebraMap S P[e] Polynomial.X) = 1 := hq
      simp only [qInt_eq_sum, map_sum, map_pow, he, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_one]
    have hm := factor_initial_relation U p x
    rw [← (hπ.comp hi).map_frobenius, U.toAmbient.frobenius_deltaRing, ← ht]
    exact (congrArg (π.comp j) hm.symm).trans (map_mul (π.comp j) _ _)
  obtain ⟨w, h₀, hw, hb, hd⟩ := generate_divisions p c (hπ.comp hi) (fun x : U.J => x.val) b hbase
  let G := eval₂Hom c (fun t : U.J × ℕ => w t.1 (t.2 + 1))
  refine ⟨w, h₀, hw, fun z => ?_⟩
  refine factor_generated U p (G.range.comap (π.comp j)) (fun a => ?_) hb ?_ z
  · change c a ∈ G.range
    exact ⟨C a, eval₂Hom_C ..⟩
  · intro y hy
    rw [Subring.mem_comap, (hπ.comp (factor_inclusion_delta U p)).map_delta]
    exact hd _ hy

private theorem polynomial_mod_pair (U : ToricPresentation e R) (p : Nat.Primes)
    (hr : ∀ x y : U.primeEnvelope p, (p.val : U.primeEnvelope p) * x =
      parameter (U.primeEnvelope p) * y → parameter (U.primeEnvelope p) ∣ x) :
    letI := U.primeEnvelopeDelta p
    let F := U.primeFactor p
    let D := U.primeEnvelope p
    let j : F →+* D := algebraMap F (AdicCompletion (primeIdeal p F) F)
    let i := algebraMap P[e] D
    let q := i (algebraMap S P[e] Polynomial.X)
    ∀ L : Ideal D, U.toPresentation.a.map i ≤ L →
      L ≤ QCrys.frobeniusPreimageIdeal p.val q →
      (∀ x ∈ L, QCrys.gamma p.val q x ∈ L) →
      ∀ z : F, ∃ a : P[e], j z - i a ∈ L := by
  let _ := U.primeEnvelopeDelta p
  intro F D j i q L hL hpre hγ z
  let u := parameter D
  have hu : u = q - 1 := by simp only [u, q, i, parameter, h, map_sub, map_one]
  let I := Ideal.span {u}
  let π := Ideal.Quotient.mk I
  obtain ⟨w, h₀, hw, hgen⟩ := envelope_special_generators U p
  let c := π.comp i
  let G := eval₂Hom c (fun t : U.J × ℕ => w t.1 (t.2 + 1))
  have hJ (x : U.J) : i x ∈ L :=
    hL (Ideal.mem_map_of_mem i (Ideal.mem_sup_left x.property))
  have hmem (x : U.J) (n) : ∃ y ∈ L, π y = w x n :=
    divisions_in_pair p q u hu hr L hpre hγ (w x) (hw x) ⟨_, hJ x, (h₀ x).symm⟩ n
  have hIL : I ≤ L := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact hL (Ideal.mem_map_of_mem i (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  let r := Ideal.quotientMap L (RingHom.id D) (show I ≤ L.comap (RingHom.id D) from hIL)
  let φ := r.comp c
  have hm (x : U.J) (n) : r (w x n) = 0 := by
    obtain ⟨y, hy, he⟩ := hmem x n
    rw [← he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hpoly : r (π (j z)) ∈ φ.range := by
    obtain ⟨v, hv⟩ := hgen z
    rw [← hv]
    clear hv
    induction v using MvPolynomial.induction_on with
    | C a => rw [show G (C a) = c a from eval₂Hom_C ..]; exact ⟨a, rfl⟩
    | add a b ha hb => rw [map_add, map_add]; exact φ.range.add_mem ha hb
    | mul_X a t _ =>
      rw [map_mul, show G (X t) = w t.1 (t.2 + 1) from eval₂Hom_X' .., map_mul, hm, mul_zero]
      exact φ.range.zero_mem
  obtain ⟨a, ha⟩ := hpoly
  exact ⟨a, Ideal.Quotient.eq.mp ha.symm⟩

-- Approximate in the dense factor, reduce to a polynomial, then lift
-- its p-divisibility in the special fibre back to the polynomial ring.
private theorem pair_approximation {P D B T : Type*} [CommRing P] [CommRing D] [CommRing B]
    [CommRing T] (p : Nat.Primes) (i : P →+* D) (u : D) (α : P →+* B) (hs : Function.Surjective α)
    (a : D →+* AdicCompletion (Ideal.span {(p.val : B)}) B)
    (ha : ∀ x, a (i x) = algebraMap B _ (α x)) (hu : a u = 0)
    (g : D →+* T) (K I : Ideal T) (hI : Ideal.span {(p.val : D), u} ≤ I.comap g)
    (hcl : (⨅ n : ℕ, K ⊔ I ^ n) = K)
    (hker : ∀ x, α x = 0 → g (i x) ∈ K)
    (happrox : ∀ z : D, ∀ n : ℕ, ∃ y : D, z - y ∈ Ideal.span {(p.val : D), u} ^ n ∧
      ∃ x : P, y - i x ∈ RingHom.ker a ⊓ K.comap g) :
    RingHom.ker a ≤ K.comap g := by
  let J : Ideal B := Ideal.span {(p.val : B)}
  let j := algebraMap B (AdicCompletion J B)
  have hJ : Ideal.span {(p.val : D), u} ≤ (J.map j).comap a := by
    rw [Ideal.span_le, Set.pair_subset_iff]
    constructor
    · change a (p.val : D) ∈ J.map j
      rw [map_natCast, ← map_natCast j]
      exact Ideal.mem_map_of_mem j (Ideal.mem_span_singleton_self _)
    · change a u ∈ J.map j
      rw [hu]
      exact Ideal.zero_mem _
  intro z hz
  change a z = 0 at hz
  change g z ∈ K
  rw [← hcl, Ideal.mem_iInf]
  intro n
  obtain ⟨y, hy, x, hx, hx'⟩ := happrox z n
  have hα : α x ∈ J ^ n := by
    have hm := Ideal.map_mem_pow_of_le_comap a hJ hy
    change a (y - i x) = 0 at hx
    rw [map_sub, sub_eq_zero, ha] at hx
    rw [map_sub, hz, zero_sub, neg_mem_iff, hx, ← Ideal.map_pow] at hm
    exact (AdicCompletion.algebraMap_mem_map_pow_iff (I := J) n).mp hm
  rw [Ideal.span_singleton_pow] at hα
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hα
  obtain ⟨b, rfl⟩ := hs v
  have hb := hker (x - (p.val : P) ^ n * b) (by rw [map_sub, map_mul, map_pow, map_natCast, hv, sub_self])
  have hp : (p.val : T) ∈ I := by
    rw [← map_natCast g]
    exact hI (Ideal.subset_span (Set.mem_insert _ _))
  have hpow : g (i ((p.val : P) ^ n * b)) ∈ I ^ n := by
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)
  have hix : g (i x) ∈ K ⊔ I ^ n := by
    rw [map_sub, map_sub] at hb
    exact (sub_add_cancel (g (i x)) (g (i ((p.val : P) ^ n * b)))) ▸ Ideal.add_mem _ (Ideal.mem_sup_left hb) (Ideal.mem_sup_right hpow)
  have hgy : g y ∈ K ⊔ I ^ n := by
    change g (y - i x) ∈ K at hx'
    rw [map_sub] at hx'
    exact (sub_add_cancel (g y) (g (i x))) ▸ Ideal.add_mem _ (Ideal.mem_sup_left hx') hix
  have hgz := Ideal.map_mem_pow_of_le_comap g hI hy
  rw [map_sub] at hgz
  exact (sub_add_cancel (g z) (g y)) ▸ Ideal.add_mem _ (Ideal.mem_sup_right hgz) hgy

private theorem special_kernel_mem (U : ToricPresentation e R) (x : P[e])
    (hx : (Ideal.Quotient.mk (Ideal.span {algebraMap S R h})) (U.ε x) = 0) :
    x ∈ U.toPresentation.a := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp
    (show U.ε x ∈ Ideal.span {algebraMap S R h} from Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨z, rfl⟩ := U.onto y
  have hz : x - algebraMap S P[e] h * z ∈ U.J := by
    change U.ε (x - algebraMap S P[e] h * z) = 0
    rw [map_sub, map_mul, U.ε.commutes, hy, sub_self]
  rw [Presentation.a]
  exact (sub_add_cancel x (algebraMap S P[e] h * z)) ▸ Ideal.add_mem _ (Ideal.mem_sup_left hz)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

-- Intersect the augmentation kernel with the pullback of the target
-- ideal. This is a q-PD ideal by cancellation of the target q-integer.
private theorem preserves_augmentation (U : ToricPresentation e R) (p : Nat.Primes)
    {T : Type*} [CommRing T] [DeltaRing p.val T] (K : Ideal T)
    (hr : ∀ x y : U.primeEnvelope p, (p.val : U.primeEnvelope p) * x =
      parameter (U.primeEnvelope p) * y → parameter (U.primeEnvelope p) ∣ x) :
    letI := U.primeEnvelopeDelta p
    let D := U.primeEnvelope p
    let i := algebraMap P[e] D
    let q := i (algebraMap S P[e] Polynomial.X)
    ∀ (g : D →+* T), IsDeltaMap p.val g →
      let I := Ideal.span {(p.val : T), g (parameter D)}
      (⨅ n : ℕ, K ⊔ I ^ n) = K →
      IsRegular (QCrys.qInteger (g q) p.val) → K ≤ QCrys.frobeniusPreimageIdeal p.val (g q) →
      (∀ x ∈ K, QCrys.gamma p.val (g q) x ∈ K) → U.toPresentation.a ≤ K.comap (g.comp i) →
      RingHom.ker (U.primeEnvelopeAug p) ≤ K.comap g := by
  let _ := U.primeEnvelopeDelta p
  intro D i q g hg I hcl ht hpre hγ ha
  let aug := U.primeEnvelopeAug p
  let L := RingHom.ker aug ⊓ K.comap g
  obtain ⟨_, hJ, hf, hd, _⟩ := U.primeEnvelope_qPD p
  have hL : U.toPresentation.a.map i ≤ L :=
    le_inf hJ (Ideal.map_le_iff_le_comap.mpr ha)
  have hγL (x) (hx : x ∈ L) : QCrys.gamma p.val q x ∈ L := by
    refine ⟨hd x hx.1, ?_⟩
    have he := congrArg g (QCrys.pAnalog_mul_gamma (hf hx.1))
    change g (QCrys.qInteger q p.val * (QCrys.gamma p.val q x + delta p.val x)) =
      g (frobenius p.val D x) at he
    rw [map_mul, QCrys.map_qInteger, map_add, hg.map_delta, hg.map_frobenius] at he
    change g (QCrys.gamma p.val q x) ∈ K
    rw [← QCrys.gamma_eq_of_mul_eq ht he]
    exact hγ _ hx.2
  let α : P[e] →+* red(R) := (Ideal.Quotient.mk _).comp U.ε.toRingHom
  have hker (x) (hx : α x = 0) : g (i x) ∈ K := by
    exact ha (special_kernel_mem U x hx)
  have hau : aug (parameter D) = 0 :=
    hJ (Ideal.mem_map_of_mem i (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have hI : primeIdeal p D ≤ I.comap g := by
    rw [primeIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · change g (p.val : D) ∈ I
      rw [map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  refine pair_approximation p i (parameter D) α (Ideal.Quotient.mk_surjective.comp U.onto)
    aug (U.primeEnvelopeAug_algebraMap p) hau g K I hI hcl hker ?_
  intro z n
  let F := U.primeFactor p
  let A := primeIdeal p F
  let j : F →+* D := algebraMap F (AdicCompletion A F)
  have he : A.map j = primeIdeal p D := by
    change (Ideal.span {(p.val : F), parameter F}).map j = Ideal.span {(p.val : D), parameter D}
    rw [Ideal.map_span, Set.image_pair, map_natCast]
    rfl
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (I := A) (Submodule.fg_span (Set.toFinite _)) n z
  refine ⟨j y, ?_, polynomial_mod_pair U p hr L hL (le_trans inf_le_left hf) hγL y⟩
  change z - j y ∈ (primeIdeal p D) ^ n
  rw [← he, ← Ideal.map_pow]
  exact hy

-- Values on the initial fractions are forced by regularity, and those
-- on every iterate by δ-compatibility.
private theorem dense_delta_hom_unique (U : ToricPresentation e R) (p : Nat.Primes)
    {T : Type*} [CommRing T] [DeltaRing p.val T] :
    letI := U.primeFactorDelta p
    ∀ (f g : U.primeFactor p →+* T), IsDeltaMap p.val f → IsDeltaMap p.val g →
      (∀ x : P[e], f (algebraMap P[e] (U.primeFactor p) x) = g (algebraMap P[e] (U.primeFactor p) x)) →
      IsRegular (f (algebraMap P[e] (U.primeFactor p) (algebraMap S P[e] (qInt p.val)))) → f = g := by
  let _ := U.primeFactorDelta p
  intro f g hf hg hcoeff hreg
  refine RingHom.ext fun z => factor_generated U p (f.eqLocus g) hcoeff ?_ ?_ z
  · intro x
    let i := algebraMap P[e] (U.primeFactor p)
    let t := algebraMap S P[e] (qInt p.val)
    let b : U.primeFactor p := U.fractionGenerator U.J p x x.property 0
    have hmul : i t * b = i (U.lambda.adams p.val x) := factor_initial_relation U p x
    apply hreg.left
    change f (i t) * f b = f (i t) * g b
    rw [← map_mul f, hcoeff t, ← map_mul g, hmul, hcoeff]
  · intro y hy
    rw [RingHom.mem_eqLocus, hf.map_delta, hg.map_delta, RingHom.mem_eqLocus.mp hy]

private theorem universal_unique (U : ToricPresentation e R) (p : Nat.Primes)
    {T : Type*} [CommRing T] [DeltaRing p.val T] :
    letI := U.primeEnvelopeDelta p
    ∀ (f g : U.primeEnvelope p →+* T), DeltaRing.IsDeltaMap p.val f → DeltaRing.IsDeltaMap p.val g →
      (∀ x : P[e], f (algebraMap P[e] (U.primeEnvelope p) x) = g (algebraMap P[e] (U.primeEnvelope p) x)) →
      IsRegular (f (algebraMap P[e] (U.primeEnvelope p) (algebraMap S P[e] (qInt p.val)))) →
      IsAdicComplete (Ideal.span {(p.val : T), f (parameter (U.primeEnvelope p))}) T → f = g := by
  let _ := U.primeEnvelopeDelta p
  intro f g hf hg he hr hcomp
  let F := U.primeFactor p
  let I := primeIdeal p F
  let j := algebraMap F (AdicCompletion I F)
  let f' : AdicCompletion I F →+* T := f
  let g' : AdicCompletion I F →+* T := g
  let _ := U.primeFactorDelta p
  have hj := factor_inclusion_delta U p
  have hfg : f'.comp j = g'.comp j := dense_delta_hom_unique U p _ _ (hf.comp hj) (hg.comp hj) he hr
  let J : Ideal T := Ideal.span {(p.val : T), f (parameter (U.primeEnvelope p))}
  have hm : I.map j ≤ J.comap f' := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_le_iff_le_comap]
    change Ideal.span {(p.val : F), parameter F} ≤ _
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · change f' (j (p.val : F)) ∈ J
      rw [map_natCast j, map_natCast f']
      exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  show f' = g'
  refine AdicCompletion.ringHom_ext (J := J) (I := I) (Submodule.fg_span (Set.toFinite _)) hm ?_ hfg
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← hfg, ← Ideal.map_map, Ideal.map_le_iff_le_comap]
  exact hm

private theorem extend_dense_delta {A T : Type*} [CommRing A] [CommRing T]
    {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p T] (I : Ideal A) (J : Ideal T)
    (hI : I.FG) (hpI : (p : A) ∈ I) (hpJ : (p : T) ∈ J)
    (hcomplete : IsAdicComplete J T)
    (g₀ : A →+* T) (hg₀ : DeltaRing.IsDeltaMap p g₀) (hg₀I : I.map g₀ ≤ J) :
    letI := DeltaRing.adicCompletion hpI
    ∃ g : AdicCompletion I A →+* T, DeltaRing.IsDeltaMap p g ∧
      g.comp (algebraMap A (AdicCompletion I A)) = g₀ := by
  let _ := DeltaRing.adicCompletion hpI
  let j := algebraMap A (AdicCompletion I A)
  let g := AdicCompletion.liftOfComplete (I := I) g₀ hg₀I
  have hj (a : A) : g (j a) = g₀ a := AdicCompletion.liftOfComplete_of g₀ hg₀I a
  have hgI : I.map j ≤ J.comap g := by
    have he : g.comp j = g₀ := RingHom.ext hj
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he]
    exact hg₀I
  have hjδ : DeltaRing.IsDeltaMap p j :=
    ⟨fun a => (DeltaRing.delta_adicCompletion_algebraMap hpI a).symm⟩
  have hp : (p : AdicCompletion I A) ∈ I.map j := by
    rw [← map_natCast j]
    exact Ideal.mem_map_of_mem j hpI
  have hgδ : DeltaRing.IsDeltaMap p g := by
    refine ⟨fun x => sub_eq_zero.mp ?_⟩
    apply IsHausdorff.haus' (I := J) (M := T)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hI (n + 1) x
    rw [Ideal.map_pow] at ha
    have h1 := Ideal.map_mem_pow_of_le_comap g hgI (DeltaRing.delta_sub_delta_mem_pow hp ha)
    have h2raw := Ideal.map_mem_pow_of_le_comap g hgI ha
    rw [map_sub] at h2raw
    have h2 := DeltaRing.delta_sub_delta_mem_pow hpJ h2raw
    rw [map_sub, ← hjδ.map_delta, hj, hg₀.map_delta, ← hj] at h1
    have he := (J ^ n).sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at he
  exact ⟨g, hgδ, RingHom.ext hj⟩

private theorem envelope_over_coeff_iff (U : ToricPresentation e R) (p : Nat.Primes)
    {T : Type*} [CommRing T] (a : primeCompletion p (CommAlgCat.of P[e] P[e]) →+* T)
    (g : U.primeEnvelope p →+* T) :
    let coeff := a.comp (algebraMap P[e] (primeCompletion p (CommAlgCat.of P[e] P[e])))
    IsAdicComplete (Ideal.span {(p.val : T), coeff (algebraMap S P[e] h)}) T →
      (g.comp (primeCompletionMap p (A := CommAlgCat.of P[e] P[e]) (A' := U.primeFactor p)
        (Algebra.ofId P[e] (U.primeFactor p))).toRingHom = a ↔
       ∀ x, g (algebraMap P[e] (U.primeEnvelope p) x) = coeff x) := by
  intro coeff hc
  let A := CommAlgCat.of P[e] P[e]
  let F := U.primeFactor p
  let J := primeIdeal p A
  let j := algebraMap A (AdicCompletion J A)
  let I := Ideal.span {(p.val : T), coeff (algebraMap S P[e] h)}
  let f : AdicCompletion J A →+* T :=
    g.comp (primeCompletionMap p (A := A) (A' := F) (Algebra.ofId P[e] F)).toRingHom
  let a' : AdicCompletion J A →+* T := a
  have hfj (x : P[e]) : f (j x) = g (algebraMap P[e] (U.primeEnvelope p) x) := by
    change g (AdicCompletion.mapₐ (Algebra.ofId P[e] F) _ (AdicCompletion.of _ P[e] x)) = _
    rw [AdicCompletion.mapₐ_of]
    rfl
  constructor
  · intro he x
    exact (hfj x).symm.trans (RingHom.congr_fun he (j x))
  · intro he
    have hj : f.comp j = a'.comp j := RingHom.ext fun x => (hfj x).trans (he x)
    have hm : J.map j ≤ I.comap a' := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_le_iff_le_comap]
      change Ideal.span {(p.val : P[e]), algebraMap S P[e] h} ≤ I.comap coeff
      rw [Ideal.span_le, Set.pair_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      change coeff (p.val : P[e]) ∈ I
      rw [map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    show f = a'
    refine AdicCompletion.ringHom_ext (J := I) (I := J) (Submodule.fg_span (Set.toFinite _)) ?_ hm hj
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hj, ← Ideal.map_map, Ideal.map_le_iff_le_comap]
    exact hm

private theorem completed_delta_lift (U : ToricPresentation e R) (p : Nat.Primes)
    {T : Type*} [CommRing T] [DeltaRing p.val T] (t : P[e] →+* T)
    (ht : letI := U.toAmbient.deltaRing p
          IsDeltaMap p.val t)
    (hc : IsAdicComplete (Ideal.span {(p.val : T), t (algebraMap S P[e] h)}) T)
    (hr : IsRegular (t (algebraMap S P[e] (qInt p.val))))
    (hy : ∀ x : U.J, t (algebraMap S P[e] (qInt p.val)) ∣ frobenius p.val T (t x)) :
    letI := U.primeEnvelopeDelta p
    ∃ g : U.primeEnvelope p →+* T, IsDeltaMap p.val g ∧
      ∀ a, g (algebraMap P[e] (U.primeEnvelope p) a) = t a := by
  let _ := U.primeFactorDelta p
  let F := U.primeFactor p
  let I := Ideal.span {(p.val : T), t (algebraMap S P[e] h)}
  have hp : (p.val : T) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hh : t (algebraMap S P[e] h) ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨l, hl, hl'⟩ := dense_delta_lift U p t ht I hh hc hr hy
  have hI : (primeIdeal p F).map l ≤ I := by
    rw [Ideal.map_le_iff_le_comap, primeIdeal, Ideal.span_le, Set.pair_subset_iff]
    constructor
    · change l (p.val : F) ∈ I
      rw [map_natCast]
      exact hp
    · change l (algebraMap P[e] F (algebraMap S P[e] h)) ∈ I
      rw [hl']
      exact hh
  obtain ⟨g, hg, hg'⟩ := extend_dense_delta (primeIdeal p F) I (Submodule.fg_span (Set.toFinite _))
    (Ideal.subset_span (Set.mem_insert _ _)) hp hc l hl hI
  exact ⟨g, hg, fun a => (RingHom.congr_fun hg' (algebraMap P[e] F a)).trans (hl' a)⟩

end EnvelopePairHelpers

/-- Paper: Complete Corollary I.3.3.2.1, p. 90, using Proposition I.3.3.1.1. The completed
factor is the q-PD envelope: a δ-map from the completed polynomial ring taking `(h,J)` into
a closed q-PD ideal extends uniquely to it as a map of pairs. No global regular sequence
generating `J` is assumed. -/
theorem primeEnvelope_universal (T : Type*) [CommRing T] [DeltaRing p.val T] (K : Ideal T)
    (a : primeCompletion p (CommAlgCat.of P[e] P[e]) →+* T)
    (hδ : letI := U.toAmbient.deltaRing p
          letI := primeCompletionDelta p (CommAlgCat.of P[e] P[e])
          DeltaRing.IsDeltaMap p.val a) :
    letI := U.primeEnvelopeDelta p
    let coeff := a.comp (algebraMap P[e] (primeCompletion p (CommAlgCat.of P[e] P[e])))
    let q := coeff (algebraMap S P[e] Polynomial.X)
    let I := Ideal.span {(p.val : T), coeff (algebraMap S P[e] h)}
    IsAdicComplete I T → (⨅ n : ℕ, K ⊔ I ^ n) = K →
      IsRegular (QCrys.qInteger q p.val) → K ≤ QCrys.frobeniusPreimageIdeal p.val q →
      (∀ x ∈ K, QCrys.gamma p.val q x ∈ K) → U.toPresentation.a ≤ K.comap coeff →
      ∃! g : U.primeEnvelope p →+* T, DeltaRing.IsDeltaMap p.val g ∧
        g.comp (primeCompletionMap p (A := CommAlgCat.of P[e] P[e]) (A' := U.primeFactor p)
          (Algebra.ofId P[e] (U.primeFactor p))).toRingHom = a ∧
        RingHom.ker (U.primeEnvelopeAug p) ≤ K.comap g := by
  let _ := U.primeEnvelopeDelta p
  let _ := U.toAmbient.deltaRing p
  let _ := primeCompletionDelta p (CommAlgCat.of P[e] P[e])
  intro coeff q I hc hcl ht hpre hγ ha
  have hcoeff : DeltaRing.IsDeltaMap p.val coeff := by
    refine ⟨fun x => ?_⟩
    let A := CommAlgCat.of P[e] P[e]
    let J := primeIdeal p A
    let _ : DeltaRing p.val (AdicCompletion J A) := DeltaRing.adicCompletion
      (I := J) (show (p.val : A) ∈ J from Ideal.subset_span (Set.mem_insert _ _))
    have hj : DeltaRing.IsDeltaMap p.val (algebraMap A (AdicCompletion J A)) :=
      ⟨fun y => (DeltaRing.delta_adicCompletion_algebraMap
        (I := J) (show (p.val : A) ∈ J from Ideal.subset_span (Set.mem_insert _ _)) y).symm⟩
    exact (hδ.comp hj).map_delta x
  have he : coeff (algebraMap S P[e] (qInt p.val)) = QCrys.qInteger q p.val := by
    rw [QCrys.qInteger_eq_sum, qInt_eq_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow, map_pow]
  have hr : IsRegular (coeff (algebraMap S P[e] (qInt p.val))) := he.symm ▸ ht
  have hy (x : U.J) : coeff (algebraMap S P[e] (qInt p.val)) ∣ DeltaRing.frobenius p.val T (coeff x) := by
    rw [he]
    exact QCrys.mem_frobeniusPreimageIdeal.mp (hpre (ha (Ideal.mem_sup_left x.property)))
  obtain ⟨g, hg, hg'⟩ := completed_delta_lift U p coeff hcoeff hc hr hy
  let i := algebraMap P[e] (U.primeEnvelope p)
  have hgi : g.comp i = coeff := RingHom.ext hg'
  have hpar : g (parameter (U.primeEnvelope p)) = coeff (algebraMap S P[e] h) := hg' _
  refine ⟨g, ⟨hg, (envelope_over_coeff_iff U p a g hc).mpr hg', ?_⟩, ?_⟩
  · apply preserves_augmentation U p K (envelope_joint_regular U p).2 g hg
    · rw [hpar]; exact hcl
    · rw [hg']; exact ht
    · rw [hg']; exact hpre
    · rw [hg']; exact hγ
    · rw [hgi]; exact ha
  · rintro f ⟨hf, hfa, _⟩
    have hf' := (envelope_over_coeff_iff U p a f hc).mp hfa
    exact (universal_unique U p g f hg hf (fun x => (hg' x).trans (hf' x).symm)
      (by rw [hg']; exact hr) (by rw [hpar]; exact hc)).symm

section CompletionDeltaHelper

private theorem envmap_adicCompletion_isDeltaMap {q : ℕ} {A B : Type*}
    [CommRing A] [CommRing B] [DeltaRing q A] [DeltaRing q B]
    {R₀ : Type*} [CommRing R₀] [Algebra R₀ A] [Algebra R₀ B]
    {I : Ideal A} {I' : Ideal B} (hpA : (q : A) ∈ I) (hpB : (q : B) ∈ I')
    (f : A →ₐ[R₀] B) (hf : I ≤ I'.comap f) (hδ : DeltaRing.IsDeltaMap q f.toRingHom) :
    letI := DeltaRing.adicCompletion hpA
    letI := DeltaRing.adicCompletion hpB
    DeltaRing.IsDeltaMap q (AdicCompletion.mapₐ f hf).toRingHom := by
  let _ := DeltaRing.adicCompletion hpA
  let _ := DeltaRing.adicCompletion hpB
  refine ⟨fun x => AdicCompletion.ext_evalₐ fun n => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) x)
  have h1 : AdicCompletion.evalₐ I n (DeltaRing.delta q x) =
      Ideal.Quotient.mk (I ^ n) (DeltaRing.delta q a) := by
    rw [DeltaRing.evalₐ_delta_adicCompletion hpA n x, ← ha, DeltaRing.quotientDelta_mk]
  have h2 : AdicCompletion.evalₐ I' (n + 1) (AdicCompletion.mapₐ f hf x) =
      Ideal.Quotient.mk (I' ^ (n + 1)) (f a) := by
    rw [AdicCompletion.evalₐ_mapₐ, ← ha, Ideal.quotientMap_mk]
    rfl
  change AdicCompletion.evalₐ I' n (AdicCompletion.mapₐ f hf (DeltaRing.delta q x)) =
    AdicCompletion.evalₐ I' n (DeltaRing.delta q (AdicCompletion.mapₐ f hf x))
  rw [AdicCompletion.evalₐ_mapₐ, h1, DeltaRing.evalₐ_delta_adicCompletion hpB n _, h2,
    DeltaRing.quotientDelta_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (I' ^ n)) (hδ.map_delta a)


end CompletionDeltaHelper

section WitnessHelpers

open Crystalline

-- A square-zero PD thickening detects the polynomial coordinate modulo (2,h).
private theorem witness_dual_map (U : ToricPresentation 1 S)
    (hε : U.ε = MvPolynomial.aeval (fun _ : Fin 1 => (0 : S))) :
    ∃ β : U.primeEnvelope ⟨2, Nat.prime_two⟩ →+* DualNumber (ZMod 2),
      β (algebraMap P[1] (U.primeEnvelope ⟨2, Nat.prime_two⟩) (MvPolynomial.X 0)) = DualNumber.eps := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let Q := DualNumber (ZMod 2)
  let fS : S →+* Q := (Int.castRingHom Q).comp (Polynomial.evalRingHom 1)
  let f : P[1] →+* Q := MvPolynomial.eval₂Hom fS (fun _ => DualNumber.eps)
  let π : Q →+* ZMod 2 := (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom
  let I := TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)
  have hf_h : f (algebraMap S P[1] h) = 0 := by
    change MvPolynomial.eval₂Hom fS (fun _ : Fin 1 => DualNumber.eps) (MvPolynomial.C h) = 0
    rw [MvPolynomial.eval₂Hom_C]
    simp only [fS, RingHom.comp_apply, Polynomial.coe_evalRingHom, h, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  have hf_X : f (MvPolynomial.X 0) = DualNumber.eps := MvPolynomial.eval₂Hom_X' fS _ _
  let πS : S →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp (Polynomial.evalRingHom 1)
  have hπ : π.comp f = πS.comp U.ε.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change π (f (MvPolynomial.C s)) = πS (U.ε (MvPolynomial.C s))
      rw [show f (MvPolynomial.C s) = fS s from MvPolynomial.eval₂Hom_C _ _ _, hε,
        MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
      change π ((Polynomial.eval 1 s : ℤ) : Q) = (Polynomial.eval 1 s : ℤ)
      exact map_intCast π _
    · intro i
      have hxi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      change π (f (MvPolynomial.X 0)) = πS (U.ε (MvPolynomial.X 0))
      rw [hf_X, hε, MvPolynomial.aeval_X, map_zero]
      exact DualNumber.fst_eps
  have hJ : U.J ≤ I.comap f := by
    intro x hx
    change π (f x) = 0
    have hx0 : U.ε x = 0 := hx
    exact (RingHom.congr_fun hπ x).trans ((congrArg πS hx0).trans (map_zero πS))
  let P₀ := trunc (CommAlgCat.of P[1] P[1]) 1
  have hk : level (algebraMap P[1] (CommAlgCat.of P[1] P[1]) (algebraMap S P[1] h)) 1 ≤ RingHom.ker f := by
    rw [level, pow_one, Algebra.algebraMap_self_apply, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hf_h
  let f₀ : P₀ →+* Q := Ideal.Quotient.lift _ f hk
  have hf₀ : f₀.comp (algebraMap P[1] P₀) = f := Ideal.Quotient.lift_comp_mk _ f hk
  have hcarries : (U.J.map (algebraMap P[1] P₀)).map f₀ ≤ I := by
    rw [Ideal.map_map, hf₀, Ideal.map_le_iff_le_comap]
    exact hJ
  let Dp := DividedPowerRing.of Q I (@DividedPowers.OfSquareZero.dividedPowers _ _ _
    (Classical.decPred _) (TrivSqZeroExt.kerIdeal_sq (ZMod 2) (ZMod 2)))
  have hbase : (Crystalline.botDPRing P₀).dividedPowers.IsDPMorphism Dp.dividedPowers
      (f₀.comp (RingHom.id P₀)) := by
    refine DividedPowers.IsDPMorphism.on_span _ _ (Ideal.span_empty.symm) ?_ ?_
    · intro x hx; exact (Set.notMem_empty x hx).elim
    · intro n x hx; exact (Set.notMem_empty x hx).elim
  let a := DividedPowers.DPMorphism.mk' hbase
  let t : Crystalline.IdealPair.HomOver
      (Crystalline.IdealPair.Hom.ofRingHom (RingHom.id P₀)
        ((Ideal.map_bot (f := RingHom.id P₀)).le.trans bot_le))
      (Crystalline.IdealPair.Hom.ofDPMorphism a) :=
    ⟨Crystalline.IdealPair.Hom.ofRingHom f₀ hcarries, Crystalline.IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (U.toPresentation.specialEnvelope.homEquiv Dp a).symm t
  have hq : q.val.toRingHom.comp U.toPresentation.specialEnvelope.algebraMap.toRingHom = f₀ := by
    have he := congrArg Subtype.val ((U.toPresentation.specialEnvelope.homEquiv Dp a).apply_symm_apply t)
    rw [U.toPresentation.specialEnvelope.homEquiv_apply] at he
    exact congrArg Crystalline.IdealPair.Hom.toRingHom he
  let φ : U.toPresentation.C →+* Q := q.val.toRingHom
  have hφ (x : P[1]) : φ (algebraMap P[1] U.toPresentation.C x) = f x := by
    change (q.val.toRingHom.comp U.toPresentation.specialEnvelope.algebraMap.toRingHom)
      (algebraMap P[1] P₀ x) = f x
    rw [hq]
    exact RingHom.congr_fun hf₀ x
  let poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P[1]) := ⟨1, ⟨AlgEquiv.refl⟩⟩
  let F := U.primeFactor p
  let g : F →+* Q := φ.comp ((U.toPresentation.localRhoB poly).comp (U.includeFraction U.J p).toRingHom)
  have hg (x : P[1]) : g (algebraMap P[1] F x) = f x := by
    change φ (U.toPresentation.localRhoB poly (U.includeFraction U.J p (algebraMap P[1] F x))) = _
    exact (congrArg (φ.comp (U.toPresentation.localRhoB poly)) ((U.includeFraction U.J p).commutes x)).trans
      ((congrArg φ (U.toPresentation.localRhoB_algebraMap poly x)).trans (hφ x))
  have hI : primeIdeal p F ≤ RingHom.ker g := by
    rw [primeIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · change g (p.val : F) = 0
      rw [map_natCast]
      change (2 : Q) = 0
      apply TrivSqZeroExt.ext
      · change TrivSqZeroExt.fst ((2 : ℕ) : Q) = 0
        exact (TrivSqZeroExt.fst_natCast 2).trans (CharP.cast_eq_zero (ZMod 2) 2)
      · change TrivSqZeroExt.snd ((2 : ℕ) : Q) = 0
        exact TrivSqZeroExt.snd_natCast 2
    · exact (hg _).trans hf_h
  obtain ⟨β, hβ⟩ := Scholze.PrimeAction.extend_quotient (primeIdeal p F) g
    (n := 1) (by rwa [pow_one])
  refine ⟨β, ?_⟩
  exact (hβ (algebraMap P[1] F (MvPolynomial.X 0))).trans ((hg _).trans hf_X)

private theorem witness_aug_nontrivial (U : ToricPresentation 1 S) (p : Nat.Primes) (hp : p.val = 2) :
    RingHom.ker (U.primeEnvelopeAug p) ≠ ⊤ := by
  intro hk
  have h1 : (1 : U.primeEnvelope p) ∈ RingHom.ker (U.primeEnvelopeAug p) := by rw [hk]; trivial
  change U.primeEnvelopeAug p 1 = 0 at h1
  rw [map_one] at h1
  let B := red(S)
  let J : Ideal B := Ideal.span {(p.val : B)}
  let f : S →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp (Polynomial.evalRingHom 1)
  have hf : Ideal.span {algebraMap S S h} ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, Algebra.algebraMap_self_apply]
    simp only [f, RingHom.comp_apply, Polynomial.coe_evalRingHom, h, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  let α : B →+* ZMod 2 := Ideal.Quotient.lift _ f hf
  have hα : J ≤ RingHom.ker α := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hp]
    exact CharP.cast_eq_zero (ZMod 2) 2
  let α' : B ⧸ J ^ 1 →+* ZMod 2 := Ideal.Quotient.lift _ α (by rw [pow_one]; exact hα)
  have hz := congrArg (α'.comp (AdicCompletion.evalₐ J 1).toRingHom) h1
  rw [map_one, map_zero] at hz
  exact one_ne_zero hz

end WitnessHelpers

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Non-vacuity witness for
`primeEnvelope_universal`: for the point presented by `S[X] → S`, `X ↦ 0`, at `p = 2`, the
completed envelope itself is an admissible target (a δ-ring, `(p,h)`-adically complete, with
the augmentation kernel a closed q-PD ideal containing `(h,J)`, `[p]_q` regular, and a
nonzero equation `X` lying in a proper ideal), so the hypotheses of the universal property
are jointly satisfiable. -/
theorem primeEnvelope_universal_witness :
    ∃ U : ToricPresentation 1 S, U.ε (MvPolynomial.X 0) = 0 ∧
      let p : Nat.Primes := ⟨2, Nat.prime_two⟩
      let T := U.primeEnvelope p
      let K := RingHom.ker (U.primeEnvelopeAug p)
      let P₀ := CommAlgCat.of P[1] P[1]
      let a : primeCompletion p P₀ →+* T := (primeCompletionMap p (A := P₀) (A' := U.primeFactor p)
        (Algebra.ofId P[1] (U.primeFactor p))).toRingHom
      let c := a.comp (algebraMap P[1] (primeCompletion p P₀))
      let q := c (algebraMap S P[1] Polynomial.X)
      let I := Ideal.span {(p.val : T), c (algebraMap S P[1] h)}
      letI := U.toAmbient.deltaRing p
      letI := primeCompletionDelta p P₀
      letI := U.primeEnvelopeDelta p
      DeltaRing.IsDeltaMap p.val a ∧ IsAdicComplete I T ∧
        (⨅ n : ℕ, K ⊔ I ^ n) = K ∧ IsRegular (QCrys.qInteger q p.val) ∧
        K ≤ QCrys.frobeniusPreimageIdeal p.val q ∧
        (∀ x ∈ K, QCrys.gamma p.val q x ∈ K) ∧ U.toPresentation.a ≤ K.comap c ∧
        K ≠ ⊤ ∧ c (MvPolynomial.X 0) ≠ 0 := by
  let ev : P[1] →ₐ[S] S := MvPolynomial.aeval (fun _ : Fin 1 => (0 : S))
  have honto : Function.Surjective ev := fun x => ⟨MvPolynomial.C x,
    (MvPolynomial.aeval_C _ x).trans (Algebra.algebraMap_self_apply x)⟩
  obtain ⟨U, hε⟩ := ToricPresentation.exists_of_eval (e := 1) (R := S) inferInstance ev honto
  refine ⟨U, by rw [hε]; exact MvPolynomial.aeval_X _ _, ?_⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let F := U.primeFactor p
  let D := U.primeEnvelope p
  let K := RingHom.ker (U.primeEnvelopeAug p)
  let P₀ := CommAlgCat.of P[1] P[1]
  let a : primeCompletion p P₀ →+* D :=
    (primeCompletionMap p (A := P₀) (A' := F) (Algebra.ofId P[1] F)).toRingHom
  let c := a.comp (algebraMap P[1] (primeCompletion p P₀))
  let _ := U.toAmbient.deltaRing p
  let _ := U.primeFactorDelta p
  let _ := primeCompletionDelta p P₀
  let _ : DeltaRing p.val (primeCompletion p F) := primeCompletionDelta p F
  let _ := U.primeEnvelopeDelta p
  have hc : c = algebraMap P[1] D := RingHom.ext fun x =>
    AdicCompletion.mapₐ_of (Algebra.ofId P[1] F) _ x
  have hδ : DeltaRing.IsDeltaMap p.val a :=
    envmap_adicCompletion_isDeltaMap (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert _ _)) (Algebra.ofId P[1] F) _ (envelope_coeff_delta U p)
  obtain ⟨hq, ha, hpre, hγ, hclosed⟩ := U.primeEnvelope_qPD p
  have hcomp := envelope_joint_complete U p
  obtain ⟨β, hβ⟩ := witness_dual_map U hε
  have hx : algebraMap P[1] D (MvPolynomial.X 0) ≠ 0 := by
    intro hz
    have he := congrArg β hz
    rw [hβ, map_zero] at he
    have h1 := congrArg (TrivSqZeroExt.snd (R := ZMod 2) (M := ZMod 2)) he
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
    exact one_ne_zero h1
  have hK : K ≠ ⊤ := witness_aug_nontrivial U p rfl
  have ha' : U.toPresentation.a ≤ K.comap (algebraMap P[1] D) := Ideal.map_le_iff_le_comap.mp ha
  change DeltaRing.IsDeltaMap p.val a ∧ IsAdicComplete (Ideal.span {(p.val : D), c (algebraMap S P[1] h)}) D ∧
    (⨅ n : ℕ, K ⊔ Ideal.span {(p.val : D), c (algebraMap S P[1] h)} ^ n) = K ∧
    IsRegular (QCrys.qInteger (c (algebraMap S P[1] Polynomial.X)) p.val) ∧
    K ≤ QCrys.frobeniusPreimageIdeal p.val (c (algebraMap S P[1] Polynomial.X)) ∧
    (∀ x ∈ K, QCrys.gamma p.val (c (algebraMap S P[1] Polynomial.X)) x ∈ K) ∧
    U.toPresentation.a ≤ K.comap c ∧ K ≠ ⊤ ∧ c (MvPolynomial.X 0) ≠ 0
  rw [hc]
  exact ⟨hδ, hcomp, hclosed, hq, hpre, hγ, ha', hK, hx⟩

end Envelope

section Maps

variable (U : ToricPresentation e R) (p : Nat.Primes)

/-- The completed base acts on the completed envelope through `S → P → E_p`. -/
def primeEnvelopeBase : Sh →+* U.primeEnvelope p :=
  (AdicCompletion.mapₐ (R := ℤ) (I := Ih) (I' := primeIdeal p (U.primeFactor p))
    ((algebraMap P[e] (U.primeFactor p)).comp (algebraMap S P[e])).toIntAlgHom
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))).toRingHom

/-- On `S` the structure map is the structure map of the envelope as a polynomial algebra. -/
theorem primeEnvelopeBase_of (s : S) :
    U.primeEnvelopeBase p (algebraMap S Sh s) =
      algebraMap P[e] (U.primeEnvelope p) (algebraMap S P[e] s) :=
  AdicCompletion.mapₐ_of _ _ s

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The completed envelope as an algebra over
the completed base. -/
@[expose] def primeEnvelopeOverBase : CommAlgCat.{0} Sh :=
  letI : Algebra Sh (U.primeEnvelope p) := (U.primeEnvelopeBase p).toAlgebra
  CommAlgCat.of Sh (U.primeEnvelope p)

variable {U} {V : ToricPresentation k R'} {W : ToricPresentation l R''}

/-- A map of presentations acts on the single-prime factors by the induced map of fractions. -/
@[expose] def primeFactorMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.primeFactor p →+* V.primeFactor p :=
  (g.localized p).restrict (U.Ef U.J p).toSubring (V.Ef V.J p).toSubring
    fun x hx => g.maps_fraction p ⟨x, hx⟩

/-- On polynomials the map of fractions is the given map. -/
theorem primeFactorMap_algebraMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) : primeFactorMap p g (algebraMap P[e] (U.primeFactor p) x) =
      algebraMap P[k] (V.primeFactor p) (g.toRingHom x) :=
  Subtype.ext (IsLocalization.map_eq (M := U.denoms p) (T := V.denoms p) (g.maps_denoms p) x)

/-- A ring map out of the fractions at `p` is determined on polynomials. -/
private theorem fraction_hom_ext {T : Type} [CommRing T]
    {f f' : Localization (U.denoms p) →+* T}
    (hf : ∀ x : P[e], f (algebraMap P[e] _ x) = f' (algebraMap P[e] _ x)) : f = f' :=
  IsLocalization.ringHom_ext (U.denoms p) (RingHom.ext hf)

private theorem localized_apply (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) :
    g.localized p (algebraMap P[e] _ x) = algebraMap P[k] _ (g.toRingHom x) :=
  IsLocalization.map_eq (M := U.denoms p) (T := V.denoms p) (g.maps_denoms p) x

private theorem mapₐ_eq_self {A : Type} [CommRing A] (I : Ideal A) (f : A →ₐ[ℤ] A)
    (hf : I ≤ I.comap f) (he : ∀ x, f x = x) (x : AdicCompletion I A) :
    AdicCompletion.mapₐ f hf x = x :=
  (AdicCompletion.mapₐ_congr (f₂ := AlgHom.id ℤ A) (hf₂ := le_rfl) he x).trans
    (DFunLike.congr_fun (AdicCompletion.mapₐ_id _) x)

private theorem id_apply (U : ToricPresentation e R) (x : P[e]) :
    (PresentationMap.id U.toAmbient U.J).toRingHom x = x := by
  change (PreLambdaHom.id _).toRingHom x = x
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]

private theorem comp_apply (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g' : PresentationMap V.toAmbient V.J W.toAmbient W.J) (x : P[e]) :
    (g'.comp g).toRingHom x = g'.toRingHom (g.toRingHom x) := by
  change (g'.toPreLambdaHom.comp g.toPreLambdaHom).toRingHom x = _
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]

/-- The induced map of fractions carries `(p,h)` into `(p,h)`. -/
theorem primeFactorMap_ideal (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    primeIdeal p (U.primeFactor p) ≤
      (primeIdeal p (V.primeFactor p)).comap (primeFactorMap p g).toIntAlgHom := by
  rw [primeIdeal, Ideal.span_le]
  rintro x (rfl | rfl)
  · change primeFactorMap p g (p.val : U.primeFactor p) ∈ primeIdeal p (V.primeFactor p)
    rw [map_natCast (primeFactorMap p g) p.val]
    exact Ideal.subset_span (Set.mem_insert (p.val : V.primeFactor p) _)
  · change primeFactorMap p g (algebraMap P[e] (U.primeFactor p) (algebraMap S P[e] h)) ∈
      primeIdeal p (V.primeFactor p)
    rw [primeFactorMap_algebraMap, g.over]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The completed map of envelopes is linear over the completed base. -/
theorem primeEnvelopeMap_base (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (s : Sh) :
    AdicCompletion.mapₐ (primeFactorMap p g).toIntAlgHom (primeFactorMap_ideal p g)
        (U.primeEnvelopeBase p s) = V.primeEnvelopeBase p s := by
  have he : ((primeFactorMap p g).toIntAlgHom).comp
      ((algebraMap P[e] (U.primeFactor p)).comp (algebraMap S P[e])).toIntAlgHom =
        ((algebraMap P[k] (V.primeFactor p)).comp (algebraMap S P[k])).toIntAlgHom :=
    AlgHom.ext fun x => (primeFactorMap_algebraMap p g _).trans
      (congrArg (algebraMap P[k] (V.primeFactor p)) (g.over x))
  refine (DFunLike.congr_fun (AdicCompletion.mapₐ_comp _ _ _ _) s).trans ?_
  exact AdicCompletion.mapₐ_congr (DFunLike.congr_fun he) s

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. A map of presentations induces a map of the
completed envelopes. -/
def primeEnvelopeMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.primeEnvelopeOverBase p ⟶ V.primeEnvelopeOverBase p :=
  CommAlgCat.ofHom (R := Sh) (X := (U.primeEnvelopeOverBase p : Type))
    (Y := (V.primeEnvelopeOverBase p : Type))
    { (AdicCompletion.mapₐ (primeFactorMap p g).toIntAlgHom
        (primeFactorMap_ideal p g)).toRingHom with
      commutes' := primeEnvelopeMap_base p g }

/-- On the dense factor the completed map is the map of fractions. -/
theorem primeEnvelopeMap_of (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : U.primeFactor p) :
    (primeEnvelopeMap p g).hom (AdicCompletion.of (primeIdeal p (U.primeFactor p)) _ x) =
      AdicCompletion.of (primeIdeal p (V.primeFactor p)) _ (primeFactorMap p g x) :=
  AdicCompletion.mapₐ_of _ _ x

section DeltaHelpers

private theorem envmap_localized_isDeltaMap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (p : Nat.Primes) (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    letI := U.toAmbient.localizationDelta p
    letI := V.toAmbient.localizationDelta p
    DeltaRing.IsDeltaMap p.val (g.localized p) := by
  let _ := U.toAmbient.localizationDelta p
  let _ := V.toAmbient.localizationDelta p
  have hp : (p.val : P[k]) ∈ V.toAmbient.denoms p := by
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom P[k]).toMonoidHom ≤
      V.toAmbient.denoms p)
    exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero
      (Int.natCast_ne_zero.mpr p.property.ne_zero), Int.cast_natCast _⟩
  have hu : IsUnit (p.val : Localization (V.toAmbient.denoms p)) := by
    simpa only [map_natCast] using IsLocalization.map_units (Localization (V.toAmbient.denoms p))
      (⟨(p.val : P[k]), hp⟩ : V.toAmbient.denoms p)
  refine (DeltaRing.isDeltaMap_iff_comp_frobenius hu.isRegular (g.localized p)).mpr ?_
  apply RingHom.ext
  intro z
  induction z using Localization.induction_on with
  | H z =>
    obtain ⟨a, s⟩ := z
    have hl (a : P[e]) (s : U.toAmbient.denoms p) : g.localized p (Localization.mk a s) =
        Localization.mk (g.toRingHom a) ⟨g.toRingHom s, g.maps_denoms p s.property⟩ := by
      rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
      exact IsLocalization.map_mk' (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
        («S» := Localization (U.toAmbient.denoms p)) (Q := Localization (V.toAmbient.denoms p))
        (g.maps_denoms p) a s
    have hfr (x : P[e]) : g.toRingHom (@DeltaRing.frobenius p.val _ _ _ (U.toAmbient.deltaRing p) x) =
        @DeltaRing.frobenius p.val _ _ _ (V.toAmbient.deltaRing p) (g.toRingHom x) := by
      rw [U.toAmbient.frobenius_deltaRing, V.toAmbient.frobenius_deltaRing]
      exact g.toPreLambdaHom.map_adams p.val x
    change g.localized p (DeltaRing.frobenius p.val _ (Localization.mk a s)) =
      DeltaRing.frobenius p.val _ (g.localized p (Localization.mk a s))
    rw [U.toAmbient.frobenius_localizationDelta_mk, hl, hl,
      V.toAmbient.frobenius_localizationDelta_mk]
    congr 1
    · exact hfr a
    · exact Subtype.ext (hfr s)

private theorem envmap_factor_isDeltaMap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (p : Nat.Primes) (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    letI := U.primeFactorDelta p
    letI := V.primeFactorDelta p
    DeltaRing.IsDeltaMap p.val (primeFactorMap p g) := by
  let _ := U.toAmbient.localizationDelta p
  let _ := V.toAmbient.localizationDelta p
  let _ := U.primeFactorDelta p
  let _ := V.primeFactorDelta p
  have hU : DeltaRing.IsDeltaMap p.val (U.toAmbient.Ef U.J p).val.toRingHom :=
    DeltaRing.isDeltaMap_subtype_subring (U.toAmbient.Ef U.J p).toSubring
      (U.toAmbient.delta_mem_Ef U.J p)
  have hV : DeltaRing.IsDeltaMap p.val (V.toAmbient.Ef V.J p).val.toRingHom :=
    DeltaRing.isDeltaMap_subtype_subring (V.toAmbient.Ef V.J p).toSubring
      (V.toAmbient.delta_mem_Ef V.J p)
  refine ⟨fun x => Subtype.ext ?_⟩
  have h1 : (V.toAmbient.Ef V.J p).val (primeFactorMap p g (DeltaRing.delta p.val x)) =
      g.localized p ((U.toAmbient.Ef U.J p).val (DeltaRing.delta p.val x)) := rfl
  have h2 : (V.toAmbient.Ef V.J p).val (primeFactorMap p g x) =
      g.localized p ((U.toAmbient.Ef U.J p).val x) := rfl
  refine h1.trans ?_
  refine (congrArg (g.localized p) (hU.map_delta x)).trans ?_
  refine ((envmap_localized_isDeltaMap p g).map_delta _).trans ?_
  refine Eq.trans (congrArg (DeltaRing.delta p.val) h2.symm) ?_
  exact (hV.map_delta (primeFactorMap p g x)).symm


end DeltaHelpers

/-- The completed map is a map of δ-rings. Combined with `PresentationMap.carries` (the source
ideal `(h,J)` goes into the target ideal) and the uniqueness of the augmentation (the map
commutes with the augmentations, so the source augmentation kernel lies in the comap of the
target kernel), this is a map of q-PD envelopes; only the δ-compatibility is stated here. -/
theorem primeEnvelopeMap_isDeltaMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    letI := U.primeEnvelopeDelta p
    letI := V.primeEnvelopeDelta p
    DeltaRing.IsDeltaMap p.val (A := U.primeEnvelope p) (B := V.primeEnvelope p)
      (primeEnvelopeMap p g).hom.toRingHom := by
  let _ := U.primeFactorDelta p
  let _ := V.primeFactorDelta p
  exact envmap_adicCompletion_isDeltaMap (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert _ _)) (primeFactorMap p g).toIntAlgHom
    (primeFactorMap_ideal p g) (envmap_factor_isDeltaMap p g)

/-- The completed maps of envelopes depend only on the map of polynomial rings. -/
theorem primeEnvelopeMap_congr {g g' : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (hg : g.toRingHom = g'.toRingHom) : primeEnvelopeMap p g = primeEnvelopeMap p g' := by
  have hl : g.localized p = g'.localized p := fraction_hom_ext p fun x => by
    rw [localized_apply, localized_apply, hg]
  have he (x : U.primeFactor p) : primeFactorMap p g x = primeFactorMap p g' x :=
    Subtype.ext (RingHom.congr_fun hl x.val)
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact AdicCompletion.mapₐ_congr he x

/-- The identity of a presentation induces the identity of its completed envelope. -/
theorem primeEnvelopeMap_id (U : ToricPresentation e R) :
    primeEnvelopeMap p (PresentationMap.id U.toAmbient U.J) = 𝟙 (U.primeEnvelopeOverBase p) := by
  have hl : (PresentationMap.id U.toAmbient U.J).localized p = RingHom.id _ :=
    fraction_hom_ext p fun x => by
      rw [localized_apply, RingHom.id_apply]
      exact congrArg _ (id_apply U x)
  have he (x : U.primeFactor p) :
      primeFactorMap p (PresentationMap.id U.toAmbient U.J) x = x :=
    Subtype.ext (RingHom.congr_fun hl x.val)
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact mapₐ_eq_self (primeIdeal p (U.primeFactor p)) _ _ he x

/-- Composition of maps of presentations induces composition of the completed maps. -/
theorem primeEnvelopeMap_comp (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g' : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    primeEnvelopeMap p (g'.comp g) = primeEnvelopeMap p g ≫ primeEnvelopeMap p g' := by
  have hl : (g'.comp g).localized p = (g'.localized p).comp (g.localized p) :=
    fraction_hom_ext p fun x => by
      rw [localized_apply, RingHom.comp_apply, localized_apply, localized_apply]
      exact congrArg _ (comp_apply g g' x)
  have he (x : U.primeFactor p) :
      primeFactorMap p (g'.comp g) x = primeFactorMap p g' (primeFactorMap p g x) :=
    Subtype.ext (RingHom.congr_fun hl x.val)
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact (AdicCompletion.mapₐ_congr (f₂ := (primeFactorMap p g').toIntAlgHom.comp
      (primeFactorMap p g).toIntAlgHom) he x).trans
    (DFunLike.congr_fun (AdicCompletion.mapₐ_comp (primeFactorMap p g').toIntAlgHom
      (primeFactorMap_ideal p g') (primeFactorMap p g).toIntAlgHom
      (primeFactorMap_ideal p g)) x).symm

end Maps

section Nerve

open SimplexCategory Masullo.ADII.Affine Masullo.ADII.Scholze
open scoped Simplicial

variable (U : ToricPresentation e R) (p : Nat.Primes)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The map of block presentations inducing a
given map of block labels, with the coordinate inside each block fixed. -/
@[expose] def blockPresentation {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    PresentationMap (U.blocks a).toAmbient (U.blocks a).J (U.blocks b).toAmbient (U.blocks b).J :=
  (exists_rename (U.blocks b) (blockIndex f) (U.blockIndex_eval f)).choose

/-- The map of block presentations is the relabelling of variables. -/
theorem blockPresentation_toRingHom {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    (U.blockPresentation f).toRingHom = (MvPolynomial.rename (blockIndex f) (R := S)).toRingHom :=
  (exists_rename (U.blocks b) (blockIndex f) (U.blockIndex_eval f)).choose_spec

/-- The identity relabelling acts trivially on the completed envelope. -/
theorem primeEnvelopeMap_block_id (a : ℕ) :
    primeEnvelopeMap p (U.blockPresentation (id : Fin (a + 1) → Fin (a + 1))) =
      𝟙 ((U.blocks a).primeEnvelopeOverBase p) := by
  have hi : blockIndex (e := e) (id : Fin (a + 1) → Fin (a + 1)) = id := by
    funext t
    simp only [blockIndex, id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
  refine (primeEnvelopeMap_congr p ?_).trans (primeEnvelopeMap_id p (U.blocks a))
  rw [blockPresentation_toRingHom, hi, MvPolynomial.rename_id]
  exact RingHom.ext fun x => (id_apply (U.blocks a) x).symm

/-- Relabellings of blocks compose on the completed envelopes. -/
theorem primeEnvelopeMap_block_comp {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (g : Fin (b + 1) → Fin (c + 1)) :
    primeEnvelopeMap p (U.blockPresentation (g ∘ f)) =
      primeEnvelopeMap p (U.blockPresentation f) ≫
        primeEnvelopeMap p (U.blockPresentation g) := by
  have hi : blockIndex (e := e) (g ∘ f) = blockIndex g ∘ blockIndex f := by
    funext t
    simp only [blockIndex, Function.comp_apply, Equiv.symm_apply_apply]
  refine (primeEnvelopeMap_congr p ?_).trans
    (primeEnvelopeMap_comp p (U.blockPresentation f) (U.blockPresentation g))
  apply RingHom.ext
  intro x
  refine (RingHom.congr_fun (U.blockPresentation_toRingHom (g ∘ f)) x).trans ?_
  refine Eq.trans ?_ (comp_apply (U.blockPresentation f) (U.blockPresentation g) x).symm
  refine Eq.trans ?_ (congrArg (U.blockPresentation g).toRingHom
    (RingHom.congr_fun (U.blockPresentation_toRingHom f) x)).symm
  refine Eq.trans ?_ (RingHom.congr_fun (U.blockPresentation_toRingHom g) _).symm
  rw [hi]
  exact (MvPolynomial.rename_rename _ _ x).symm

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The cosimplicial algebra whose term in degree
`a` is the `(p,h)`-completed q-PD envelope of the presentation in `a+1` blocks of variables. -/
@[expose] def primeEnvelopeNerve : SimplexCategory ⥤ CommAlgCat.{0} Sh where
  obj a := (U.blocks a.len).primeEnvelopeOverBase p
  map f := primeEnvelopeMap p (U.blockPresentation f.toOrderHom)
  map_id a := U.primeEnvelopeMap_block_id p a.len
  map_comp f g := U.primeEnvelopeMap_block_comp p f.toOrderHom g.toOrderHom

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The Čech–Alexander complex of the
`(p,h)`-completed q-PD envelopes, normalized, over the completed base. -/
@[expose] def primeCechAlexander : CochainComplex (ModuleCat.{0} Sh) ℕ :=
  normalize (U.primeEnvelopeNerve p)

section NerveHelpers

private theorem envelope_completion_ext {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (hI : I.FG) (hJ : J.FG)
    {f g : AdicCompletion I A →+* AdicCompletion J B}
    (he : f.comp (algebraMap A (AdicCompletion I A)) =
      g.comp (algebraMap A (AdicCompletion I A)))
    (hm : I.map (f.comp (algebraMap A (AdicCompletion I A))) ≤
      J.map (algebraMap B (AdicCompletion J B))) : f = g := by
  let _ := AdicCompletion.isAdicComplete_self J hJ
  apply AdicCompletion.ringHom_ext (J := J.map (algebraMap B (AdicCompletion J B))) hI
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact hm
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← he]
    exact hm
  · exact he

private theorem envelopeComparison_base (U : ToricPresentation e R) (p : Nat.Primes)
    (s : Sh) : envelopeComparisonRing U p (U.primeEnvelopeBase p s) =
      algebraMap Sh (primeCompletion p (coefficient U)) s := by
  let F := U.primeFactor p
  let B := coefficient U
  let I := primeIdeal p F
  let J := primeIdeal p B
  let C := AdicCompletion J B
  let j := algebraMap B C
  let r : AdicCompletion I F →+* C := envelopeComparisonRing U p
  let f : Sh →+* C := r.comp (U.primeEnvelopeBase p)
  let g : Sh →+* C := algebraMap Sh C
  have he : f.comp (algebraMap S Sh) = g.comp (algebraMap S Sh) := by
    apply RingHom.ext
    intro t
    let z := algebraMap S P[e] t
    calc f (algebraMap S Sh t) = r (algebraMap P[e] (AdicCompletion I F) z) :=
          congrArg r (U.primeEnvelopeBase_of p t)
      _ = r (AdicCompletion.of I F (algebraMap P[e] F z)) :=
          congrArg r (IsScalarTower.algebraMap_apply P[e] F
            (AdicCompletion I F) z)
      _ = j (PrimeAction.includeAt U p (algebraMap P[e] F z)) :=
          envelopeComparisonRing_of U p _
      _ = j (algebraMap Sh B (algebraMap S Sh t)) :=
          congrArg j (PrimeAction.includeAt_scalar U p t)
      _ = g (algebraMap S Sh t) := (IsScalarTower.algebraMap_apply Sh B C _).symm
  have hm : (Ih).map (f.comp (algebraMap S Sh)) ≤ J.map j := by
    rw [he, Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change g (algebraMap S Sh h) ∈ J.map j
    have hpar : g (algebraMap S Sh h) = j (parameter B) :=
      IsScalarTower.algebraMap_apply Sh B C _
    rw [hpar]
    exact Ideal.mem_map_of_mem j (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  exact RingHom.congr_fun (envelope_completion_ext Ih J (Submodule.fg_span_singleton _)
    (Submodule.fg_span (Set.toFinite _)) he hm) s

private def envelopeComparisonAlg (U : ToricPresentation e R) (p : Nat.Primes) :
    U.primeEnvelopeOverBase p →ₐ[Sh] primeCompletion p (coefficient U) :=
  { envelopeComparisonRing U p with commutes' := envelopeComparison_base U p }

private def envelopeComparisonIso (U : ToricPresentation e R) (p : Nat.Primes) :
    U.primeEnvelopeOverBase p ≅ primeCompletion p (coefficient U) :=
  let E : U.primeEnvelopeOverBase p ≃ₐ[Sh] primeCompletion p (coefficient U) :=
    AlgEquiv.ofBijective (envelopeComparisonAlg U p) (by exact envelope_include_bijective U p)
  CommAlgCat.isoMk E

private theorem envelopeComparisonIso_of (U : ToricPresentation e R) (p : Nat.Primes)
    (x : U.primeFactor p) :
    (envelopeComparisonIso U p).hom.hom (AdicCompletion.of (primeIdeal p (U.primeFactor p)) _ x) =
      AdicCompletion.of (primeIdeal p (coefficient U)) _ (PrimeAction.includeAt U p x) :=
  by
    change envelopeComparisonRing U p (AdicCompletion.of (primeIdeal p (U.primeFactor p)) _ x) = _
    exact envelopeComparisonRing_of U p x

private theorem envelope_component_ext {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (p : Nat.Primes) {f g : U.primeEnvelopeOverBase p ⟶ primeCompletion p (coefficient V)}
    (he : ∀ x : U.primeFactor p,
      f.hom (AdicCompletion.of (primeIdeal p (U.primeFactor p)) _ x) =
        g.hom (AdicCompletion.of (primeIdeal p (U.primeFactor p)) _ x)) : f = g := by
  let A := U.primeFactor p
  let B := coefficient V
  let I := primeIdeal p A
  let J := primeIdeal p B
  let jA := algebraMap A (AdicCompletion I A)
  let jB := algebraMap B (AdicCompletion J B)
  let f' : AdicCompletion I A →+* AdicCompletion J B := f.hom.toRingHom
  let g' : AdicCompletion I A →+* AdicCompletion J B := g.hom.toRingHom
  have hfg : f'.comp jA = g'.comp jA := RingHom.ext he
  have hp : jA (parameter A) = algebraMap Sh (U.primeEnvelopeOverBase p) (algebraMap S Sh h) :=
    (IsScalarTower.algebraMap_apply P[e] A (AdicCompletion I A) (algebraMap S P[e] h)).symm.trans
      (U.primeEnvelopeBase_of p h).symm
  have hfpar : f' (jA (parameter A)) = jB (parameter B) :=
    (congrArg f.hom hp).trans ((f.hom.commutes (algebraMap S Sh h)).trans
      (IsScalarTower.algebraMap_apply Sh B (AdicCompletion J B) _))
  have hm : I.map (f'.comp jA) ≤ J.map jB := by
    rw [Ideal.map_le_iff_le_comap]
    change Ideal.span {(p.val : A), parameter A} ≤ _
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · change f' (jA (p.val : A)) ∈ J.map jB
      rw [map_natCast, map_natCast, ← map_natCast jB]
      exact Ideal.mem_map_of_mem jB (Ideal.subset_span (Set.mem_insert _ _))
    · change f' (jA (parameter A)) ∈ J.map jB
      rw [hfpar]
      exact Ideal.mem_map_of_mem jB (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  exact CommAlgCat.hom_ext (AlgHom.toRingHom_injective
    (envelope_completion_ext I J (Submodule.fg_span (Set.toFinite _))
      (Submodule.fg_span (Set.toFinite _)) hfg hm))

end NerveHelpers

/-- Paper: Complete Corollary I.3.3.2.1, p. 90, using Proposition I.3.3.1.1. Completing at
`(p,h)` retains just the factor at `p`: the completed envelopes are canonically the
completions of the coefficient algebras of the presentation, compatibly with all
cosimplicial maps. -/
theorem exists_primeEnvelopeNerveIso :
    ∃! i : U.primeEnvelopeNerve p ≅ finiteCech U ⋙ primeCompletionFunctor p,
      ∀ (a : ℕ) (x : (U.blocks a).primeFactor p),
        (i.hom.app ⦋a⦌).hom
            (AdicCompletion.of (primeIdeal p ((U.blocks a).primeFactor p)) _ x) =
          AdicCompletion.of (primeIdeal p (coefficient (U.blocks a))) _
            (PrimeAction.includeAt (U.blocks a) p x) := by
  let i : U.primeEnvelopeNerve p ≅ finiteCech U ⋙ primeCompletionFunctor p :=
    NatIso.ofComponents (fun a => envelopeComparisonIso (U.blocks a.len) p) (by
      intro a b f
      apply envelope_component_ext p (U := U.blocks a.len) (V := U.blocks b.len)
      intro x
      let A := U.blocks a.len
      let B := U.blocks b.len
      let g := U.blockPresentation f.toOrderHom
      let m : coefficient A →ₐ[Sh] coefficient B := ((finiteCech U).map f).hom
      have hm : m (PrimeAction.includeAt A p x) =
          PrimeAction.includeAt B p (primeFactorMap p g x) := PrimeAction.includeAt_map A B p g x
      have h₁ := congrArg (envelopeComparisonIso B p).hom.hom (primeEnvelopeMap_of p g x)
      have h₂ := envelopeComparisonIso_of B p (primeFactorMap p g x)
      have h₃ := congrArg (primeCompletionMap p m) (envelopeComparisonIso_of A p x)
      have h₄ : primeCompletionMap p m
          (AdicCompletion.of (primeIdeal p (coefficient A)) _ (PrimeAction.includeAt A p x)) =
          AdicCompletion.of (primeIdeal p (coefficient B)) _ (m (PrimeAction.includeAt A p x)) :=
        AdicCompletion.mapₐ_of m _ _
      exact h₁.trans (h₂.trans ((congrArg (AdicCompletion.of (primeIdeal p (coefficient B)) _) hm.symm).trans
        (h₄.symm.trans h₃.symm))))
  have hi (a : ℕ) (x : (U.blocks a).primeFactor p) :
      (i.hom.app ⦋a⦌).hom (AdicCompletion.of (primeIdeal p ((U.blocks a).primeFactor p)) _ x) =
        AdicCompletion.of (primeIdeal p (coefficient (U.blocks a))) _ (PrimeAction.includeAt (U.blocks a) p x) :=
    envelopeComparisonIso_of (U.blocks a) p x
  refine ⟨i, hi, fun i' hi' => ?_⟩
  apply Iso.ext
  apply NatTrans.ext
  funext a
  cases a with
  | mk a =>
    apply envelope_component_ext p (U := U.blocks a) (V := U.blocks a)
    intro x
    exact (hi' a x).trans (hi a x).symm

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The identification of the cosimplicial
completed envelopes with the completed coefficient algebras. -/
def primeEnvelopeNerveIso : U.primeEnvelopeNerve p ≅ finiteCech U ⋙ primeCompletionFunctor p :=
  (U.exists_primeEnvelopeNerveIso p).exists.choose

/-- On the factor at `p` the identification is the inclusion into the coefficient algebra. -/
theorem primeEnvelopeNerveIso_of (a : ℕ) (x : (U.blocks a).primeFactor p) :
    ((U.primeEnvelopeNerveIso p).hom.app ⦋a⦌).hom
        (AdicCompletion.of (primeIdeal p ((U.blocks a).primeFactor p)) _ x) =
      AdicCompletion.of (primeIdeal p (coefficient (U.blocks a))) _
        (PrimeAction.includeAt (U.blocks a) p x) :=
  (U.exists_primeEnvelopeNerveIso p).exists.choose_spec a x

end Nerve

end ToricPresentation

end Masullo.ADII
