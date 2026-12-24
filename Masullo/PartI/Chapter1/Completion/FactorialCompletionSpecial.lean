module

public import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
public import Masullo.PartI.Chapter1.Envelopes.PrimePowerTensor
public import StacksFrontier.Homology.Tor.DerivedTensor
import Masullo.PartI.Chapter1.Completion.FactorialCompletionLimit
import Masullo.PartI.Chapter1.Envelopes.IntegralSpecialFibre
import Masullo.PartI.Chapter1.Envelopes.LocalEquationsExact
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import StacksFrontier.Homology.DerivedComplete.AdicKoszulTower

/-!
Specialization in Complete Theorem I.1.4.2.1, p. 39, for the tensor product
of the actual prime-wise fractional envelopes.
-/

public section
noncomputable section

namespace Masullo.ADII.Presentation
open CategoryTheory CochainComplex.DerivedTensor
open scoped Pointwise TensorProduct
local notation "S" => Polynomial ℤ
local notation "B(" U ")" => Ambient.Bf (Presentation.toAmbient U) (Presentation.J U)

universe u v v'
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]
variable {P' : Type u} [CommRing P'] [Algebra S P'] {R' : Type v'} [CommRing R'] [Algebra S R']

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The standing presentations have
a finite or countable relatively regular sequence, including the empty sequence,
or are finite polynomial presentations covered by Proposition I.1.2.4.3. -/
inductive HasFactorialEquations : Presentation P R → Prop
  | regular (U : Setup P R) : HasFactorialEquations U.toPresentation
  | locallyRegular (U : Presentation P R)
      (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) : HasFactorialEquations U

section Order

private theorem sw332_29_orderDenoms_are_units (U : Presentation P R) (r : ℕ+) :
    ∀ x : adamsDenoms P, IsUnit (U.toT r x) := by
  let f := (U.toT r).comp (algebraMap S P)
  have hnil : IsNilpotent (f h) := by
    refine ⟨r.val, ?_⟩
    rw [← map_pow, RingHom.comp_apply, map_pow]
    have hh : algebraMap S P h ∈ U.a :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    change Algebra.TensorProduct.includeRight
      (Ideal.Quotient.mk (U.a ^ r.val) ((algebraMap S P h) ^ r.val)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh _), map_zero]
  have hle : adamsDenoms P ≤ (IsUnit.submonoid (U.T r)).comap (U.toT r).toMonoidHom := by
    rw [adamsDenoms_def, Submonoid.closure_le]
    rintro _ ⟨m, hm, rfl⟩
    change IsUnit (f (Polynomial.cyclotomic m ℤ))
    have hd : Polynomial.cyclotomic m ℤ ∣ qInt m := by
      rw [qInt_eq_sum]
      exact Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_refl m) hm.ne'
    apply isUnit_of_dvd_unit (map_dvd f hd)
    have hmem : qInt m - (m : S) ∈ Ideal.span {h} := by
      rw [show Ideal.span {h} = RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) by
        rw [Polynomial.ker_evalRingHom, h, Polynomial.C_1]]
      rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero, qInt_eq_sum, map_sum]
      simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow,
        Finset.sum_const, Finset.card_range, nsmul_one]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
    have he : f (qInt m) = f h * f b + (m : U.T r) := by
      rw [← map_mul, ← map_natCast f, ← map_add, ← hb, sub_add_cancel]
    have hu : IsUnit (m : U.T r) := by
      have hq : IsUnit (m : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      simpa only [map_natCast] using hq.map (algebraMap ℚ (U.T r))
    rw [he]
    exact ((Commute.all _ _).isNilpotent_mul_right hnil).isUnit_add_right_of_commute hu (Commute.all _ _)
  exact fun x => hle x.property

/-- Paper: Complete Equation (I.1.3.1.1), p. 36. The rational projection of the
fractional tensor product to the neighbourhood of order r along (h,J) evaluates
the fractions using the units in that neighbourhood. -/
@[expose] def factorialOrderProjection (U : Presentation P R) (r : ℕ+) : B(U) →+* U.T r :=
  (IsLocalization.lift (M := adamsDenoms P) (g := U.toT r)
      (by exact sw332_29_orderDenoms_are_units U r)).comp
    (U.toAmbient.multiplication U.J).toRingHom

/-- Paper: Complete Equation (I.1.3.1.1), p. 36. The rational projection on
coefficients agrees with the rational quotient map of P. -/
theorem factorialOrderProjection_coeff (U : Presentation P R) (r : ℕ+) (x : P) :
    U.factorialOrderProjection r (algebraMap P (B(U)) x) = U.toT r x := by
  rw [factorialOrderProjection, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes, IsLocalization.lift_eq]

/-- Paper: Complete Definition I.1.3.3.1, p. 38. The q-factorial multiple of the
kernel of the rational order projection, with the whole ring at level zero. -/
@[expose] def factorialG (U : Presentation P R) : ℕ → Ideal (B(U))
  | 0 => ⊤
  | n + 1 => algebraMap P (B(U)) (algebraMap S P (d (n + 1))) •
      RingHom.ker (U.factorialOrderProjection ⟨n + 1, Nat.succ_pos n⟩)

section OrderComparison

private theorem sw339_01_factorialG_eq (U : Presentation P R) : U.factorialG = U.envelopeG := by
  funext n
  cases n with
  | zero => exact U.envelopeG_zero.symm
  | succ n =>
    have hτ := U.envelopeTau_unique (n + 1) (U.factorialOrderProjection ⟨n + 1, n.succ_pos⟩)
      (U.factorialOrderProjection_coeff ⟨n + 1, n.succ_pos⟩)
    simp only [factorialG, envelopeG, envelopeF, hτ]
    rfl

end OrderComparison

private theorem sw332_29_factorialG_antitone (U : Presentation P R) : Antitone U.factorialG := by
  rw [sw339_01_factorialG_eq U]
  exact U.envelopeG_antitone

/-- Paper: Complete Definition I.1.3.3.1, p. 38. The inverse system defined by GᵣB. -/
@[expose] def factorialGSystem (U : Presentation P R) : Masullo.System (B(U)) :=
  ⟨U.factorialG, by exact sw332_29_factorialG_antitone U⟩

section SystemComparison

private theorem sw339_01_factorialGSystem_eq (U : Presentation P R) :
    U.factorialGSystem = U.envelopeGSystem := by
  unfold factorialGSystem envelopeGSystem
  congr 1
  exact sw339_01_factorialG_eq U

private theorem sw339_01_isEnvelopePresentation (U : Presentation P R)
    (hU : U.HasFactorialEquations) : U.IsEnvelopePresentation := by
  cases hU with
  | regular V => exact V.isEnvelopePresentation
  | locallyRegular => exact isEnvelopePresentation_of_polynomial _ (by assumption)

end SystemComparison

private theorem sw332_29_habiroLevel_le (U : Presentation P R) (r : ℕ) :
    Hab.habiroSystem.level r ≤ (U.factorialG r).comap
      ((algebraMap P (B(U))).comp (algebraMap S P)) := by
  cases r with
  | zero => exact le_top
  | succ n =>
    rw [Hab.habiroSystem, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, RingHom.comp_apply]
    rw [factorialG, Submodule.mem_smul_pointwise_iff_exists]
    let a := algebraMap S P
    let b := algebraMap P (B(U))
    refine ⟨b (a ((-h) ^ (n + 1))), ?_, ?_⟩
    · rw [RingHom.mem_ker]
      refine (U.factorialOrderProjection_coeff (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) _).trans ?_
      have hh : a (-h) ∈ U.a := by
        rw [map_neg]
        exact U.a.neg_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hpow : a ((-h) ^ (n + 1)) ∈ U.a ^ (n + 1) := by
        rw [map_pow]
        exact Ideal.pow_mem_pow hh _
      let j : (P ⧸ U.a ^ (n + 1)) →+* U.T (n + 1) :=
        Algebra.TensorProduct.includeRight.toRingHom
      change j (Ideal.Quotient.mk (U.a ^ (n + 1)) _) = 0
      exact (congrArg j (Ideal.Quotient.eq_zero_iff_mem.mpr hpow)).trans (map_zero j)
    · rw [smul_eq_mul, ← map_mul, ← map_mul, Hab.a_eq, mul_comm]

/-- Paper: Complete Equation (I.1.4.2.1), p. 39. The Habiro action on the G-limit
comes from the coefficient maps S/(aᵣ) → B/GᵣB. -/
@[expose] def factorialHabiroMap (U : Presentation P R) :
    Hab.Habiro →+* U.factorialGSystem.limit :=
  Hab.habiroSystem.map U.factorialGSystem ((algebraMap P (B(U))).comp (algebraMap S P))
    id monotone_id (by exact sw332_29_habiroLevel_le U)

/-- Paper: Complete Equation (I.1.4.2.1), p. 39. The completed q-divided power
envelope is the G-limit of the printed tensor product B. -/
@[expose] def factorialHabiroEnvelope (U : Presentation P R) : CommAlgCat.{u} Hab.Habiro :=
  letI := U.factorialHabiroMap.toAlgebra
  CommAlgCat.of Hab.Habiro U.factorialGSystem.limit

/-- Paper: Complete Equation (I.1.4.2.1), p. 39. The completion map B → D_H(P,J). -/
@[expose] def toFactorialHabiroEnvelope (U : Presentation P R) :
    B(U) →+* U.factorialHabiroEnvelope :=
  U.factorialGSystem.of

end Order

section Quotients

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The coefficient t on B comes from S. -/
@[expose] def factorialScalar (U : Presentation P R) (t : S) : B(U) :=
  algebraMap P (B(U)) (algebraMap S P t)

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The scalar on the completed envelope
is the image of its coefficient in B. -/
theorem factorialHabiroMap_scalar (U : Presentation P R) (t : S) :
    algebraMap Hab.Habiro U.factorialHabiroEnvelope (Hab.ofS t) =
      U.toFactorialHabiroEnvelope (U.factorialScalar t) := by
  exact Hab.habiroSystem.map_of U.factorialGSystem _ id monotone_id _ t

section Cyclotomic

private theorem sw339_01_envelopeF_antitone (U : Presentation P R) : Antitone U.envelopeF := by
  intro i j hij x hx
  let f : P ⧸ U.a ^ j →+* P ⧸ U.a ^ i := Ideal.Quotient.factor (Ideal.pow_le_pow_right hij)
  let g : U.T j →+* U.T i := (rationalMap f).toRingHom
  have hg : g.comp (U.envelopeTau j) = U.envelopeTau i := by
    apply U.envelopeTau_unique
    intro a
    rw [RingHom.comp_apply, envelopeTau_algebraMap]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  rw [U.mem_envelopeF_iff, ← hg, RingHom.comp_apply, (U.mem_envelopeF_iff j x).mp hx, map_zero]

private theorem sw339_01_cyclotomic_factorial_dvd {m : ℕ} (hm : 1 < m) (s r : ℕ) :
    ∃ N, r ≤ N ∧ d r * Polynomial.cyclotomic m ℤ ^ s ∣ d N := by
  induction s with
  | zero => exact ⟨r, le_rfl, by rw [pow_zero, mul_one]⟩
  | succ s ih =>
    obtain ⟨N, hN, hd⟩ := ih
    let k := m * (N + 1)
    have hk : N + 1 ≤ k := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hNj : N ≤ j := by omega
    have hjm : m ∣ j + 1 := hj ▸ dvd_mul_right m (N + 1)
    have hq : Polynomial.cyclotomic m ℤ ∣ qInt (j + 1) := by
      rw [qInt_eq_sum]
      exact Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ hjm (by omega)
    have hdj : d N ∣ d j := by
      simpa only [d_eq_prod] using
        Finset.prod_dvd_prod_of_subset _ _ (fun i => qInt (i + 1)) (Finset.range_mono hNj)
    refine ⟨j + 1, by omega, ?_⟩
    rw [pow_succ, ← mul_assoc]
    calc
      (d r * Polynomial.cyclotomic m ℤ ^ s) * Polynomial.cyclotomic m ℤ ∣
          d j * qInt (j + 1) := mul_dvd_mul (hd.trans hdj) hq
      _ = d (j + 1) := by simp only [d_eq_prod, Finset.prod_range_succ]

private theorem sw339_01_cyclotomic_shrinks (U : Presentation P R) {m : ℕ}
    (hm : 1 < m) (s : ℕ) :
    U.factorialGSystem.Shrinks (U.factorialScalar (Polynomial.cyclotomic m ℤ ^ s)) := by
  have hlevel (n : ℕ) : U.factorialGSystem.level n = U.envelopeG n :=
    congrFun (sw339_01_factorialG_eq U) n
  intro r
  obtain ⟨N, hrN, c, hc⟩ := sw339_01_cyclotomic_factorial_dvd hm s r
  refine ⟨N, hrN, fun x hx => ?_⟩
  rw [hlevel] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := (U.mem_envelopeG_iff N x).mp hx
  let f := (algebraMap P (B(U))).comp (algebraMap S P)
  refine ⟨f (d r) * (f c * y), (U.mem_envelopeG_iff r _).mpr
    ⟨f c * y, (U.envelopeF r).mul_mem_left _ (sw339_01_envelopeF_antitone U hrN hy), rfl⟩, ?_⟩
  change f (Polynomial.cyclotomic m ℤ ^ s) * (f (d r) * (f c * y)) = f (d N) * y
  rw [hc, map_mul, map_mul]
  ac_rfl

private theorem sw339_01_cyclotomic_regular_B (U : Presentation P R) {m : ℕ}
    (hm : 1 < m) (s : ℕ) :
    IsLeftRegular (U.factorialScalar (Polynomial.cyclotomic m ℤ ^ s)) := by
  let φ := U.toAmbient.multiplication U.J
  have ht : IsUnit (φ (U.factorialScalar (Polynomial.cyclotomic m ℤ))) := by
    rw [factorialScalar, φ.commutes]
    exact IsLocalization.map_units (Localization (adamsDenoms P))
      ⟨_, cyclotomic_mem_adamsDenoms P hm⟩
  intro x y hxy
  apply U.toAmbient.multiplication_injective U.J
  have he := congrArg φ hxy
  rw [map_mul, map_mul, factorialScalar, map_pow, map_pow, map_pow] at he
  exact (ht.pow s).mul_left_cancel he

end Cyclotomic

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c3.
For m > 1, the mth cyclotomic polynomial acts injectively on D_H(P,J). -/
theorem factorialHabiroEnvelope_cyclotomic_regular (U : Presentation P R)
    (_hU : U.HasFactorialEquations) {m : ℕ} (hm : 1 < m) :
    IsRegular (algebraMap Hab.Habiro U.factorialHabiroEnvelope
      (Hab.ofS (Polynomial.cyclotomic m ℤ))) := by
  rw [factorialHabiroMap_scalar]
  apply (Commute.isRegular_iff (fun b => Commute.all _ b)).mpr
  change Function.Injective (U.factorialGSystem.of (U.factorialScalar (Polynomial.cyclotomic m ℤ)) * ·)
  simpa only [pow_one] using U.factorialGSystem.regular _
    (sw339_01_cyclotomic_regular_B U hm 1) (sw339_01_cyclotomic_shrinks U hm 1)

private theorem sw332_29_span_le_comap_ker_shift {A : Type*} [CommRing A]
    (F : Masullo.System A) (x : A) :
    Ideal.span {F.of x} ≤ RingHom.ker (F.addIdealMap (Ideal.span {x})) := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, F.addIdealMap_of]
  apply Subtype.ext
  funext n
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span rfl))

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The map from D_H/hˢ reduces each
G-coordinate modulo the sum GᵣB + hˢB. -/
@[expose] def factorialParameterReduction (U : Presentation P R) (s : ℕ) :
    (U.factorialHabiroEnvelope ⧸ Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar (h ^ s))}) →+*
      (U.factorialGSystem.addIdeal (Ideal.span {U.factorialScalar (h ^ s)})).limit :=
  let x := U.factorialScalar (h ^ s)
  Ideal.Quotient.lift _ (U.factorialGSystem.addIdealMap (Ideal.span {x}))
    (by exact sw332_29_span_le_comap_ker_shift U.factorialGSystem x)

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c5.
For every s ≥ 1, coordinate reduction identifies D_H/hˢ with the inverse limit
of B/(GᵣB + hˢB). -/
theorem factorialParameterReduction_bijective (U : Presentation P R)
    (_hU : U.HasFactorialEquations) {s : ℕ} (hs : 1 ≤ s) :
    Function.Bijective (U.factorialParameterReduction s) := by
  have _ := hs
  let F := U.factorialGSystem
  let x := U.factorialScalar (h ^ s)
  have hc : F.ColonShrinks x := by
    change U.factorialGSystem.ColonShrinks (U.factorialScalar (h ^ s))
    have hx : U.factorialScalar (h ^ s) = parameter (B(U)) ^ s := by
      rw [factorialScalar, parameter, map_pow, map_pow]
    rw [sw339_01_factorialGSystem_eq, hx]
    exact U.envelopeG_colonShrinks (sw339_01_isEnvelopePresentation U _hU) s
  have hk := F.ker_addIdealMap_span x hc
  exact ⟨RingHom.lift_injective_of_ker_le_ideal _ _ hk.le,
    Ideal.Quotient.lift_surjective_of_surjective _ _ (F.addIdealMap_surjective (Ideal.span {x}))⟩

private theorem sw332_29_span_le_comap_span {A A' : Type*} [CommRing A] [CommRing A']
    (f : A →+* A') {x : A} {y : A'} (hxy : f x = y) :
    Ideal.span {x} ≤ (Ideal.span {y}).comap f := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hxy]
  exact Ideal.mem_span_singleton_self _

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The completion map induces
the map on both quotients by the same scalar from S. -/
@[expose] def factorialScalarReduction (U : Presentation P R) (t : S) :
    (B(U) ⧸ Ideal.span {U.factorialScalar t}) →+*
      (U.factorialHabiroEnvelope ⧸ Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar t)}) :=
  Ideal.quotientMap _ U.toFactorialHabiroEnvelope (by exact sw332_29_span_le_comap_span _ rfl)

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c6.
For every m > 1 and s ≥ 1, the completion map induces an isomorphism on
quotients by tₘˢ. -/
theorem factorialScalarReduction_cyclotomic_bijective (U : Presentation P R)
    (_hU : U.HasFactorialEquations) {m s : ℕ} (hm : 1 < m) (hs : 1 ≤ s) :
    Function.Bijective (U.factorialScalarReduction (Polynomial.cyclotomic m ℤ ^ s)) := by
  have _ := hs
  let F := U.factorialGSystem
  let t := U.factorialScalar (Polynomial.cyclotomic m ℤ ^ s)
  have hsh := sw339_01_cyclotomic_shrinks U hm s
  exact ⟨F.reduce_injective t hsh,
    F.reduce_surjective t (sw339_01_cyclotomic_regular_B U hm s) hsh⟩

end Quotients

section Derived

private theorem sw332_29_evalOne_kills (x : S) (hx : x ∈ Ideal.span (Set.singleton h)) :
    Polynomial.evalRingHom (1 : ℤ) x = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [map_mul, show Polynomial.evalRingHom (1 : ℤ) h = 0 by
    simp only [h, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self], zero_mul]

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The Habiro augmentation
takes the Taylor coordinate modulo h and evaluates at q = 1. -/
@[expose] def factorialHabiroAugmentation : Hab.Habiro →+* ℤ :=
  (Ideal.Quotient.lift _ (Polynomial.evalRingHom 1)
    (by
      intro x hx
      exact sw332_29_evalOne_kills x (by simpa only [pow_one] using hx))).comp
    (Hab.taylorLevel 1)

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The augmentation restricts
to evaluation at q = 1 on polynomials. -/
theorem factorialHabiroAugmentation_ofS (s : S) :
    factorialHabiroAugmentation (Hab.ofS s) = Polynomial.eval 1 s := by
  rw [factorialHabiroAugmentation, RingHom.comp_apply, Hab.taylorLevel, RingHom.comp_apply,
    Hab.proj_ofS, Ideal.Quotient.factor_mk, Ideal.Quotient.lift_mk]
  rfl

attribute [local instance] HasDerivedCategory.standard

section DerivedHelpers

open Pretriangulated

private theorem sw339_01_augmentation_ker :
    RingHom.ker factorialHabiroAugmentation = Ideal.span {Hab.ofS h} := by
  have hkill : Ideal.span {Hab.ofS h} ≤ RingHom.ker factorialHabiroAugmentation := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, factorialHabiroAugmentation_ofS]
    exact sw332_29_evalOne_kills h (Ideal.mem_span_singleton_self h)
  refine le_antisymm (fun z hz => ?_) hkill
  obtain ⟨a, ha⟩ := (Hab.quotient_bijective Hab.isTaylorOrCyclotomic_h (s := 1) le_rfl).surjective
    (Ideal.Quotient.mk _ z)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.quotientMap_mk] at ha
  have hd : z - Hab.ofS p ∈ Ideal.span {Hab.ofS h} := by
    have hof (s : S) : algebraMap S Hab.Habiro s = Hab.ofS s := rfl
    simpa only [pow_one, hof] using Ideal.Quotient.eq.mp ha.symm
  have hpd := RingHom.mem_ker.mp (hkill hd)
  rw [map_sub, RingHom.mem_ker.mp hz, zero_sub, neg_eq_zero, factorialHabiroAugmentation_ofS] at hpd
  have hp : p ∈ Ideal.span {h} := by
    rw [show Ideal.span {h} = RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) by
      rw [Polynomial.ker_evalRingHom, h, Polynomial.C_1]]
    exact hpd
  have hmem : Hab.ofS p ∈ Ideal.span {Hab.ofS h} := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  exact (sub_add_cancel z (Hab.ofS p)) ▸ (Ideal.span {Hab.ofS h}).add_mem hd hmem

private theorem sw339_01_single_triangle {K : Type u} [CommRing K]
    (a : K) {M Q : ModuleCat.{u} K} (π : M ⟶ Q)
    (hex : Function.Exact (fun x : M => a • x) π)
    (hinj : Function.Injective (fun x : M => a • x)) (hsurj : Function.Surjective π) :
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
    ∃ δ, Triangle.mk (a • 𝟙 (single.obj M)) (single.map π) δ ∈ distTriang _ := by
  intro single
  let E := ShortComplex.mk (a • 𝟙 M) π (by
    ext x
    exact (hex _).mpr ⟨x, rfl⟩)
  have hE : E.ShortExact := ModuleCat.shortComplex_shortExact E hex hinj hsurj
  refine ⟨hE.singleδ, ?_⟩
  have hTri := hE.singleTriangle_distinguished
  change Triangle.mk (single.map (a • 𝟙 M)) (single.map π) _ ∈ _ at hTri
  rw [Functor.Linear.map_smul, single.map_id] at hTri
  exact hTri

private theorem sw339_01_derived_principal {K : Type u} [CommRing K]
    (a : K) {Z M Q : ModuleCat.{u} K} (aug : ModuleCat.of K K ⟶ Z) (π : M ⟶ Q)
    (haug : Function.Exact (fun x : K => a • x) aug)
    (ha : Function.Injective (fun x : K => a • x)) (hs : Function.Surjective aug)
    (hπ : Function.Exact (fun x : M => a • x) π)
    (hm : Function.Injective (fun x : M => a • x)) (hp : Function.Surjective π) :
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
    let F := (canonicalDerivedTensorProductFunctor K).obj (single.obj M)
    ∃! e : F.obj (single.obj Z) ≅ single.obj Q,
      ((derivedTensorProductRightUnitorIso (single.obj M)).inv ≫ F.map (single.map aug)) ≫
        e.hom = single.map π := by
  intro single F
  let X := single.obj M
  let e₀ := derivedTensorProductRightUnitorIso X
  obtain ⟨δ, hδ⟩ := sw339_01_single_triangle a aug haug ha hs
  obtain ⟨ε, hε⟩ := sw339_01_single_triangle a π hπ hm hp
  let T := Triangle.mk (a • 𝟙 (single.obj (ModuleCat.of K K))) (single.map aug) δ
  let T' := Triangle.mk (a • 𝟙 X) (single.map π) ε
  have hT : F.mapTriangle.obj T ∈ distTriang _ := F.map_distinguished _ hδ
  have hc : (F.mapTriangle.obj T).mor₁ ≫ e₀.hom = e₀.hom ≫ T'.mor₁ := by
    change F.map (a • 𝟙 _) ≫ e₀.hom = e₀.hom ≫ (a • 𝟙 X)
    rw [show F.map (a • 𝟙 (single.obj (ModuleCat.of K K))) = a • 𝟙 _ from
      AdicKoszul.tensor_map_smul_id (canonicalDerivedTensorProduct K).toGeneral X _ a]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let i := isoTriangleOfIso₁₂ _ _ hT hε e₀ e₀ hc
  let e : F.obj (single.obj Z) ≅ single.obj Q := Triangle.π₃.mapIso i
  have hcomm : F.map (single.map aug) ≫ e.hom = e₀.hom ≫ single.map π := by
    have h := i.hom.comm₂
    change F.map (single.map aug) ≫ e.hom = i.hom.hom₂ ≫ single.map π at h
    rw [show i.hom.hom₂ = e₀.hom from isoTriangleOfIso₁₂_hom_hom₂ ..] at h
    exact h
  have he : (e₀.inv ≫ F.map (single.map aug)) ≫ e.hom = single.map π := by
    rw [Category.assoc, hcomm, Iso.inv_hom_id_assoc]
  refine ⟨e, he, fun e' he' => ?_⟩
  have : single.Full := inferInstanceAs ((DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).Full)
  have : single.Faithful :=
    inferInstanceAs ((DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).Faithful)
  obtain ⟨g, hg⟩ := single.map_surjective (e.inv ≫ e'.hom)
  have heq : single.map (π ≫ g) = single.map π := by
    rw [Functor.map_comp, hg, ← he, Category.assoc, Iso.hom_inv_id_assoc]
    exact he'.trans he.symm
  have : Epi π := (ModuleCat.epi_iff_surjective _).mpr hp
  have hg' : g = 𝟙 Q := (cancel_epi π).mp
    ((single.map_injective heq).trans (Category.comp_id π).symm)
  apply Iso.ext
  apply (cancel_epi e.inv).mp
  rw [← hg, hg', single.map_id, e.inv_hom_id]

end DerivedHelpers

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c7.
The derived tensor over Habiro's ring with ℤ at q = 1 is the quotient
D_H/h placed in degree zero. Its identification takes the base-change map to
the quotient map. The universe lift only changes the universe of the scalars. -/
theorem factorialHabiroEnvelope_derivedFiber (U : Presentation P R)
    (_hU : U.HasFactorialEquations) :
    let K := ULift.{u} Hab.Habiro
    letI := (RingHom.ulift factorialHabiroAugmentation : K →+* ULift.{u} ℤ).toAlgebra
    let D := U.factorialHabiroEnvelope
    letI : Algebra K D := (U.factorialHabiroMap.comp
      (ULift.ringEquiv : K ≃+* Hab.Habiro).toRingHom).toAlgebra
    let I : Ideal D := Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar h)}
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
    let M := single.obj (ModuleCat.of K D)
    let tensor := (canonicalDerivedTensorProductFunctor K).obj M
    let baseChange := (derivedTensorProductRightUnitorIso M).inv ≫
      tensor.map (single.map (ModuleCat.ofHom (Algebra.linearMap K (ULift.{u} ℤ))))
    ∃! e : tensor.obj (single.obj (ModuleCat.of K (ULift.{u} ℤ))) ≅
        single.obj (ModuleCat.of K (D ⧸ I)),
      baseChange ≫ e.hom = single.map (ModuleCat.ofHom (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  let K := ULift.{u} Hab.Habiro
  let _ : Algebra K (ULift.{u} ℤ) :=
    (RingHom.ulift factorialHabiroAugmentation : K →+* ULift.{u} ℤ).toAlgebra
  let D := U.factorialHabiroEnvelope
  let _ : Algebra K D := (U.factorialHabiroMap.comp
    (ULift.ringEquiv : K ≃+* Hab.Habiro).toRingHom).toAlgebra
  let I : Ideal D := Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar h)}
  let a : K := ULift.up (Hab.ofS h)
  let aug := Algebra.linearMap K (ULift.{u} ℤ)
  let π := (Ideal.Quotient.mkₐ K I).toLinearMap
  have haug : Function.Exact (fun x : K => a • x) aug := by
    intro x
    change _ ↔ x ∈ Set.range (fun y : K => a * y)
    rw [show aug x = 0 ↔ factorialHabiroAugmentation x.down = 0 from ULift.ext_iff]
    rw [← RingHom.mem_ker, sw339_01_augmentation_ker, Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ => ⟨ULift.up y, ULift.ext hy.symm⟩,
      fun ⟨y, hy⟩ => ⟨y.down, congrArg ULift.down hy.symm⟩⟩
  have hs : Function.Surjective aug := by
    intro z
    refine ⟨ULift.up (Hab.ofS (Polynomial.C z.down)), ULift.ext ?_⟩
    exact (factorialHabiroAugmentation_ofS _).trans Polynomial.eval_C
  have ha : Function.Injective (fun x : K => a • x) := by
    intro x y hxy
    have hr := (Hab.isRegular_of_isTaylorOrCyclotomic Hab.isTaylorOrCyclotomic_h).left
    exact ULift.ext (hr (congrArg ULift.down hxy))
  have hscalar (x : D) : a • x = U.toFactorialHabiroEnvelope (U.factorialScalar h) * x := by
    calc
      a • x = algebraMap Hab.Habiro U.factorialHabiroEnvelope (Hab.ofS h) * x := rfl
      _ = _ := congrArg (fun y : D => y * x) (U.factorialHabiroMap_scalar h)
  have hπ : Function.Exact (fun x : D => a • x) π := by
    intro x
    change Ideal.Quotient.mk I x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar h)} ↔ _
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, (hscalar y).trans hy.symm⟩,
      fun ⟨y, hy⟩ => ⟨y, hy.symm.trans (hscalar y)⟩⟩
  have hm : Function.Injective (fun x : D => a • x) := by
    intro x y hxy
    change a • x = a • y at hxy
    rw [hscalar, hscalar] at hxy
    let x' : U.factorialGSystem.limit := x
    let y' : U.factorialGSystem.limit := y
    have hxy' : U.factorialGSystem.of (parameter (B(U))) * x' =
        U.factorialGSystem.of (parameter (B(U))) * y' := hxy
    have hreg : Function.Injective (U.factorialGSystem.of (parameter (B(U))) * ·) := by
      rw [sw339_01_factorialGSystem_eq]
      exact U.envelopeLimit_h_injective (sw339_01_isEnvelopePresentation U _hU)
    exact hreg hxy'
  exact sw339_01_derived_principal a (ModuleCat.ofHom aug) (ModuleCat.ofHom π)
    haug ha hs hπ hm Ideal.Quotient.mk_surjective

end Derived

section SpecialFiber

private theorem sw332_29_fractionalFiber (U : Presentation P R) (hU : U.HasFactorialEquations) :
    Nonempty (trunc (B(U)) 1 ≃ₐ[P] U.C) := by
  cases hU with
  | regular V =>
    exact ⟨(AlgEquiv.ofBijective _ (fractional_trunc V 0)).symm.trans
      (Classical.choice (integral_fiber V))⟩
  | locallyRegular => exact local_integral_fiber _ (by assumption)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Reduction of B modulo h into
the classical PD envelope, using the integral special-fibre identification. -/
@[expose] def factorialFiberReduction (U : Presentation P R) (hU : U.HasFactorialEquations) :
    B(U) →+* U.C :=
  let e : trunc (B(U)) 1 ≃ₐ[P] U.C := Classical.choice (by exact sw332_29_fractionalFiber U hU)
  e.toRingHom.comp (reduction (B(U)) 1)

section FiberComparison

private theorem sw339_01_fiber_regular_rho (V : Setup P R) :
    (V.toPresentation.factorialFiberReduction (.regular V)).comp V.fractionComparison.toRingHom =
      (OrderRing.onB V).rho := by
  let U := V.toPresentation
  let e := AlgEquiv.ofBijective (truncMap V.fractionComparison 1) (fractional_trunc V 0)
  let e' := Classical.choice (sw332_29_fractionalFiber U (.regular V))
  obtain ⟨d, hd⟩ := V.rho_factors
  obtain ⟨_, huniq⟩ := V.exists_fractionFibre
  let g := d.toAlgHom.comp ((truncMap (toCompletion V.B) 1).comp e.symm.toAlgHom)
  have he' : e'.toAlgHom = g := (huniq e'.toAlgHom).trans (huniq g).symm
  apply RingHom.ext
  intro x
  have hmk : e (reduction V.B 1 x) = reduction (B(U)) 1 (V.fractionComparison x) := rfl
  change e' (reduction (B(U)) 1 (V.fractionComparison x)) = V.rho (toCompletion V.B x)
  rw [hd, ← hmk]
  have h := congrArg (fun φ : trunc (B(U)) 1 →ₐ[P] U.C => φ (e (reduction V.B 1 x))) he'
  change e' (e (reduction V.B 1 x)) =
    d (truncMap (toCompletion V.B) 1 (e.symm (e (reduction V.B 1 x)))) at h
  rw [e.symm_apply_apply] at h
  exact h

private theorem sw339_01_fiber_orderRing_bounds {U : Presentation P R} {A : CommAlgCat.{u} P}
    (X : OrderRing U A) (n : ℕ) :
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    X.G n ≤ (F.level n).comap X.rho ∧
      ∀ c ∈ F.level (3 * n), ∃ b ∈ X.G n, X.rho b = c := by
  intro F
  refine ⟨fun b hb => ?_, fun c hc => ?_⟩
  · exact (Set.ext_iff.mp (X.rho_image_H n) (X.rho b)).mp ⟨b, X.G_le_H n hb, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := (Set.ext_iff.mp (X.rho_image_H (3 * n)) c).mpr hc
    exact ⟨b, X.H_three_le_G n hb, rfl⟩

private theorem sw339_01_fiber_regular_bounds (V : Setup P R) (n : ℕ) :
    let U := V.toPresentation
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    let ρ := U.factorialFiberReduction (.regular V)
    U.envelopeG n ≤ (F.level n).comap ρ ∧
      ∀ c ∈ F.level (3 * n), ∃ b ∈ U.envelopeG n, ρ b = c := by
  intro U F ρ
  let X := OrderRing.onB V
  have hρ (x : V.B) : ρ (V.fractionComparison x) = X.rho x :=
    RingHom.congr_fun (sw339_01_fiber_regular_rho V) x
  obtain ⟨hup, hdown⟩ := sw339_01_fiber_orderRing_bounds X n
  cases n with
  | zero =>
    refine ⟨?_, fun c hc => ?_⟩
    · have h0 : F.level 0 = ⊤ := by
        change ((0 : ℕ).factorial : U.specialEnvelope.object) •
          U.specialEnvelope.object.dividedPowers.pdFiltration 0 = ⊤
        rw [Nat.factorial_zero, Nat.cast_one, one_smul, DividedPowers.pdFiltration_zero]
      rw [h0, Ideal.comap_top]
      exact le_top
    · obtain ⟨b, _, hb⟩ := hdown c hc
      exact ⟨V.fractionComparison b, U.envelopeG_zero ▸ Submodule.mem_top, (hρ b).trans hb⟩
  | succ n =>
    constructor
    · intro b hb
      obtain ⟨y, hy, rfl⟩ := (U.mem_envelopeG_iff (n+1) b).mp hb
      obtain ⟨z, hz⟩ := (fractional_trunc V n).surjective (reduction (B(U)) (n+1) y)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      change reduction (B(U)) (n+1) (V.fractionComparison x) = reduction (B(U)) (n+1) y at hz
      have hτ : U.envelopeTau (n+1) (V.fractionComparison x) = U.envelopeTau (n+1) y := by
        let q : trunc (CommAlgCat.of P P) (n+1) →+* P ⧸ U.a ^ (n+1) :=
          Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right (n+1))
        let e := AlgEquiv.ofBijective _ (U.envelope_rational_trunc (n+1))
        exact congrArg (fun w : trunc (B(U)) (n+1) =>
          rationalMap q (e.symm (Algebra.TensorProduct.includeRight w))) hz
      have hx : x ∈ X.F (n+1) := by
        rw [V.onB_F_eq_comap, Ideal.mem_comap, U.mem_envelopeF_iff]
        exact hτ.trans ((U.mem_envelopeF_iff _ y).mp hy)
      have hred : reduction (B(U)) 1 (V.fractionComparison x) = reduction (B(U)) 1 y := by
        let k := Ideal.Quotient.factor (Ideal.pow_le_pow_right (show 1 ≤ n+1 by omega) :
          level (parameter (B(U))) (n+1) ≤ level (parameter (B(U))) 1)
        exact congrArg k hz
      have hr : ρ y = X.rho x :=
        (congrArg (fun w : trunc (B(U)) 1 =>
          Classical.choice (sw332_29_fractionalFiber U (.regular V)) w) hred.symm).trans (hρ x)
      let a := algebraMap P V.B (algebraMap S P (d (n+1)))
      have hax : a * x ∈ X.G (n+1) := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨x, hx, rfl⟩
      have key : ρ (V.fractionComparison (a * x)) = X.rho (a * x) := hρ _
      have ha : V.fractionComparison a = algebraMap P (B(U)) (algebraMap S P (d (n+1))) :=
        V.fractionComparison.commutes _
      rw [map_mul, ha, map_mul, hρ, ← hr, ← map_mul] at key
      rw [Ideal.mem_comap, key]
      exact hup hax
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := hdown c hc
      obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
      refine ⟨V.fractionComparison _, (U.mem_envelopeG_iff _ _).mpr
        ⟨V.fractionComparison x, ?_, ?_⟩, hρ _⟩
      · rw [V.onB_F_eq_comap] at hx
        exact hx
      · rw [smul_eq_mul, map_mul, AlgHom.commutes]

private theorem sw339_01_fiber_bounds (U : Presentation P R) (hU : U.HasFactorialEquations)
    (n : ℕ) :
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    let ρ := U.factorialFiberReduction hU
    U.factorialG n ≤ (F.level n).comap ρ ∧
      ∀ c ∈ F.level (3 * n), ∃ b ∈ U.factorialG n, ρ b = c := by
  simp only [sw339_01_factorialG_eq]
  cases hU with
  | regular V => exact sw339_01_fiber_regular_bounds V n
  | locallyRegular U poly =>
    have hρ : U.factorialFiberReduction (.locallyRegular U poly) = (OrderRing.localB U poly).rho :=
      (U.localRhoB_eq poly (Classical.choice (sw332_29_fractionalFiber U (.locallyRegular U poly)))).symm.trans
        (U.localRho_toCompletion poly).symm
    rw [hρ, U.envelopeG_eq_localB poly]
    exact sw339_01_fiber_orderRing_bounds (OrderRing.localB U poly) n

private theorem sw339_01_system_map_bijective {A C : Type*} [CommRing A] [CommRing C]
    (F : Masullo.System A) (G : Masullo.System C) (f : A →+* C) (hf : Function.Surjective f)
    (he : ∀ n, F.level n = (G.level n).comap f) :
    Function.Bijective (F.map G f id monotone_id (fun n => (he n).le)) := by
  let g (n : ℕ) := Ideal.quotientMap (G.level n) f (he n).le
  have hg (n : ℕ) : Function.Bijective (g n) :=
    ⟨Ideal.quotientMap_injective' (he n).ge, Ideal.quotientMap_surjective hf⟩
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext n
    exact (hg n).injective (congrArg (fun z : G.limit => z.val n) hxy)
  · intro y
    choose x hx using fun n => (hg n).surjective (y.val n)
    have hmem : x ∈ F.limit := by
      rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
      intro n
      apply (hg n).injective
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x (n+1))
      have he' : g (n+1) (Ideal.Quotient.mk (F.level (n+1)) b) = y.val (n+1) :=
        (congrArg (g (n+1)) hb).trans (hx (n+1))
      have hc := (congrArg (Ideal.Quotient.factor (G.anti (Nat.le_succ n))) he').trans
        ((G.compat y (Nat.le_succ n)).trans (hx n).symm)
      rw [← hb]
      exact hc
    exact ⟨⟨x, hmem⟩, Subtype.ext (funext hx)⟩

private theorem sw339_01_fiber_cofinal (U : Presentation P R) (hU : U.HasFactorialEquations) :
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    let ρ := U.factorialFiberReduction hU
    let K := U.factorialGSystem.addIdeal (Ideal.span {U.factorialScalar h})
    (∀ n, K.level n ≤ (F.level n).comap ρ) ∧
      ∀ n, (F.level (3 * n)).comap ρ ≤ K.level n := by
  intro F ρ K
  have hker : RingHom.ker ρ = Ideal.span {U.factorialScalar h} := by
    let e := Classical.choice (sw332_29_fractionalFiber U hU)
    apply Ideal.ext
    intro b
    rw [RingHom.mem_ker]
    change e (reduction (B(U)) 1 b) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff]
    refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
    rw [level, pow_one]
    rfl
  constructor
  · intro n
    rw [Masullo.System.addIdeal_level, ← hker]
    refine sup_le (sw339_01_fiber_bounds U hU n).1 (fun b hb => ?_)
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hb]
    exact (F.level n).zero_mem
  · intro n b hb
    obtain ⟨x, hx, hxb⟩ := (sw339_01_fiber_bounds U hU n).2 (ρ b) hb
    have hdiff : b - x ∈ Ideal.span {U.factorialScalar h} := by
      rw [← hker, RingHom.mem_ker, map_sub, hxb, sub_self]
    have hsum : x + (b - x) = b := by rw [add_comm, sub_add_cancel]
    exact hsum ▸ Submodule.add_mem_sup hx hdiff

end FiberComparison

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c8.
The special fibre is the factorial PD limit. At each index the identification
reduces a representative of the G-coordinate to C modulo n!Ī^[n]. -/
theorem factorialHabiroEnvelope_specialFiber (U : Presentation P R)
    (hU : U.HasFactorialEquations) :
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    let I : Ideal U.factorialHabiroEnvelope :=
      Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar h)}
    ∃! e : (U.factorialHabiroEnvelope ⧸ I) ≃+* F.limit,
      ∀ (z : U.factorialHabiroEnvelope) (n : ℕ) (b : B(U)),
        z.val n = Ideal.Quotient.mk _ b →
          (e (Ideal.Quotient.mk I z)).val n = Ideal.Quotient.mk _ (U.factorialFiberReduction hU b) := by
  intro F I
  let G := U.factorialGSystem
  let t := U.factorialScalar h
  let K := G.addIdeal (Ideal.span {t})
  let ρ := U.factorialFiberReduction hU
  let J : Masullo.System (B(U)) :=
    ⟨fun n => (F.level n).comap ρ, fun _ _ hij => Ideal.comap_mono (F.anti hij)⟩
  obtain ⟨hKJ, hJK⟩ := sw339_01_fiber_cofinal U hU
  have hc : G.ColonShrinks t := by
    change U.factorialGSystem.ColonShrinks (parameter (B(U)))
    rw [sw339_01_factorialGSystem_eq]
    simpa only [pow_one] using U.envelopeG_colonShrinks (sw339_01_isEnvelopePresentation U hU) 1
  have hρ : Function.Surjective ρ :=
    (Classical.choice (sw332_29_fractionalFiber U hU)).surjective.comp Ideal.Quotient.mk_surjective
  let e₁ : (U.factorialHabiroEnvelope ⧸ I) ≃+* K.limit := G.quotientAddIdealEquiv t hc
  let e₂ := K.cofinal J id (3 * ·) monotone_id (fun _ _ hij => Nat.mul_le_mul_left _ hij)
    hKJ hJK (fun _ => le_rfl) (fun n => by omega)
  let e₃ := RingEquiv.ofBijective _ (sw339_01_system_map_bijective J F ρ hρ (fun _ => rfl))
  let e := e₁.trans (e₂.trans e₃)
  have he (z : U.factorialHabiroEnvelope) (n : ℕ) (b : B(U))
      (hz : z.val n = Ideal.Quotient.mk (G.level n) b) :
      (e (Ideal.Quotient.mk I z)).val n = Ideal.Quotient.mk (F.level n) (ρ b) := by
    let k₁ := Ideal.quotientMap (J.level n) (RingHom.id _)
      (show K.level n ≤ (J.level n).comap (RingHom.id _) from hKJ n)
    let k₂ := Ideal.quotientMap (F.level n) ρ (show J.level n ≤ (F.level n).comap ρ from le_rfl)
    change k₂ (k₁ ((e₁ (Ideal.Quotient.mk I z)).val n)) = _
    have he₁ : e₁ (Ideal.Quotient.mk I z) = G.addIdealMap (Ideal.span {t}) z :=
      G.quotientAddIdealEquiv_mk t hc z
    have hcoord : (e₁ (Ideal.Quotient.mk I z)).val n = Ideal.Quotient.mk (K.level n) b := by
      refine (congrArg (fun w : K.limit => w.val n) he₁).trans ?_
      exact (G.addIdealMap_apply (Ideal.span {t}) z n).trans
        ((congrArg (Ideal.Quotient.factor (show G.level n ≤ K.level n from le_sup_left)) hz).trans
          (Ideal.Quotient.factor_mk _ _))
    rw [hcoord]
    rfl
  refine ⟨e, he, fun e' he' => ?_⟩
  apply RingEquiv.ext
  intro w
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  apply Subtype.ext
  funext n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val n)
  exact (he' z n b hb.symm).trans (he z n b hb.symm).symm

end SpecialFiber

section Naturality

section OrderMaps

private theorem sw339_01_orderProjection_natural {U : Presentation P R} {V : Presentation P' R'}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (r : ℕ+) :
    ∃ g : U.T r →+* V.T r,
      (V.factorialOrderProjection r).comp f.tensorMap = g.comp (U.factorialOrderProjection r) := by
  let q : P ⧸ U.a ^ r.val →+* P' ⧸ V.a ^ r.val :=
    Ideal.quotientMap _ f.toRingHom (Ideal.map_le_iff_le_comap.mp (by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr f.carries) r.val))
  let g : U.T r →+* V.T r := (rationalMap q).toRingHom
  let lU : Localization (adamsDenoms P) →+* U.T r :=
    IsLocalization.lift (M := adamsDenoms P) (g := U.toT r)
    (sw332_29_orderDenoms_are_units U r)
  let lV : Localization (adamsDenoms P') →+* V.T r :=
    IsLocalization.lift (M := adamsDenoms P') (g := V.toT r)
    (sw332_29_orderDenoms_are_units V r)
  have hl : lV.comp f.adamsMap = g.comp lU := by
    apply IsLocalization.ringHom_ext (adamsDenoms P)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, f.adamsMap_algebraMap, lU, lV, IsLocalization.lift_eq]
    symm
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  refine ⟨g, RingHom.ext fun x => ?_⟩
  change lV (V.toAmbient.multiplication V.J (f.tensorMap x)) =
    g (lU (U.toAmbient.multiplication U.J x))
  rw [f.multiplication_natural]
  exact RingHom.congr_fun hl _

end OrderMaps

private theorem sw332_29_factorialG_map {U : Presentation P R} {V : Presentation P' R'}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ) :
    U.factorialG n ≤ (V.factorialG n).comap f.tensorMap := by
  cases n with
  | zero => exact le_of_eq Ideal.comap_top.symm
  | succ n =>
    let r : ℕ+ := ⟨n + 1, n.succ_pos⟩
    obtain ⟨g, hg⟩ := sw339_01_orderProjection_natural f r
    intro x hx
    rw [factorialG, Submodule.mem_smul_pointwise_iff_exists] at hx
    rw [Ideal.mem_comap, factorialG, Submodule.mem_smul_pointwise_iff_exists]
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨f.tensorMap y, RingHom.mem_ker.mpr ?_, ?_⟩
    · have ev := RingHom.congr_fun hg y
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.mp hy, map_zero] at ev
      exact ev
    · simp only [smul_eq_mul, map_mul, f.tensorMap_scalar]

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. A map carrying (h,J) into (h,J′)
acts on the completed envelopes by its map on the G-coordinates. -/
@[expose] def factorialHabiroEnvelopeMap {U : Presentation P R} {V : Presentation P' R'}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.factorialHabiroEnvelope →+* V.factorialHabiroEnvelope :=
  U.factorialGSystem.map V.factorialGSystem f.tensorMap id monotone_id
    (by exact sw332_29_factorialG_map (U := U) (V := V) f)

private theorem sw332_29_factorialHabiroEnvelopeMap_scalar {U : Presentation P R}
    {V : Presentation P' R'} (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (t : S) :
    factorialHabiroEnvelopeMap (U := U) (V := V) f (U.toFactorialHabiroEnvelope (U.factorialScalar t)) =
      V.toFactorialHabiroEnvelope (V.factorialScalar t) := by
  exact (U.factorialGSystem.map_of V.factorialGSystem f.tensorMap id monotone_id _ _).trans
    (congrArg V.toFactorialHabiroEnvelope (f.tensorMap_scalar t))

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The map on the quotients of B
by the image of a scalar from S. -/
@[expose] def factorialScalarSourceMap {U : Presentation P R} {V : Presentation P' R'}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (t : S) :
    (B(U) ⧸ Ideal.span {U.factorialScalar t}) →+* (B(V) ⧸ Ideal.span {V.factorialScalar t}) :=
  Ideal.quotientMap _ f.tensorMap (by exact sw332_29_span_le_comap_span _ (f.tensorMap_scalar t))

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The map on the quotients of the
completed envelopes by the image of a scalar from S. -/
@[expose] def factorialScalarTargetMap {U : Presentation P R} {V : Presentation P' R'}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (t : S) :
    (U.factorialHabiroEnvelope ⧸ Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar t)}) →+*
      (V.factorialHabiroEnvelope ⧸ Ideal.span {V.toFactorialHabiroEnvelope (V.factorialScalar t)}) :=
  Ideal.quotientMap _ (factorialHabiroEnvelopeMap (U := U) (V := V) f)
    (by exact sw332_29_span_le_comap_span _ (sw332_29_factorialHabiroEnvelopeMap_scalar f t))

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c10.
The cyclotomic specialization isomorphism commutes with the maps induced by
each ambient Λ-map carrying (h,J) into (h,J′). -/
theorem factorialScalarReduction_cyclotomic_natural {U : Presentation P R}
    {V : Presentation P' R'} (_hU : U.HasFactorialEquations) (_hV : V.HasFactorialEquations)
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) {m s : ℕ} (hm : 1 < m) (hs : 1 ≤ s) :
    let t := Polynomial.cyclotomic m ℤ ^ s
    (factorialScalarTargetMap (U := U) (V := V) f t).comp (U.factorialScalarReduction t) =
      (V.factorialScalarReduction t).comp (factorialScalarSourceMap (U := U) (V := V) f t) := by
  have _ := hm
  have _ := hs
  intro t
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro b
  simp only [RingHom.comp_apply, factorialScalarTargetMap, factorialScalarReduction,
    factorialScalarSourceMap, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (U.factorialGSystem.map_of V.factorialGSystem
    f.tensorMap id monotone_id _ b)

end Naturality

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The countable coordinate
presentation satisfies the standing hypotheses and has a nonzero equation. -/
theorem factorialEquations_countable :
    ∃ U : Setup (MvPolynomial ℕ S) S,
      U.toPresentation.HasFactorialEquations ∧ U.indices = Set.univ ∧
      MvPolynomial.X 0 ∈ U.toPresentation.J ∧ (MvPolynomial.X 0 : MvPolynomial ℕ S) ≠ 0 := by
  obtain ⟨U, hIndices, _, hAug⟩ := countable_setup
  exact ⟨U, .regular U, hIndices, hAug 0, MvPolynomial.X_ne_zero _⟩

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. A joint witness is the presentation
by the countably many coordinates of S[T₀,T₁,…]. Its kernel has a nonzero
coordinate, and both the h-special fibre and the order-two fibre are nonzero. -/
theorem factorialSpecialization_countable_witness :
    ∃ U : Setup (MvPolynomial ℕ S) S,
      U.indices = Set.univ ∧ MvPolynomial.X 0 ∈ U.toPresentation.J ∧
      (MvPolynomial.X 0 : MvPolynomial ℕ S) ≠ 0 ∧
      Nontrivial (U.toPresentation.factorialHabiroEnvelope ⧸ Ideal.span {
        U.toPresentation.toFactorialHabiroEnvelope (U.toPresentation.factorialScalar h)}) ∧
      Nontrivial (U.toPresentation.factorialHabiroEnvelope ⧸ Ideal.span {
        U.toPresentation.toFactorialHabiroEnvelope
          (U.toPresentation.factorialScalar (Polynomial.cyclotomic 2 ℤ))}) := by
  obtain ⟨V, hV, hIndices, hX, hXne⟩ := factorialEquations_countable
  let U := V.toPresentation
  let f : S →+* ZMod 2 := (Int.castRingHom _).comp (Polynomial.evalRingHom 1)
  have hh : f h = 0 := by
    simp only [f, RingHom.comp_apply, sw332_29_evalOne_kills h (Ideal.mem_span_singleton_self h),
      map_zero]
  have hc : f (Polynomial.cyclotomic 2 ℤ) = 0 := by
    simp only [f, RingHom.comp_apply, Polynomial.cyclotomic_two, map_add,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
    decide
  let f₀ : (S ⧸ level (algebraMap S S h) 1) →+* ZMod 2 :=
    Ideal.Quotient.lift _ f (by
      rw [level, pow_one, Algebra.algebraMap_self_apply]
      exact fun x hx => RingHom.mem_ker.mp
        ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hh) hx))
  let g : B(U) →+* ZMod 2 := f₀.comp (U.specialAug.comp (U.factorialFiberReduction hV))
  have hg (t : S) : g (U.factorialScalar t) = f t := by
    have hρ (p : MvPolynomial ℕ S) :
        U.factorialFiberReduction hV (algebraMap _ (B(U)) p) = algebraMap _ U.C p :=
      (Classical.choice (sw332_29_fractionalFiber U hV)).commutes p
    change f₀ (U.specialAug (U.factorialFiberReduction hV
      (algebraMap _ (B(U)) (algebraMap S _ t)))) = _
    rw [hρ, show U.specialAug (algebraMap _ U.C (algebraMap S _ t)) =
        Ideal.Quotient.mk _ (V.ε (algebraMap S _ t)) from
      RingHom.congr_fun U.specialAug_spec.1 _, V.ε.commutes,
      show algebraMap S S t = t from Algebra.algebraMap_self_apply t]
    exact Ideal.Quotient.lift_mk _ _ _
  obtain ⟨N, -, hN⟩ := sw339_01_cyclotomic_shrinks U (m := 2) (by decide) 1 0
  have hkill : U.factorialGSystem.level N ≤ RingHom.ker g := by
    intro b hb
    obtain ⟨c, -, rfl⟩ := hN b hb
    rw [RingHom.mem_ker, map_mul, hg, pow_one, hc, zero_mul]
  let π : U.factorialHabiroEnvelope →+* B(U) ⧸ U.factorialGSystem.level N :=
    (Pi.evalRingHom _ N).comp U.factorialGSystem.limit.subtype
  let ψD := (Ideal.Quotient.lift _ g (fun b hb => RingHom.mem_ker.mp (hkill hb))).comp π
  have hnontrivial (t : S) (ht : f t = 0) :
      Nontrivial (U.factorialHabiroEnvelope ⧸
        Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar t)}) := by
    have h₀ : ψD (U.toFactorialHabiroEnvelope (U.factorialScalar t)) = 0 :=
      (Ideal.Quotient.lift_mk (U.factorialGSystem.level N) g
        (fun b hb => RingHom.mem_ker.mp (hkill hb))).trans ((hg t).trans ht)
    let J : Ideal U.factorialHabiroEnvelope :=
      Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar t)}
    have hJ : J ≤ RingHom.ker ψD :=
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr h₀)
    let ψ := Ideal.Quotient.lift J ψD (fun b hb => RingHom.mem_ker.mp (hJ hb))
    exact ψ.domain_nontrivial
  exact ⟨V, hIndices, hX, hXne, hnontrivial h hh, hnontrivial _ hc⟩

section ParameterNaturality

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. A map of presentations acts on
the limit of B/(GᵣB + hˢB) by the tensor map at each index r. -/
@[expose] def mixedMap {U : Presentation P R} {V : Presentation P' R'}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (s : ℕ) :
    (U.factorialGSystem.addIdeal (Ideal.span {U.factorialScalar (h ^ s)})).limit →+*
      (V.factorialGSystem.addIdeal (Ideal.span {V.factorialScalar (h ^ s)})).limit :=
  (U.factorialGSystem.addIdeal (Ideal.span {U.factorialScalar (h ^ s)})).map
    (V.factorialGSystem.addIdeal (Ideal.span {V.factorialScalar (h ^ s)}))
    f.tensorMap id monotone_id (by
      intro r
      rw [Masullo.System.addIdeal_level, Masullo.System.addIdeal_level]
      exact sup_le
        ((sw332_29_factorialG_map f r).trans (Ideal.comap_mono le_sup_left))
        ((sw332_29_span_le_comap_span _ (f.tensorMap_scalar (h ^ s))).trans
          (Ideal.comap_mono le_sup_right)))

private theorem addIdealMap_natural {A A' : Type*} [CommRing A] [CommRing A']
    (F : Masullo.System A) (G : Masullo.System A') (g : A →+* A') (I : Ideal A) (J : Ideal A')
    (hg : ∀ r, F.level r ≤ (G.level r).comap g)
    (hIJ : ∀ r, (F.addIdeal I).level r ≤ ((G.addIdeal J).level r).comap g) (x : F.limit) :
    (F.addIdeal I).map (G.addIdeal J) g id monotone_id hIJ (F.addIdealMap I x) =
      G.addIdealMap J (F.map G g id monotone_id hg x) := by
  apply Subtype.ext
  funext r
  rw [G.addIdealMap_apply]
  change Ideal.quotientMap _ g (hIJ r) ((F.addIdealMap I x).val r) =
    Ideal.Quotient.factor _ (Ideal.quotientMap _ g (hg r) (x.val r))
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val r)
  rw [F.addIdealMap_apply, ← hb, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c9.
For s ≥ 1 the identification of D_H/hˢ with the limit of B/(GᵣB + hˢB)
commutes with every ambient Λ-map carrying (h,J) into (h,J′). -/
theorem factorialParameterReduction_natural {U : Presentation P R} {V : Presentation P' R'}
    (_hU : U.HasFactorialEquations) (_hV : V.HasFactorialEquations)
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) {s : ℕ} (hs : 1 ≤ s) :
    (mixedMap (U := U) (V := V) f s).comp (U.factorialParameterReduction s) =
      (V.factorialParameterReduction s).comp (factorialScalarTargetMap (U := U) (V := V) f (h ^ s)) := by
  have _ := hs
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  exact addIdealMap_natural U.factorialGSystem V.factorialGSystem f.tensorMap
    (Ideal.span {U.factorialScalar (h ^ s)}) (Ideal.span {V.factorialScalar (h ^ s)}) _ _ x

end ParameterNaturality

end Masullo.ADII.Presentation
