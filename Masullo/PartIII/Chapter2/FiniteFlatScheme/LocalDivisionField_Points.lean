module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Datum
public import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
public import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Points_Imports

/-! Complete, Definition III.2.6.1.2, p. 273. The roots of a distinguished
factor of the level-m iterate form a cyclic module. The actions of the
automorphisms over L are scalar. Intertwining with relative Frobenius
one level higher shows they commute with a lift of Frobenius over K.
-/

noncomputable section
namespace Masullo.ADIII.DivisionRoots

open NumberField IsDedekindDomain IsLocalRing

section LocalTools
open TauCeti

section

/-- The invariant differential makes the derivative invertible in the generic fibre.
This is the separability argument from PrimePowerDivision applied to an arbitrary homomorphism. -/
private theorem divisionPolynomial_separable {A K : Type*} [CommRing A] [Field K]
    [Algebra A K] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {G G' : FormalGroup A} (f : FormalGroupHom G G')
    {P : Polynomial A} {U : PowerSeries A} (h : f.toPowerSeries.IsWeierstrassFactorization P U)
    (h₁ : algebraMap A K (PowerSeries.coeff 1 f.toPowerSeries) ≠ 0) :
    (P.map (algebraMap A K)).Separable := by
  let Q := P.map (algebraMap A K)
  let j := AdjoinRoot.mapAlgHom (Algebra.ofId A K) P Q (dvd_refl Q)
  let ψ := j.comp (h.algEquivQuotient.symm.toAlgHom.comp (Ideal.Quotient.mkₐ A _))
  have hpoly (p : Polynomial A) :
      ψ (p : PowerSeries A) = AdjoinRoot.mk Q (p.map (algebraMap A K)) := by
    have hp : h.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {P}) p) =
        Ideal.Quotient.mk _ (p : PowerSeries A) := by
      rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply]
      simp only [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
        Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id,
        Ideal.quotientEquivAlgOfEq_mk, id_eq]
    calc
      ψ (p : PowerSeries A) = j (h.algEquivQuotient.symm (Ideal.Quotient.mk _ (p : PowerSeries A))) := rfl
      _ = j (AdjoinRoot.mk P p) := congrArg j (h.algEquivQuotient.symm_apply_eq.mpr hp.symm)
      _ = _ := AdjoinRoot.map_mk (dvd_refl Q) p
  have hP : ψ (P : PowerSeries A) = 0 := (hpoly P).trans AdjoinRoot.mk_self
  have hu : IsUnit (ψ (PowerSeries.derivative f.toPowerSeries)) := by
    have hi : IsUnit G.invariantDifferential :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (G.constantCoeff_invariantDifferential ▸ isUnit_one)
    have hc : IsUnit (ψ (PowerSeries.C (PowerSeries.coeff 1 f.toPowerSeries))) := by
      rw [← PowerSeries.algebraMap_eq, ψ.commutes, IsScalarTower.algebraMap_apply A K]
      exact (isUnit_iff_ne_zero.mpr h₁).map (algebraMap K (AdjoinRoot Q))
    have hd := congrArg ψ f.subst_invariantDifferential_mul_derivative
    simp only [PowerSeries.smul_eq_C_mul, map_mul] at hd
    exact isUnit_of_mul_isUnit_right (hd ▸ hc.mul (hi.map ψ))
  have hd := congrArg ψ (congrArg PowerSeries.derivative h.eq_mul)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hP, zero_mul,
    zero_add, PowerSeries.derivative_coe] at hd
  have hunit : IsUnit (AdjoinRoot.mk Q Q.derivative) := by
    rw [hd, hpoly, ← Polynomial.derivative_map] at hu
    exact isUnit_of_mul_isUnit_right hu
  obtain ⟨x, hx⟩ := hunit.dvd
  obtain ⟨B, rfl⟩ := AdjoinRoot.mk_surjective x
  have he : AdjoinRoot.mk Q (1 - Q.derivative * B) = 0 := by
    rw [map_sub, map_one, map_mul, ← hx, sub_self]
  obtain ⟨C, hC⟩ := AdjoinRoot.mk_eq_zero.mp he
  exact ⟨C, B, by linear_combination -hC⟩
end

section

variable {F : Type*} {H : Type*} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H

/-- A compatible map carrying the maximal ideal onto the maximal ideal
makes the extension of completions valuative. -/
public theorem valuative [Algebra Kv Lw] (i : Ov →+* Rw)
    (hc : ∀ a : Ov, algebraMap Kv Lw (a : Kv) = (i a : Lw))
    (hm : (IsLocalRing.maximalIdeal Ov).map i = IsLocalRing.maximalIdeal Rw) :
    ValuativeExtension Kv Lw := by
  have he : (Valued.v.comap (algebraMap Kv Lw)).IsEquiv Valued.v := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    rw [Valuation.comap_apply, ← HeightOneSpectrum.mem_adicCompletionIntegers,
      ← HeightOneSpectrum.mem_adicCompletionIntegers]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hc ⟨x, hx⟩]; exact (i ⟨x, hx⟩).property⟩
    by_contra hn
    obtain ⟨hy, hy'⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      ((ValuationSubring.inv_mem_nonunits_iff Ov).mpr (Or.inr hn))
    have hz := Ideal.mem_map_of_mem i hy'
    rw [hm] at hz
    have hx0 : x ≠ 0 := fun h ↦ hn (by rw [h]; exact zero_mem _)
    have hinv : i ⟨x⁻¹, hy⟩ * (⟨_, hx⟩ : Rw) = 1 := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, ← hc, OneMemClass.coe_one]
      exact (map_mul (algebraMap Kv Lw) x⁻¹ x).symm.trans
        (by rw [inv_mul_cancel₀ hx0, map_one])
    exact (IsLocalRing.mem_maximalIdeal _).mp hz ⟨⟨_, _, hinv, (mul_comm _ _).trans hinv⟩, rfl⟩
  exact ⟨fun {x y} ↦ he x y⟩

/-- Translate the ideal equality in the datum into unramifiedness of valued fields. -/
public theorem unramified [Algebra Kv Lw] [ValuativeExtension Kv Lw] (i : Ov →+* Rw)
    (hc : ∀ a : Ov, algebraMap Kv Lw (a : Kv) = (i a : Lw))
    (hm : (IsLocalRing.maximalIdeal Ov).map i = IsLocalRing.maximalIdeal Rw) :
    TauCeti.IsUnramified Kv Lw := by
  let e := v.integerEquivAdicCompletionIntegers (K := F)
  let f := w.integerEquivAdicCompletionIntegers (K := H)
  let j := algebraMap (ValuativeRel.valuation Kv).integer (ValuativeRel.valuation Lw).integer
  have he : f.toRingHom.comp j = i.comp e.toRingHom := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact (w.coe_integerEquivAdicCompletionIntegers (j x)).trans
      ((congrArg (algebraMap Kv Lw) (v.coe_integerEquivAdicCompletionIntegers x).symm).trans
        (hc (e x)))
  apply (TauCeti.isUnramified_iff_map_maximalIdeal_eq Kv Lw).mpr
  have h := congrArg (fun p ↦ Ideal.map p (IsLocalRing.maximalIdeal
    (ValuativeRel.valuation Kv).integer)) he
  have he' : (IsLocalRing.maximalIdeal (ValuativeRel.valuation Kv).integer).map
      e.toRingHom = IsLocalRing.maximalIdeal Ov := IsLocalRing.map_ringEquiv_maximalIdeal e
  rw [← Ideal.map_map, ← Ideal.map_map, he', hm] at h
  apply (Ideal.relIsoOfBijective f.toRingHom f.bijective).symm.injective
  exact h.trans (IsLocalRing.map_ringEquiv_maximalIdeal f).symm

end
end LocalTools

universe uF uH

section Reduction

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "K" => v.adicCompletion F
local notation "L" => w.adicCompletion H
local notation "O" => v.adicCompletionIntegers F
local notation "R" => w.adicCompletionIntegers H

variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [Algebra (v.adicCompletionIntegers F) (w.adicCompletionIntegers H)]

private theorem reduction (D : RelativeLubinTateDatum v w) (n : ℕ) :
    (D.iterate n).map (residue R) = PowerSeries.X ^ (v.asIdeal.absNorm ^ n) := by
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  induction n with
  | zero => rw [D.iterate_zero, PowerSeries.map_X, pow_zero, pow_one]
  | succ n ih =>
    have ht : ((D.iterate n).map D.tau.toRingHom).map (residue R) =
        PowerSeries.X ^ (v.asIdeal.absNorm ^ n) := by
      apply PowerSeries.ext
      intro i
      have hi := congrArg (PowerSeries.coeff i) ih
      simp only [PowerSeries.coeff_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hi ⊢
      rw [D.tau_frob, hi, PowerSeries.coeff_X_pow]
      split
      · exact one_pow _
      · exact zero_pow hq
    have hs : PowerSeries.map (residue R) (D.iterate (n + 1)) =
        (((D.iterate n).map D.tau.toRingHom).map (residue R)).subst
          (D.frobHom.toPowerSeries.map (residue R)) := by
      rw [D.iterate_succ]
      exact PowerSeries.map_subst D.frobHom.hasSubst _
    rw [hs, ht, D.frob_reduction, PowerSeries.subst_pow (.X_pow hq),
      PowerSeries.subst_X (.X_pow hq), ← pow_mul, ← pow_succ']

variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω] [Algebra (v.adicCompletion F) Ω]
  [IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω] [IsAlgClosure (w.adicCompletion H) Ω]

/-- The division coordinates are the roots of a monic polynomial of degree q^m. -/
public theorem prepare (D : RelativeLubinTateDatum v w) (m : ℕ+) :
    ∃ W U, (D.iterate m).IsWeierstrassFactorization W U ∧
      W.natDegree = v.asIdeal.absNorm ^ (m : ℕ) := by
  have hn : (D.iterate m).map (residue R) ≠ 0 := by
    rw [reduction]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨W, U, hw⟩ := PowerSeries.exists_isWeierstrassFactorization hn
  refine ⟨W, U, hw, ?_⟩
  rw [hw.natDegree_eq_toNat_order_map, reduction, PowerSeries.order_X_pow]
  rfl

open TauCeti

private theorem iterate_hom (D : RelativeLubinTateDatum v w) (m : ℕ) :
    ∃ G : FormalGroup R, ∃ f : FormalGroupHom D.law G, f.toPowerSeries = D.iterate m := by
  induction m with
  | zero => exact ⟨_, FormalGroupHom.id D.law, (FormalGroupHom.id_toPowerSeries _).trans D.iterate_zero.symm⟩
  | succ n ih =>
    obtain ⟨G, f, hf⟩ := ih
    refine ⟨_, (f.map D.tau.toRingHom).comp D.frobHom, ?_⟩
    rw [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.map_toPowerSeries, hf, D.iterate_succ]

/-- The linear coefficient of the relative Frobenius is a uniformizer. -/
public theorem irreducible_linear (D : RelativeLubinTateDatum v w) :
    Irreducible (PowerSeries.coeff 1 D.frobHom.toPowerSeries) := by
  let x := PowerSeries.coeff 1 D.frobHom.toPowerSeries
  have hv : Valued.v (x : L) = WithZero.exp (-1 : ℤ) := by
    have h := D.frob_ord
    rw [adicOrd, neg_eq_iff_eq_neg] at h
    rw [← h, WithZero.exp_log]
    intro hz
    rw [hz, WithZero.log_zero] at h
    omega
  have hx : x ≠ 0 := by
    intro e
    rw [e, ZeroMemClass.coe_zero, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hp
  have hs : Ideal.span {x} = maximalIdeal R ^ n := by
    rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr hn
  have hh := w.valued_eq_exp_neg_of_span_eq_maximalIdeal_pow hs
  rw [hv, WithZero.exp_inj] at hh
  have : n = 1 := by omega
  rw [this, pow_one] at hs
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hs.symm

private theorem span_linear (D : RelativeLubinTateDatum v w) (m : ℕ) :
    Ideal.span {PowerSeries.coeff 1 (D.iterate m)} = maximalIdeal R ^ m := by
  have hp : Ideal.span {PowerSeries.coeff 1 D.frobHom.toPowerSeries} = maximalIdeal R := by
    exact (irreducible_linear D).maximalIdeal_eq.symm
  induction m with
  | zero =>
    rw [D.iterate_zero, PowerSeries.coeff_one_X, Ideal.span_singleton_one, pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    have ht := congrArg (Ideal.map D.tau.toRingHom) ih
    have htau : Ideal.map D.tau.toRingHom (maximalIdeal R) = maximalIdeal R :=
      map_ringEquiv_maximalIdeal D.tau
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow, htau] at ht
    rw [D.iterate_succ, PowerSeries.coeff_one_subst D.frobHom.zero_constantCoeff,
      Algebra.algebraMap_self_apply, PowerSeries.coeff_map,
      ← Ideal.span_singleton_mul_span_singleton, ht, hp, pow_succ]

private theorem contract (D : RelativeLubinTateDatum v w) (m : ℕ) (a : O)
    (h : algebraMap O R a ∈ maximalIdeal R ^ m) : a ∈ maximalIdeal O ^ m := by
  by_cases ha : a = 0
  · exact ha.symm ▸ Ideal.zero_mem _
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hp
  have hx : Ideal.span {a} = maximalIdeal O ^ n := by
    rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr hn
  have hy := congrArg (Ideal.map (algebraMap O R)) hx
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow, D.unramified] at hy
  rw [w.mem_maximalIdeal_pow_iff, w.valued_eq_exp_neg_of_span_eq_maximalIdeal_pow hy] at h
  rw [v.mem_maximalIdeal_pow_iff, v.valued_eq_exp_neg_of_span_eq_maximalIdeal_pow hx]
  exact h

/-- If a series vanishes on all the roots, division by the distinguished polynomial
forces its linear coefficient to lie in the m-th power of the maximal ideal. -/
private theorem linear_mem (D : RelativeLubinTateDatum v w) (m : ℕ)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U) (P : PowerSeries R)
    (ha : ∀ t : Ω, ∀ ht : Polynomial.aeval t W = 0, hw.isDistinguishedAt.aevalRoot ht P = 0) :
    PowerSeries.coeff 1 P ∈ maximalIdeal R ^ m := by
  classical
  obtain ⟨G, f, hf⟩ := iterate_hom D m
  have hlin := span_linear D m
  have hsep := divisionPolynomial_separable («K» := L) f (hf.symm ▸ hw) (by
    rw [hf]
    have hn := w.valued_eq_exp_neg_of_span_eq_maximalIdeal_pow hlin
    intro hz
    exact WithZero.exp_ne_zero (hn.symm.trans ((congrArg Valued.v hz).trans (map_zero _))))
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  have hc : (W.rootSet Ω).ncard = W.natDegree := by
    rw [← Polynomial.rootSet_map Ω (L), ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _),
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R L)]
  obtain ⟨q, r, hr⟩ := PowerSeries.exists_isWeierstrassDivision
    P hw.map_ne_zero
  have he := hr.eq_mul_add
  have hr0 : r = 0 := by
    by_contra hn
    have hs : W.rootSet Ω ⊆ (r.map (algebraMap R L)).rootSet Ω := by
      intro t ht
      have ht' := Polynomial.aeval_eq_zero_of_mem_rootSet ht
      have hz := congrArg (hw.isDistinguishedAt.aevalRoot ht') hw.eq_mul
      rw [map_mul, hw.isDistinguishedAt.aevalRoot_coe, ht', zero_mul] at hz
      have hh := congrArg (hw.isDistinguishedAt.aevalRoot ht') he
      rw [ha t ht', map_add,
        map_mul, hz, zero_mul, zero_add, hw.isDistinguishedAt.aevalRoot_coe] at hh
      have hn' : r.map (algebraMap R L) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective R L)).mpr hn
      rw [Polynomial.mem_rootSet_of_ne hn', Polynomial.aeval_map_algebraMap]
      exact hh.symm
    have hl := (Set.ncard_le_ncard hs).trans (Polynomial.ncard_rootSet_le _ _)
    rw [hc, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R L),
      hw.natDegree_eq_toNat_order_map] at hl
    have hd := hr.degree_lt
    exact (not_lt_of_ge hl) ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr hd)
  rw [hr0, Polynomial.coe_zero, add_zero] at he
  have hc1 := congrArg (PowerSeries.coeff 1) he
  rw [PowerSeries.coeff_one_mul,
    ← hf, f.zero_constantCoeff, mul_zero, add_zero, hf] at hc1
  rw [hc1, ← hlin]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

/-- A scalar fixing every point is congruent to one modulo the level. -/
public theorem detect_identity (D : RelativeLubinTateDatum v w) (m : ℕ)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U) (a : O)
    (ha : ∀ t : Ω, ∀ ht : Polynomial.aeval t W = 0,
      hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries = t) :
    a - 1 ∈ maximalIdeal O ^ m := by
  apply contract D
  have hc := linear_mem (Ω := Ω) D m hw ((D.action.act a).toPowerSeries - PowerSeries.X)
    (fun t ht ↦ by rw [map_sub, ha t ht, hw.isDistinguishedAt.aevalRoot_X, sub_self])
  rw [map_sub, D.action.coeff_one_act, PowerSeries.coeff_one_X] at hc
  rwa [map_sub, map_one]

private theorem stable_scalar (D : RelativeLubinTateDatum v w) (n : ℕ) (a : O) :
    D.iterate n ∣ (D.iterate n).subst (D.action.act a).toPowerSeries := by
  open PowerSeries in
    induction n with
    | zero =>
      rw [D.iterate_zero, subst_X (D.action.act a).hasSubst]
      exact X_dvd_iff.mpr (D.action.act a).zero_constantCoeff
    | succ n ih =>
      have hs : HasSubst ((D.action.act a).toPowerSeries.map D.tau.toRingHom) :=
        .of_constantCoeff_zero' (by rw [constantCoeff_map, (D.action.act a).zero_constantCoeff,
          map_zero])
      rw [D.iterate_succ, subst_comp_subst_apply D.frobHom.hasSubst (D.action.act a).hasSubst,
        D.frob_intertwine, ← subst_comp_subst_apply hs D.frobHom.hasSubst]
      have hd := map_dvd (PowerSeries.map D.tau.toRingHom) ih
      have he : PowerSeries.map D.tau.toRingHom
          ((D.iterate n).subst (D.action.act a).toPowerSeries) =
          ((D.iterate n).map D.tau.toRingHom).subst
            ((D.action.act a).toPowerSeries.map D.tau.toRingHom) :=
        PowerSeries.map_subst (D.action.act a).hasSubst _
      rw [he] at hd
      obtain ⟨u, hu⟩ := hd
      rw [hu, subst_mul D.frobHom.hasSubst]
      exact dvd_mul_right _ _

private theorem scalar_root (D : RelativeLubinTateDatum v w) (m : ℕ)
    [Algebra R Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U)
    {t : Ω} (ht : Polynomial.aeval t W = 0) (a : O) :
    Polynomial.aeval (hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries) W = 0 := by
  let e := hw.isDistinguishedAt.aevalRoot ht
  let s : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom (D.action.act a).hasSubst
  have hz : e (D.iterate m) = 0 := by
    rw [hw.eq_mul, map_mul]
    exact mul_eq_zero_of_left ((hw.isDistinguishedAt.aevalRoot_coe ht W).trans ht) _
  have hn : (e.comp s) (D.iterate m) = 0 := by
    obtain ⟨b, hb⟩ := stable_scalar D m a
    rw [AlgHom.comp_apply]
    dsimp only [s]
    rw [PowerSeries.coe_substAlgHom, hb, map_mul, hz, zero_mul]
  rw [hw.eq_mul, map_mul, (hw.isUnit.map (e.comp s)).mul_left_eq_zero] at hn
  rw [hw.isDistinguishedAt.aeval_aevalRoot ht W (D.action.act a).hasSubst]
  simpa only [AlgHom.comp_apply, s, PowerSeries.coe_substAlgHom] using hn

private theorem primitive_point (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U) :
    ∃ (t : Ω) (ht : Polynomial.aeval t W = 0),
      ∀ a b : O, hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries =
        hw.isDistinguishedAt.aevalRoot ht (D.action.act b).toPowerSeries →
        a - b ∈ maximalIdeal O ^ (m : ℕ) := by
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  let d := π ^ ((m : ℕ) - 1)
  have hd : d ∉ maximalIdeal O ^ (m : ℕ) := by
    have he : Ideal.span {d} = maximalIdeal O ^ ((m : ℕ) - 1) := by
      rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow]
    rw [v.mem_maximalIdeal_pow_iff, v.valued_eq_exp_neg_of_span_eq_maximalIdeal_pow he,
      WithZero.exp_le_exp]
    have := m.pos
    omega
  have hpnt : ∃ (t : Ω) (ht : Polynomial.aeval t W = 0),
      hw.isDistinguishedAt.aevalRoot ht (D.action.act d).toPowerSeries ≠ 0 := by
    by_contra! hn
    apply hd
    have h := detect_identity (Ω := Ω) D m hw (d + 1) (by
      intro t ht
      obtain ⟨u, _, hu⟩ := D.action.exists_act_sub_act_eq_mul (d + 1) 1
      have he := congrArg (hw.isDistinguishedAt.aevalRoot ht) hu
      rw [add_sub_cancel_right, D.action.act_one, FormalGroupHom.id_toPowerSeries, map_sub,
        hw.isDistinguishedAt.aevalRoot_X, map_mul, hn t ht, zero_mul] at he
      exact sub_eq_zero.mp he)
    rwa [add_sub_cancel_right] at h
  obtain ⟨t, ht, hne⟩ := hpnt
  refine ⟨t, ht, fun a b h ↦ ?_⟩
  obtain ⟨u, hu, he⟩ := D.action.exists_act_sub_act_eq_mul a b
  have hm := congrArg (hw.isDistinguishedAt.aevalRoot ht) he
  rw [map_sub, h, sub_self, map_mul, eq_comm, (hu.map _).mul_left_eq_zero] at hm
  rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  by_contra hn
  have hab : a - b ≠ 0 := fun hz ↦ hn (by rw [hz]; exact dvd_zero _)
  obtain ⟨n, hpow⟩ := IsDiscreteValuationRing.associated_pow_irreducible hab hp
  have hl : n < (m : ℕ) := lt_of_not_ge fun h ↦ hn ((pow_dvd_pow _ h).trans hpow.symm.dvd)
  obtain ⟨f, hf⟩ := D.action.act_dvd_act_of_dvd
    (hpow.dvd.trans (pow_dvd_pow _ (show n ≤ (m : ℕ) - 1 by omega)))
  apply hne
  dsimp only [d]
  rw [hf, map_mul, hm, zero_mul]

/-- A primitive point generates all the division points, with the action on it
depending only on the scalar modulo the level. -/
public theorem exists_generator (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U) :
    ∃ (t : Ω) (ht : Polynomial.aeval t W = 0),
      (∀ a b : O, a - b ∈ maximalIdeal O ^ (m : ℕ) →
        hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries =
        hw.isDistinguishedAt.aevalRoot ht (D.action.act b).toPowerSeries) ∧ ∀ y ∈ W.rootSet Ω,
      ∃ a : O, hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries = y := by
  classical
  obtain ⟨t, ht, hi⟩ := primitive_point (Ω := Ω) D m hw
  let lift (r : 𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) := (Ideal.Quotient.mk_surjective r).choose
  have hlift (r : 𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) : Ideal.Quotient.mk _ (lift r) = r :=
    (Ideal.Quotient.mk_surjective r).choose_spec
  let f (r : 𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) : W.rootSet Ω :=
    ⟨_, hw.isDistinguishedAt.monic.mem_rootSet.mpr (scalar_root D m hw ht
      (algebraMap (𝓞 F) O (lift r)))⟩
  have hinj : Function.Injective f := by
    intro r s h
    have hn := hi (algebraMap (𝓞 F) O (lift r)) (algebraMap (𝓞 F) O (lift s))
      (congrArg Subtype.val h)
    rw [← map_sub] at hn
    rw [← hlift r, ← hlift s, Ideal.Quotient.eq,
      ← HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers
        («K» := F) (v := v) (m : ℕ)]
    exact hn
  have hc : Nat.card (W.rootSet Ω) ≤ Nat.card (𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) := by
    rw [Nat.card_coe_set_eq, ← Ideal.absNorm_eq_natCard, map_pow]
    apply (Polynomial.ncard_rootSet_le _ _).trans
    rw [hw.natDegree_eq_toNat_order_map, reduction, PowerSeries.order_X_pow]
    exact le_rfl
  have hs := (hinj.bijective_of_nat_card_le hc).2
  refine ⟨t, ht, ?_, fun y hy ↦ ?_⟩
  · intro a b hab
    obtain ⟨r,hr⟩ := hs ⟨_, hw.isDistinguishedAt.monic.mem_rootSet.mpr
      (scalar_root D m hw ht a)⟩
    obtain ⟨s,hs'⟩ := hs ⟨_, hw.isDistinguishedAt.monic.mem_rootSet.mpr
      (scalar_root D m hw ht b)⟩
    have h₁ := hi (algebraMap (𝓞 F) O (lift r)) a (congrArg Subtype.val hr)
    have h₂ := hi (algebraMap (𝓞 F) O (lift s)) b (congrArg Subtype.val hs')
    have hrs : r = s := by
      rw [← hlift r, ← hlift s, Ideal.Quotient.eq,
        ← HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers
          («K» := F) (v := v) (m : ℕ)]
      have hh := sub_mem (add_mem h₁ hab) h₂
      rw [sub_add_sub_cancel, sub_sub_sub_cancel_right, ← map_sub] at hh
      exact hh
    exact congrArg Subtype.val (hr.symm.trans ((congrArg f hrs).trans hs'))
  obtain ⟨r, hr⟩ := (hinj.bijective_of_nat_card_le hc).2 ⟨y, hy⟩
  exact ⟨algebraMap (𝓞 F) O (lift r), congrArg Subtype.val hr⟩

/-- A lift acting by a given scalar on a generator acts by it on every root. -/
public theorem extend_scalar (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U)
    {t : Ω} (ht : Polynomial.aeval t W = 0)
    (hg : ∀ y ∈ W.rootSet Ω,
      ∃ a : O, hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries = y)
    (σ : Gal(Ω/K)) (hs : ∀ c : L, σ (algebraMap L Ω c) = algebraMap L Ω c)
    (a : O) (ha : σ t = hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries)
    (y : Ω) (hy : Polynomial.aeval y W = 0) :
    σ y = hw.isDistinguishedAt.aevalRoot hy (D.action.act a).toPowerSeries := by
  let ψ := (AlgEquiv.ofCommutes σ.toRingEquiv hs).toAlgHom.restrictScalars R
  let e := hw.isDistinguishedAt.aevalRoot ht
  obtain ⟨b, hb⟩ := hg y (hw.isDistinguishedAt.monic.mem_rootSet.mpr hy)
  have h1 := hw.isDistinguishedAt.eq_aevalRoot (scalar_root D m hw ht a)
    (φ := ψ.comp e) (by
      rw [AlgHom.comp_apply]
      have he : e PowerSeries.X = t := hw.isDistinguishedAt.aevalRoot_X ht
      rw [he]
      exact ha)
  have h2 := hw.isDistinguishedAt.eq_aevalRoot hy
    (φ := e.comp (PowerSeries.substAlgHom (D.action.act b).hasSubst)) (by
      rw [AlgHom.comp_apply, PowerSeries.substAlgHom_X]; exact hb)
  have h := DFunLike.congr_fun h1 (D.action.act b).toPowerSeries
  rw [← hw.isDistinguishedAt.aevalRoot_subst ht (D.action.act a).hasSubst,
    ← D.action.act_mul_toPowerSeries, mul_comm b a, D.action.act_mul_toPowerSeries] at h
  have h' := DFunLike.congr_fun h2 (D.action.act a).toPowerSeries
  rw [AlgHom.comp_apply, PowerSeries.coe_substAlgHom] at h'
  exact (congrArg σ hb.symm).trans (h.trans h')

section Descent

variable [Algebra (w.adicCompletionIntegers H) Ω]
  [IsScalarTower (w.adicCompletionIntegers H) (w.adicCompletion H) Ω]

private theorem scalar (D : RelativeLubinTateDatum v w) (m : ℕ+)
    {W : Polynomial R} {U : PowerSeries R} (hw : (D.iterate m).IsWeierstrassFactorization W U)
    (η : Gal(Ω/K)) (hη : ∀ c : L, η (algebraMap L Ω c) = algebraMap L Ω c) :
    ∃ a : O, ∀ e : PowerSeries R →ₐ[R] Ω, e (D.iterate m) = 0 →
      η (e PowerSeries.X) = e (D.action.act a).toPowerSeries := by
  obtain ⟨t, ht, -, hg⟩ := exists_generator (Ω := Ω) D m hw
  let ψ := (AlgEquiv.ofCommutes η.toRingEquiv hη).toAlgHom.restrictScalars R
  have ht' : Polynomial.aeval (ψ t) W = 0 := by
    rw [Polynomial.aeval_algHom_apply, ht, map_zero]
  obtain ⟨a, ha⟩ := hg _ (hw.isDistinguishedAt.monic.mem_rootSet.mpr ht')
  refine ⟨a, fun e he ↦ ?_⟩
  rw [hw.eq_mul, map_mul, (hw.isUnit.map e).mul_left_eq_zero, PowerSeries.algHom_coe_eq_aeval] at he
  exact (extend_scalar D m hw ht hg η hη a ha.symm _ he).trans
    (DFunLike.congr_fun (hw.isDistinguishedAt.eq_aevalRoot he (φ := e) rfl).symm _)

private theorem iterate_dvd (D : RelativeLubinTateDatum v w) (m : ℕ) :
    D.iterate m ∣ D.iterate (m+1) := by
  induction m with
  | zero =>
    obtain ⟨_, f, hf⟩ := iterate_hom D 1
    rw [D.iterate_zero, ← hf]
    exact PowerSeries.X_dvd_iff.mpr f.zero_constantCoeff
  | succ m ih =>
    have h := map_dvd (PowerSeries.map D.tau.toRingHom) ih
    have h' := map_dvd (PowerSeries.substAlgHom D.frobHom.hasSubst) h
    simp only [PowerSeries.coe_substAlgHom] at h'
    rw [D.iterate_succ m, D.iterate_succ (m+1)]
    exact h'

/-- Compare the scalar of η at level m+1 with that of its Frobenius conjugate
at level m. Intertwining and cancellation of the linear term of Frobenius give
equality of the scalars modulo the m-th power of the maximal ideal. -/
private theorem commute_frobenius (D : RelativeLubinTateDatum v w) (m : ℕ+)
    {W : Polynomial R} {U : PowerSeries R} (hw : (D.iterate m).IsWeierstrassFactorization W U)
    (σ η : Gal(Ω/K)) (hs : ∀ c : R, σ (algebraMap R Ω c) = algebraMap R Ω (D.tau c))
    (he : ∀ c : L, η (algebraMap L Ω c) = algebraMap L Ω c)
    (he' : ∀ c : L, (σ⁻¹ * η * σ) (algebraMap L Ω c) = algebraMap L Ω c) :
    ∀ t ∈ W.rootSet Ω, η (σ t) = σ (η t) := by
  obtain ⟨V, B, hv, -⟩ := prepare D (m+1)
  obtain ⟨a, ha⟩ := scalar D (m+1) hv η he
  obtain ⟨b, hb⟩ := scalar D m hw _ he'
  let P := D.frobHom.toPowerSeries
  have heq (t : Ω) (ht : Polynomial.aeval t V = 0) :
      hv.isDistinguishedAt.aevalRoot ht (P.subst (D.action.act a).toPowerSeries -
        P.subst (D.action.act b).toPowerSeries) = 0 := by
    let e := hv.isDistinguishedAt.aevalRoot ht
    have hz : e (D.iterate (m+1 : ℕ+)) = 0 := by
      rw [hv.eq_mul, map_mul]
      exact mul_eq_zero_of_left ((hv.isDistinguishedAt.aevalRoot_coe ht V).trans ht) _
    let f := e.comp (PowerSeries.substAlgHom D.frobHom.hasSubst)
    let g : PowerSeries R →ₐ[R] Ω :=
      { toRingHom := σ.symm.toRingHom.comp (f.toRingHom.comp (PowerSeries.map D.tau.toRingHom))
        commutes' := by
          intro x
          apply σ.injective
          exact (σ.apply_symm_apply (f (PowerSeries.map D.tau.toRingHom
            (algebraMap R (PowerSeries R) x)))).trans (by
              rw [PowerSeries.algebraMap_eq, PowerSeries.map_C,
                ← PowerSeries.algebraMap_eq, f.commutes, hs]; rfl) }
    have hgf (u : PowerSeries R) :
        g u = σ.symm (e ((u.map D.tau.toRingHom).subst P)) := by
      have hh : g u = σ.symm (f (u.map D.tau.toRingHom)) := rfl
      rw [hh]
      dsimp only [f, P]
      rw [AlgHom.comp_apply, PowerSeries.coe_substAlgHom]
    have hg : g (D.iterate m) = 0 := by
      rw [PNat.add_coe, PNat.one_coe, D.iterate_succ] at hz
      rw [hgf]
      exact (congrArg σ.symm hz).trans (map_zero _)
    have hgX : g PowerSeries.X = σ.symm (e P) := by
      exact congrArg (fun x ↦ σ.symm (f x)) (PowerSeries.map_X D.tau.toRingHom) |>.trans
        (congrArg (fun x ↦ σ.symm (e x)) (PowerSeries.substAlgHom_X D.frobHom.hasSubst))
    let hη : Ω →ₐ[R] Ω := (AlgEquiv.ofCommutes η.toRingEquiv he).toAlgHom.restrictScalars R
    have e' : hη.comp e = e.comp (PowerSeries.substAlgHom (D.action.act a).hasSubst) := by
      apply hv.isDistinguishedAt.algHom_ext
      · dsimp only [e]
        rw [AlgHom.comp_apply, hv.isDistinguishedAt.aevalRoot_coe, ht, map_zero]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, PowerSeries.substAlgHom_X]
      exact ha e hz
    have h := hb g hg
    rw [hgX, AlgEquiv.mul_apply, AlgEquiv.mul_apply, σ.apply_symm_apply, hgf, AlgEquiv.aut_inv] at h
    have h' : η (e P) = e (((D.action.act b).toPowerSeries.map D.tau.toRingHom).subst P) :=
      σ.symm.injective h
    dsimp only [P]
    rw [map_sub, sub_eq_zero, D.frob_intertwine b]
    have hP := DFunLike.congr_fun e' P
    rw [AlgHom.comp_apply, AlgHom.comp_apply, PowerSeries.coe_substAlgHom] at hP
    exact hP.symm.trans h'
  have hmem := linear_mem D (m+1 : ℕ+) hv _ heq
  rw [map_sub, PowerSeries.coeff_one_subst (D.action.act a).zero_constantCoeff,
    PowerSeries.coeff_one_subst (D.action.act b).zero_constantCoeff,
    Algebra.algebraMap_self_apply, D.action.coeff_one_act,
    D.action.coeff_one_act, ← mul_sub, ← map_sub] at hmem
  have hab : a - b ∈ maximalIdeal O ^ (m : ℕ) := by
    have hp : Ideal.span {PowerSeries.coeff 1 P} = maximalIdeal R := by
      have h := span_linear D (0+1)
      rw [D.iterate_succ 0, zero_add, pow_one, D.iterate_zero, PowerSeries.map_X,
        PowerSeries.subst_X D.frobHom.hasSubst] at h
      exact h
    have hn := ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hp.symm).ne_zero
    rw [PNat.add_coe, PNat.one_coe, ← hp, Ideal.span_singleton_pow, pow_succ',
      Ideal.mem_span_singleton, mul_dvd_mul_iff_left hn] at hmem
    apply contract D
    rwa [← hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨t, ht, hi, hg⟩ := exists_generator (Ω := Ω) D m hw
  let e := hw.isDistinguishedAt.aevalRoot ht
  have hz : e (D.iterate m) = 0 := by
    rw [hw.eq_mul, map_mul]
    exact mul_eq_zero_of_left ((hw.isDistinguishedAt.aevalRoot_coe ht W).trans ht) _
  have ha' : η t = e (D.action.act a).toPowerSeries := by
    obtain ⟨c, hc⟩ := iterate_dvd D m
    have hz' : e (D.iterate (m+1 : ℕ+)) = 0 := by
      rw [PNat.add_coe, PNat.one_coe, hc, map_mul, hz, zero_mul]
    exact (congrArg η (hw.isDistinguishedAt.aevalRoot_X ht).symm).trans (ha e hz')
  have hb' : (σ⁻¹ * η * σ) t = e (D.action.act b).toPowerSeries :=
    (congrArg (σ⁻¹ * η * σ) (hw.isDistinguishedAt.aevalRoot_X ht).symm).trans (hb e hz)
  have hsame : e (D.action.act a).toPowerSeries = e (D.action.act b).toPowerSeries := by
    exact hi a b hab
  intro y hy
  have hy' := Polynomial.aeval_eq_zero_of_mem_rootSet hy
  have heq' := (extend_scalar D m hw ht hg _ he' a (hb'.trans hsame.symm) y hy').trans
    (extend_scalar D m hw ht hg _ he a ha' y hy').symm
  exact (σ.apply_symm_apply (η (σ y))).symm.trans (congrArg σ heq')

end Descent

section GroupLemma

/-- If the quotient is cyclic, commutation on the subfield can be checked on
the kernel and one lift of a generator. The commutator then fixes the subfield. -/
private theorem abelian_of_commute {k A Γ : Type*} [Field k] [CharZero k] [Field A]
    [Algebra k A] [IsAlgClosure k A] [Group Γ] (ρ : Gal(A/k) →* Γ)
    (σ : Gal(A/k)) (gen : ∀ x, ∃ n : ℕ, ρ x = ρ σ ^ n)
    (E : IntermediateField k A)
    (hs : ∀ a, ρ a = 1 → ∀ z ∈ E, a z ∈ E)
    (hab : ∀ a, ρ a = 1 → ∀ b, ρ b = 1 → ∀ z ∈ E, a (b z) = b (a z))
    (hf : ∀ a, ρ a = 1 → ∀ z ∈ E, a (σ z) = σ (a z)) :
    IsAbelianGalois k E := by
  have hp (n : ℕ) (a : Gal(A/k)) (ha : ρ a = 1) (z : A) (hz : z ∈ E) :
      a ((σ ^ n) z) = (σ ^ n) (a z) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      have hc := ih (σ⁻¹ * a * σ) (by rw [map_mul, map_mul, map_inv, ha, mul_one, inv_mul_cancel])
      have h : (σ⁻¹ * a * σ) z = a z := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hf a ha z hz, ← AlgEquiv.mul_apply,
          inv_mul_cancel, AlgEquiv.one_apply]
      rw [h] at hc
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hc, AlgEquiv.mul_apply,
        AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ σ⁻¹, mul_inv_cancel, AlgEquiv.one_apply]
  have hd (x : Gal(A/k)) : ∃ n : ℕ, ∃ a, ρ a = 1 ∧ x = σ ^ n * a := by
    obtain ⟨n, hn⟩ := gen x
    exact ⟨n, (σ ^ n)⁻¹ * x, by rw [map_mul, map_inv, map_pow, hn, inv_mul_cancel],
      (mul_inv_cancel_left _ _).symm⟩
  have hc (x y : Gal(A/k)) (z : A) (hz : z ∈ E) : x (y z) = y (x z) := by
    obtain ⟨n, a, ha, rfl⟩ := hd x
    obtain ⟨l, b, hb, rfl⟩ := hd y
    simp only [AlgEquiv.mul_apply]
    rw [hp l a ha _ (hs b hb z hz), hp n b hb _ (hs a ha z hz), hab a ha b hb z hz,
      ← AlgEquiv.mul_apply (σ ^ n) (σ ^ l), ← AlgEquiv.mul_apply (σ ^ l) (σ ^ n),
      ← pow_add, ← pow_add, add_comm n l]
  rw [← le_maximalAbelianExtension_iff, maximalAbelianExtension_eq_fixedField_inf_separableClosure,
    (separableClosure.eq_top_iff k A).mpr inferInstance, inf_top_eq,
    IntermediateField.le_fixedField_iff_le_fixingSubgroup]
  refine Subgroup.topologicalClosure_minimal _ ?_ E.fixingSubgroup_isClosed_of_isAlgebraic
  refine Subgroup.commutator_le.mpr fun x _ y _ ↦ (E.mem_fixingSubgroup_iff _).mpr fun z hz ↦ ?_
  rw [commutatorElement_def, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    hc x⁻¹ y⁻¹ z hz, ← AlgEquiv.mul_apply y y⁻¹, mul_inv_cancel, AlgEquiv.one_apply,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end GroupLemma

/-- The automorphism τ in the datum is the restriction of arithmetic Frobenius. -/
public theorem frobenius_lift (D : RelativeLubinTateDatum v w) [ValuativeExtension K L]
    [FiniteDimensional K L] [IsUnramified K L] [IsGalois K L] (x : R) :
    frobeniusAlgEquiv («K» := K) («L» := L) (x : L) = (D.tau x : L) := by
  let e : L ≃+* L := IsFractionRing.ringEquivOfRingEquiv D.tau
  have he (c : R) : e (c : L) = (D.tau c : L) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap D.tau c
  have hfix (c : O) : e (algebraMap K L (c : K)) = algebraMap K L (c : K) := by
    rw [D.compat, he, D.tau_fix]
  let g : Gal(L/K) := AlgEquiv.ofCommutes e (by
    intro c
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O c
    simp only [map_div₀]
    exact congrArg₂ (· / ·) (hfix a) (hfix b))
  have hg : g = frobeniusAlgEquiv («K» := K) («L» := L) := by
    refine eq_frobeniusAlgEquiv_of_valuation_sub_pow_lt_one g ?_
    intro c
    rw [v.natCard_residueField_adicCompletion_eq_absNorm]
    let i := w.integerEquivAdicCompletionIntegers («K» := H)
    let z := D.tau (i c) - i c ^ v.asIdeal.absNorm
    have hz : ¬ IsUnit z := (mem_maximalIdeal z).mp ((residue_eq_zero_iff z).mp
      (by dsimp only [z]; rw [map_sub, D.tau_frob, map_pow, sub_self]))
    have hu : ¬ IsUnit (i.symm z) := by
      intro h
      apply hz
      simpa only [RingEquiv.apply_symm_apply] using h.map i
    have hv := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hu
    have hv' : ValuativeRel.valuation L (z : L) < 1 := by
      rw [← w.coe_integerEquivAdicCompletionIntegers_symm z]
      exact hv
    have ht : g (c : L) = (D.tau (i c) : L) := by
      rw [← w.coe_integerEquivAdicCompletionIntegers c]
      exact he (i c)
    rw [ht]
    dsimp only [z] at hv'
    have hp : ((i c : R) : L) = (c : L) := w.coe_integerEquivAdicCompletionIntegers c
    exact (by
      have hval : ValuativeRel.valuation L ((D.tau (i c) : L) - (i c : L) ^ v.asIdeal.absNorm) < 1 :=
        hv'
      rwa [hp] at hval)
  rw [← hg]
  exact he x

/-- The field generated over L by all division points is abelian over K. -/
public theorem abelian_roots (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U) :
    IsAbelianGalois K ((IntermediateField.adjoin L (W.rootSet Ω)).restrictScalars K) := by
  have := D.finite
  let := valuative (algebraMap O R) D.compat D.unramified
  let := unramified (algebraMap O R) D.compat D.unramified
  have := IsUnramified.isGalois K L
  have : IsAlgClosure K Ω := IsAlgClosure.ofAlgebraic K L Ω
  let T := IntermediateField.adjoin L (W.rootSet Ω)
  let ρ : Gal(Ω/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  let φ := frobeniusAlgEquiv («K» := K) («L» := L)
  obtain ⟨σ, hσ⟩ : ∃ σ, ρ σ = φ := AlgEquiv.restrictNormalHom_surjective Ω φ
  have gen (x : Gal(Ω/K)) : ∃ n : ℕ, ρ x = ρ σ ^ n := by
    rw [hσ]
    obtain ⟨n,_,hn⟩ := (AlgEquiv.mem_zpowers_iff_exists_lt_finrank_eq_pow (g := φ)
      (τ := ρ x)).mp (by dsimp only [φ]; rw [zpowers_frobeniusAlgEquiv]; exact Subgroup.mem_top _)
    exact ⟨n,hn⟩
  have hb (a : Gal(Ω/K)) (ha : ρ a = 1) (c : L) : a (algebraMap L Ω c) = algebraMap L Ω c :=
    (a.restrictNormal_commutes L c).symm.trans
      (congrArg (fun x : Gal(L/K) ↦ algebraMap L Ω (x c)) ha)
  have hs (c : R) : σ (algebraMap R Ω c) = algebraMap R Ω (D.tau c) := by
    simp only [IsScalarTower.algebraMap_apply R L Ω, ← σ.restrictNormal_commutes L]
    exact congrArg (algebraMap L Ω) ((congrArg (fun g : Gal(L/K) ↦ g (c : L)) hσ).trans
      (frobenius_lift D c))
  have hcomm (a : Gal(Ω/K)) (ha : ρ a = 1) (b : Gal(Ω/K))
      (h : ∀ z ∈ W.rootSet Ω, a (b z) = b (a z)) (z : Ω) (hz : z ∈ T) : a (b z) = b (a z) := by
    apply IntermediateField.adjoin_induction L
      (motive := fun t _ ↦ a (b t) = b (a t)) h _ _ _ _ hz
    · intro c
      rw [hb a ha, ← b.restrictNormal_commutes L, hb a ha]
    · intro x y _ _ hx hy
      rw [map_add, map_add, map_add, map_add, hx, hy]
    · intro x _ hx
      rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀, hx]
    · intro x y _ _ hx hy
      rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  refine abelian_of_commute ρ σ gen (T.restrictScalars K) ?_ ?_ ?_
  · intro a ha z hz
    have hn : Normal L T := by
      let f := W.map (algebraMap R L)
      have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
      have he : T = IntermediateField.adjoin L (f.rootSet Ω) := by
        dsimp only [T, f]
        rw [Polynomial.rootSet_map]
      rw [he]
      exact Normal.of_isSplittingField (hFEp :=
        (IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits
          (f.map (algebraMap L Ω))) : Polynomial.IsSplittingField L
          (IntermediateField.adjoin L (f.rootSet Ω)) f))
    let g := AlgEquiv.ofCommutes a.toRingEquiv (hb a ha)
    have ht : g z ∈ T := by
      have he := AlgEquiv.restrictNormalHom_apply T g ⟨z,hz⟩
      exact he ▸ (AlgEquiv.restrictNormalHom T g ⟨z,hz⟩).property
    exact ht
  · intro a ha b hbb
    refine hcomm a ha b ?_
    intro z hz
    obtain ⟨c,hc⟩ := scalar D m hw a (hb a ha)
    have hz' := Polynomial.aeval_eq_zero_of_mem_rootSet hz
    let e := hw.isDistinguishedAt.aevalRoot hz'
    let g : Ω →ₐ[R] Ω := (AlgEquiv.ofCommutes b.toRingEquiv (hb b hbb)).toAlgHom.restrictScalars R
    have he : e (D.iterate m) = 0 := by
      rw [hw.eq_mul, map_mul]
      exact mul_eq_zero_of_left ((hw.isDistinguishedAt.aevalRoot_coe hz' W).trans
        (Polynomial.aeval_eq_zero_of_mem_rootSet hz)) _
    have he' := hc (g.comp e) (by rw [AlgHom.comp_apply, he, map_zero])
    have hx : e PowerSeries.X = z := hw.isDistinguishedAt.aevalRoot_X hz'
    rw [← hx, hc e he]
    exact he'
  · intro a ha
    refine hcomm a ha σ ?_
    exact commute_frobenius D m hw σ a hs (hb a ha) (hb _ (by
      rw [map_mul, map_mul, map_inv, ha, mul_one, inv_mul_cancel]))

open PowerSeries

/-- Every twisted iterate has zero constant term. -/
public theorem iterate_constant (D : RelativeLubinTateDatum v w) (n : ℕ) :
    constantCoeff (D.iterate n) = 0 := by
  obtain ⟨G, f, hf⟩ := iterate_hom D n
  rw [← hf, f.zero_constantCoeff]

/-- The last factor of the (n+1)-fold iterate is the n-th twist of Frobenius. -/
public theorem iterate_last (D : RelativeLubinTateDatum v w) (n : ℕ) :
    D.iterate (n + 1) =
      (D.frobHom.toPowerSeries.map ((D.tau ^ n : R ≃+* R) : R →+* R)).subst (D.iterate n) := by
  induction n with
  | zero =>
    have h : ((D.tau ^ 0 : R ≃+* R) : R →+* R) = RingHom.id R := rfl
    rw [h, D.iterate_zero, D.iterate_succ, D.iterate_zero, map_X,
      subst_X D.frobHom.hasSubst, PowerSeries.map_id, X_subst]
    rfl
  | succ n ih =>
    let t : R →+* R := ((D.tau ^ n : R ≃+* R) : R →+* R)
    have ht : ((D.tau ^ (n + 1) : R ≃+* R) : R →+* R) = D.tau.toRingHom.comp t := by
      ext x
      rw [pow_succ']
      rfl
    have hs : HasSubst (D.iterate n) := .of_constantCoeff_zero' (iterate_constant D n)
    have hs' : HasSubst ((D.iterate n).map D.tau.toRingHom) :=
      .of_constantCoeff_zero' (by rw [constantCoeff_map, iterate_constant, map_zero])
    have he : (D.iterate (n + 1)).map D.tau.toRingHom =
        (D.frobHom.toPowerSeries.map (D.tau.toRingHom.comp t)).subst
          ((D.iterate n).map D.tau.toRingHom) := by
      rw [ih, map_comp]
      exact PowerSeries.map_subst hs _
    rw [D.iterate_succ (n+1), he, ht, D.iterate_succ n,
      subst_comp_subst_apply hs' D.frobHom.hasSubst]

end Reduction
end Masullo.ADIII.DivisionRoots
