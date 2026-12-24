module

public import Masullo.PartIV.Chapter2.PeriodSpecialization
import Masullo.PartIV.Chapter2.FixedVectorRank_Period_Imports

/-! The two ramified period rings and the first-division-point evaluation for
Complete (IV.2.5.3.4), p. 425, using the tower of IV.2.7.1, p. 432. -/

noncomputable section
namespace Masullo.PartIV.Shtukas.FixedVectorPeriod
open NumberField IsDedekindDomain Masullo.ADIII Ideal

section
open scoped nonZeroDivisors
open AdicCompletion hiding map_zero map

section
variable {R : Type} [CommRing R]

private theorem complete_dvr (t : R) (ht : IsRegular t) (hm : (span {t}).IsMaximal)
    [IsAdicComplete (span {t}) R] :
    ∃ (_ : IsDomain R) (_ : IsDiscreteValuationRing R),
      span {t} = IsLocalRing.maximalIdeal R := by
  have : IsLocalRing R := isLocalRing_of_isAdicComplete_maximal (span {t})
  have he := IsLocalRing.eq_maximalIdeal hm
  have fac (x : R) (hx : x ≠ 0) : ∃ n : ℕ, Associated (t ^ n) x := by
    have h : FiniteMultiplicity t x :=
      FiniteMultiplicity.not_iff_forall.not_right.mpr fun h =>
        hx (IsHausdorff.eq_zero_of_forall_pow_dvd t h)
    obtain ⟨u, hu, hn⟩ := h.exists_eq_pow_mul_and_not_dvd
    have hunit : IsUnit u := by
      rwa [← IsLocalRing.notMem_maximalIdeal, ← he, mem_span_singleton]
    exact ⟨_, hunit.unit, by rw [IsUnit.unit_spec]; exact hu.symm⟩
  have : NoZeroDivisors R := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra! h
    obtain ⟨n, hn⟩ := fac x h.1
    obtain ⟨m, hm'⟩ := fac y h.2
    exact (ht.pow (n+m)).ne_zero (by rw [pow_add]; exact (hn.mul_mul hm').eq_zero_iff.mpr hxy)
  have := NoZeroDivisors.to_isDomain R
  have hp : Prime t := (span_singleton_prime ht.ne_zero).mp hm.isPrime
  exact ⟨this, .ofHasUnitMulPowIrreducibleFactorization ⟨t, hp.irreducible, fun h => fac _ h⟩, he⟩

private theorem completion_equiv (t : R) (σ : R ≃+* R) (hσ : σ t = t) :
    let W := AdicCompletion (span {t}) R
    let i := algebraMap R W
    ∃ e : W ≃+* W, ∀ z, e (i z) = i (σ z) := by
  intro W i
  let I := span {t}
  let J := I.map i
  have hfg : I.FG := Submodule.fg_span_singleton _
  have : IsAdicComplete J W := isAdicComplete_self I hfg
  have lift (f : R ≃+* R) (h : f t = t) : ∃ F : W →+* W, ∀ x, F (i x) = i (f x) := by
    have he : I.map (i.comp f.toRingHom) ≤ J := by
      simp only [J, I, map_span, Set.image_singleton, RingHom.comp_apply, show f.toRingHom t = t from h,
        le_refl]
    exact ⟨liftOfComplete _ he, liftOfComplete_algebraMap _ he⟩
  obtain ⟨F, hF⟩ := lift σ hσ
  obtain ⟨G, hG⟩ := lift σ.symm (σ.symm_apply_eq.mpr hσ.symm)
  have ext (H : W →+* W) (hH : ∀ z, H (i z) = i z) : H = RingHom.id _ := by
    refine ringHom_ext (J := J) hfg ?_ le_rfl (RingHom.ext hH)
    rw [Ideal.map_span, Set.image_singleton, span_singleton_le_iff_mem, mem_comap, hH]
    exact Ideal.mem_map_of_mem _ (mem_span_singleton_self t)
  exact ⟨RingEquiv.ofRingHom F G (ext _ fun z => by rw [RingHom.comp_apply, hG, hF,
    σ.apply_symm_apply]) (ext _ fun z => by rw [RingHom.comp_apply, hF, hG, σ.symm_apply_apply]), hF⟩

private theorem complete_field {K : Type} [Field K] (t : R) (ht : IsRegular t)
    (m : R →+* K) (hs : Function.Surjective m) (hk : RingHom.ker m = span {t}) :
    let W := AdicCompletion (span {t}) R
    let i := algebraMap R W
    ∃ (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (e : IsLocalRing.ResidueField W ≃+* K),
      span {i t} = IsLocalRing.maximalIdeal W ∧ IsAdicComplete (IsLocalRing.maximalIdeal W) W ∧
      ∀ z, e (IsLocalRing.residue W (i z)) = m z := by
  intro W i
  let I := span {t}
  have hm : (span {t}).IsMaximal := hk ▸ RingHom.ker_isMaximal_of_surjective _ hs
  have hfg : I.FG := Submodule.fg_span_singleton _
  have h : I.map i = span {i t} := by rw [map_span, Set.image_singleton]
  have he : RingHom.ker (evalOneₐ I).toRingHom = span {i t} := (ker_evalOneₐ_eq_map I hfg).trans h
  have hc : IsAdicComplete (span {i t}) W := h ▸ isAdicComplete_self I hfg
  have hr : IsRegular (i t) := ht.adicCompletion
  let : Field (R ⧸ I) := Ideal.Quotient.field _
  have hm' : (span {i t}).IsMaximal := he ▸ RingHom.ker_isMaximal_of_surjective _
    (show Function.Surjective (evalOneₐ I).toRingHom from evalOneₐ_surjective _)
  obtain ⟨hd, hv, hp⟩ := complete_dvr _ hr hm'
  let e := RingHom.quotientKerEquivOfSurjective
    (show Function.Surjective (evalOneₐ I).toRingHom from evalOneₐ_surjective _)
  let g := RingHom.quotientKerEquivOfSurjective hs
  refine ⟨hd, hv, ((quotEquivOfEq (he.trans hp).symm).trans e).trans
    ((quotEquivOfEq hk.symm).trans g), hp, hp ▸ hc, ?_⟩
  intro z
  rfl

end

section
variable {P T : Type} [CommRing P] [IsDomain P] [CommRing T] [IsDomain T]
  (m : P →+* T) (p : P)
attribute [local instance] RingHom.ker_isPrime
local notation "M" => Ideal.primeCompl (RingHom.ker m)
local notation "K" => FractionRing T
local notation "ιₜ" => algebraMap T K

private theorem localized_residue (hs : Function.Surjective m) (hk : RingHom.ker m = span {p})
    (σ : P ≃+* P) (hσ : σ p = p) (Q : ℕ) (hQ : ∀ z, m (σ z) = m z ^ Q) :
    let L := Localization.AtPrime (RingHom.ker m)
    let i := algebraMap P L
    ∃ (r : L →+* K) (f : L ≃+* L),
      Function.Surjective r ∧ RingHom.ker r = span {i p} ∧
      (∀ z, r (i z) = ιₜ (m z)) ∧ (∀ z, f (i z) = i (σ z)) ∧
      ∀ z, r (f z) = r z ^ Q := by
  intro L i
  have hi := IsFractionRing.injective T K
  have hu (y : M) : ιₜ (m y) ≠ 0 :=
    fun h => y.property (hi (h.trans (map_zero ιₜ).symm))
  let r : L →+* K := IsLocalization.lift (g := (ιₜ).comp m) (fun y : M => (hu y).isUnit)
  have he (z) : r (i z) = ιₜ (m z) :=
    DFunLike.congr_fun (show r.comp i = (ιₜ).comp m from IsLocalization.lift_comp _) z
  have hd (b : P) (s : M) : r (IsLocalization.mk' L b s) = ιₜ (m b) / ιₜ (m s) := by
    rw [eq_div_iff (hu s), ← he, ← map_mul, IsLocalization.mk'_spec, he]
  have hM : Submonoid.map σ.toMonoidHom M = M := by
    have h (z : P) : σ z ∈ M ↔ z ∈ M := by
      change σ z ∉ RingHom.ker m ↔ z ∉ RingHom.ker m
      rw [hk, mem_span_singleton, mem_span_singleton]
      exact not_congr (by rw [← hσ, map_dvd_iff, hσ])
    ext z
    exact ⟨fun ⟨b, hb, e⟩ => e ▸ (h b).mpr hb,
      fun hz => ⟨σ.symm z, (h _).mp (by rw [σ.apply_symm_apply]; exact hz), σ.apply_symm_apply z⟩⟩
  let f : L ≃+* L := IsLocalization.ringEquivOfRingEquiv L L σ hM
  have hf (z) : f (i z) = i (σ z) := IsLocalization.ringEquivOfRingEquiv_eq hM z
  refine ⟨r, f, ?_, ?_, he, hf, ?_⟩
  · intro z
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective T z
    obtain ⟨b, rfl⟩ := hs b
    obtain ⟨c, rfl⟩ := hs c
    exact ⟨_, hd b ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp hc⟩⟩
  · apply le_antisymm
    · intro z hz
      obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
      rw [RingHom.mem_ker, hd, div_eq_zero_iff] at hz
      have hb : b ∈ RingHom.ker m := hi ((hz.resolve_right (hu s)).trans (map_zero ιₜ).symm)
      rw [hk, mem_span_singleton] at hb
      rw [mem_span_singleton, IsLocalization.mk'_eq_mul_mk'_one b]
      exact dvd_mul_of_dvd_left (map_dvd i hb) _
    · rw [span_singleton_le_iff_mem, RingHom.mem_ker, he,
        show m p = 0 from RingHom.mem_ker.mp (by rw [hk]; exact mem_span_singleton_self _), map_zero]
  · intro z
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    have heq := congrArg (fun w => r (f w)) (IsLocalization.mk'_spec L b s)
    change r (f (IsLocalization.mk' L b s * i s)) = r (f (i b)) at heq
    rw [map_mul, map_mul, hf, hf, he, he, hQ, hQ, map_pow, map_pow] at heq
    rw [hd, div_pow, eq_div_iff (pow_ne_zero _ (hu s))]
    exact heq

-- Localize at the kernel of reduction before completing. Finite multiplicity
-- in P gives injectivity even without a Noetherian hypothesis.
private theorem witt_lift (hp : p ≠ 0) [IsAdicComplete (span {p}) P] (hs : Function.Surjective m)
    (hk : RingHom.ker m = span {p}) (σ : P ≃+* P) (hσ : σ p = p) (Q : ℕ)
    (hQ : ∀ z, m (σ z) = m z ^ Q) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
      (j : P →+* W) (φ : W ≃+* W) (e : IsLocalRing.ResidueField W ≃+* K),
      Function.Injective j ∧ span {j p} = IsLocalRing.maximalIdeal W ∧
      IsAdicComplete (IsLocalRing.maximalIdeal W) W ∧
      (∀ z, j (σ z) = φ (j z)) ∧
      (∀ z, IsLocalRing.residue W (φ z) = IsLocalRing.residue W z ^ Q) ∧
      ∀ z, e (IsLocalRing.residue W (j z)) = ιₜ (m z) := by
  let L := Localization.AtPrime (RingHom.ker m)
  let i := algebraMap P L
  let W := AdicCompletion (span {i p}) L
  let u := algebraMap L W
  obtain ⟨r, f, hr, hk', he, hf, hq⟩ := localized_residue m p hs hk σ hσ Q hQ
  have hi : Function.Injective i := IsLocalization.injective L (RingHom.ker m).primeCompl_le_nonZeroDivisors
  have ht : IsRegular (i p) := isRegular_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hp (hi (h.trans i.map_zero.symm))))
  obtain ⟨hd, hv, e, hu, hc, hr'⟩ := complete_field _ ht r hr hk'
  obtain ⟨φ, hφ⟩ := completion_equiv (i p) f (by rw [hf, hσ])
  let j := u.comp i
  let q := IsLocalRing.residue W
  have hres (z) : e (q (j z)) = ιₜ (m z) := (hr' (i z)).trans (he z)
  refine ⟨W, inferInstance, hd, hv, j, φ, e, ?_, hu, hc, ?_, ?_, hres⟩
  · rw [RingHom.injective_iff_ker_eq_bot]
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    by_contra hn
    have h : FiniteMultiplicity p z :=
      FiniteMultiplicity.not_iff_forall.not_right.mpr fun h =>
        hn (IsHausdorff.eq_zero_of_forall_pow_dvd p h)
    obtain ⟨b, hb, hnb⟩ := h.exists_eq_pow_mul_and_not_dvd
    have hne : j p ≠ 0 := ht.adicCompletion.ne_zero
    rw [RingHom.mem_ker, hb, map_mul, map_pow] at hz
    have hb' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hne)
    have h0 := hres b
    rw [hb', map_zero, map_zero] at h0
    apply hnb
    rw [← mem_span_singleton, ← hk, RingHom.mem_ker]
    exact IsFractionRing.injective T K (h0.symm.trans (map_zero ιₜ).symm)
  · intro z
    change u (i (σ z)) = φ (u (i z))
    rw [hφ, hf]
  · intro z
    obtain ⟨b, hb⟩ := hr (e (q z))
    have h : q (u b) = q z := e.injective ((hr' b).trans hb)
    have h' : q (φ (u b)) = q (φ z) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, ← RingHom.mem_ker, IsLocalRing.ker_residue,
        ← hu, mem_span_singleton]
      have hd : u (i p) ∣ u b - z := by
        rw [← mem_span_singleton, hu, ← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub]
        exact sub_eq_zero.mpr h
      have hfix : φ (u (i p)) = u (i p) := by rw [hφ, hf, hσ]
      exact hfix ▸ map_dvd φ hd
    change q (φ z) = q z ^ Q
    rw [← h', ← h, hφ]
    apply e.injective
    rw [map_pow, hr', hr', hq]

end

end

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {p : ℕ} [Fact p.Prime]
local instance complexNonunit : Fact (¬IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
variable {R : DeRhamPeriods p} {U : DivisionTower G v w p}
local notation "T" => PreTilt 𝓞_ℂ_[p] p
local notation "V" => HeightOneSpectrum.adicCompletionIntegers H w
local notation "O" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "s" => canonicalLocalGround g (DivisionTower.hw U)
local notation "b" => LocalDisc.fromBase F H w (𝓞 F)
local notation "π" => canonicalLocalUniformizer v
local notation "Q" => absNorm (HeightOneSpectrum.asIdeal v)

/-- The valuation ring of ℂₚ is its closed unit ball. -/
public theorem complex_integer (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, NNReal.coe_le_one, PadicComplexInt,
    Valuation.mem_valuationSubring_iff, ← Valuation.restrict_le_one_iff,
    ← map_one (Valuation.RankLeOne.hom' (PadicComplex.valued p).v)]
  exact (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le.symm

private theorem complex_integers :
    (NormedField.valuation (K := ℂ_[p])).Integers 𝓞_ℂ_[p] := by
  have h (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ NormedField.valuation x ≤ 1 := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
    exact complex_integer x
  exact ⟨Subtype.val_injective, fun x => (h x).mp x.property,
    fun {x} hx => ⟨⟨x, (h x).mpr hx⟩, rfl⟩⟩

section
open Polynomial
open scoped nonZeroDivisors

-- Normalize at the derivative as in TauCeti's DiscreteValuationRing.Hensel,
-- using the adic ideal in place of the maximal ideal.
private theorem lift_root {A : Type} [CommRing A] [IsDomain A] (r : A)
    [IsAdicComplete (span {r}) A] (f : A[X]) (x : A)
    (hn : f.derivative.eval x ≠ 0)
    (h : f.derivative.eval x * f.derivative.eval x * r ∣ f.eval x) :
    ∃ y, f.eval y = 0 := by
  let d := f.derivative.eval x
  have hd : d * d ≠ 0 := mul_ne_zero hn hn
  have hdiv : C (d * d) ∣ (taylor x f).comp (C d * X) := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro n
    rw [comp_C_mul_X_coeff]
    match n with
    | 0 =>
      rw [pow_zero, mul_one, taylor_coeff_zero]
      exact (dvd_mul_right _ r).trans h
    | 1 => rw [pow_one, taylor_coeff_one]
    | n + 2 =>
      rw [pow_add, pow_two]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨g, hg⟩ := hdiv
  have he (y : A) : f.eval (d * y + x) = d * d * g.eval y := by
    have e := congrArg (eval y) hg
    rwa [eval_comp, taylor_eval, eval_mul, eval_C, eval_X, eval_mul, eval_C] at e
  have h0 : g.eval 0 ∈ span {r} := by
    rw [mem_span_singleton, ← mul_dvd_mul_iff_left hd, ← he, mul_zero, zero_add]
    exact h
  have h1 : g.derivative.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero, zero_add, zero_add, mul_one]
    apply mul_left_cancel₀ hd
    have e := congrArg (fun z : A[X] => z.coeff 1) hg
    rw [comp_C_mul_X_coeff, pow_one, taylor_coeff_one, coeff_C_mul] at e
    rw [mul_one]
    exact e.symm
  obtain ⟨y, hy, _⟩ := g.exists_isRoot_sub_mem h0 (by rw [h1, map_one]; exact isUnit_one)
  exact ⟨_, (he y).trans (by rw [hy.eq_zero, mul_zero])⟩

private theorem cofinal [IsAdicComplete (span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]
    {a r : T} (ha : a ≠ 0) (hr : ¬IsUnit r) : ∃ n : ℕ, a ∣ r ^ n := by
  have : IsIntegrallyClosed 𝓞_ℂ_[p] := (PadicComplexInt.integers p).isIntegrallyClosed
  have := complex_integers.isAdicComplete_span_singleton
    (complex_integers.norm_algebraMap_lt_one_iff.mpr (PreTilt.isUnit_untilt_iff.not.mpr hr))
  by_contra! h
  apply PreTilt.untilt_ne_zero_iff.mpr ha
  apply IsHausdorff.eq_zero_of_forall_pow_dvd r.untilt
  intro n
  rw [← map_pow, PreTilt.untilt_dvd_untilt_iff]
  exact ((PreValuationRing.iff_dvd_total.mp inferInstance).total _ _).resolve_right (h n)

-- Use the zeroth coordinate after twisting back along Frobenius, as in
-- TauCeti.RingTheory.Perfectoid.PreTilt.ApproximateRoot.
private theorem approximate [IsAdicComplete (span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]
    [TauCeti.IsAbsolutelyIntegrallyClosed 𝓞_ℂ_[p]] (f : T[X]) (hf : f.Monic)
    (hn : 0 < f.natDegree) (n : ℕ) :
    ∃ y, (p : 𝓞_ℂ_[p]) ^ n ∣ (f.eval y).untilt := by
  let σ := iterateFrobeniusEquiv T p n
  let g := f.map σ.symm.toRingHom
  have hg : g.Monic := hf.map _
  have hs : g.map σ.toRingHom = f := by
    rw [show g = _ from rfl, Polynomial.map_map]
    simp
  have hp := (Fact.out : p.Prime)
  have he : Function.Surjective (frobenius (ModP 𝓞_ℂ_[p] p) p) := by
    intro z
    exact TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq z hp.pos
  obtain ⟨a, ha⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_root
    (g.map (PreTilt.coeff 0)) (hg.map _) (by rw [hg.natDegree_map, hf.natDegree_map]; exact hn)
  obtain ⟨y, hy⟩ : ∃ y : T, PreTilt.coeff 0 y = a := Perfection.coeff_surjective he 0 a
  have hy' : (p : 𝓞_ℂ_[p]) ∣ (g.eval y).untilt := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, PreTilt.mk_untilt_eq_coeff_zero,
      ← eval_map_apply, hy]
    exact ha
  refine ⟨σ y, ?_⟩
  rw [← hs, show σ y = σ.toRingHom y from rfl, eval_map_apply]
  change _ ∣ (g.eval y ^ (p ^ n)).untilt
  rw [map_pow]
  exact (pow_dvd_pow _ (Nat.lt_pow_self hp.one_lt).le).trans (pow_dvd_pow_of_dvd hy' _)

-- Following the resultant argument in TauCeti's UniformTilt.IsAlgClosed,
-- work directly in the integral tilt and use divisibility to control the derivative.
private theorem tilt_root [IsAdicComplete (span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]
    (f : T[X]) (hm : f.Monic) (hn : 0 < f.natDegree)
    (hd : f.resultant f.derivative ≠ 0) : ∃ y, f.eval y = 0 := by
  have : IsIntegrallyClosed 𝓞_ℂ_[p] := (PadicComplexInt.integers p).isIntegrallyClosed
  have : TauCeti.IsAbsolutelyIntegrallyClosed 𝓞_ℂ_[p] :=
    .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]
  obtain ⟨r, hr⟩ := PreTilt.untilt_surjective (p := p)
    (fun y => TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos)
    (p : 𝓞_ℂ_[p])
  have : IsAdicComplete (span {r.untilt}) 𝓞_ℂ_[p] := by rw [hr]; infer_instance
  have : IsAdicComplete (span {r}) T := PreTilt.isAdicComplete_span_singleton (by rw [hr])
  have hr₀ : r ≠ 0 := PreTilt.untilt_ne_zero_iff.mp
    (hr ▸ Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hr₁ : ¬IsUnit r := PreTilt.isUnit_untilt_iff.not.mp (hr ▸ period_prime_nonunit p)
  obtain ⟨k, hk⟩ := cofinal hd hr₁
  obtain ⟨x, hx⟩ := approximate f hm hn (k + k + 1)
  rw [← hr, ← map_pow, PreTilt.untilt_dvd_untilt_iff] at hx
  obtain ⟨a, z, -, -, he⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (Or.inl hn.ne')
  have hy : f.eval x * a.eval x + f.derivative.eval x * z.eval x ∣ r ^ k := by
    have e := congrArg (eval x) he
    rw [eval_add, eval_mul, eval_mul, eval_C] at e
    exact e.dvd.trans hk
  have hdx : f.derivative.eval x ∣ r ^ k := by
    rcases (PreValuationRing.iff_dvd_total.mp inferInstance).total
        (f.derivative.eval x) (f.eval x) with h | h
    · exact (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_right _ _)).trans hy
    · have hbad := hx.trans ((dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h _)).trans hy)
      have := (pow_dvd_pow_iff hr₀ hr₁).mp hbad
      omega
  apply lift_root r f x (ne_zero_of_dvd_ne_zero (pow_ne_zero _ hr₀) hdx)
  rw [pow_succ, pow_add] at hx
  exact (mul_dvd_mul_right (mul_dvd_mul hdx hdx) _).trans hx

private theorem tilt_closed [IsAdicComplete (span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]] :
    IsAlgClosed (FractionRing T) := by
  let K := FractionRing T
  let i := algebraMap T K
  have hi := IsFractionRing.injective T K
  have : PerfectRing K p := PerfectRing.ofSurjective _ _ fun a => by
    obtain ⟨z, w, _, rfl⟩ := IsFractionRing.div_surjective T a
    obtain ⟨x, rfl⟩ := (bijective_frobenius T p).surjective z
    obtain ⟨y, rfl⟩ := (bijective_frobenius T p).surjective w
    exact ⟨i x / i y, by simp only [frobenius_def, div_pow, map_pow, i]⟩
  have := PerfectRing.toPerfectField K p
  refine IsAlgClosed.of_exists_root K fun f hm hf => ?_
  let y := IsLocalization.commonDenom (nonZeroDivisors T) f.support f.coeff
  have hy : i y ≠ 0 := fun h => mem_nonZeroDivisors_iff_ne_zero.mp y.property
    (hi (h.trans i.map_zero.symm))
  have hc : f.scaleRoots (i y) ∈ lifts i :=
    IsLocalization.scaleRoots_commonDenom_mem_lifts (nonZeroDivisors T) f
      (by rw [hm.leadingCoeff]; exact one_mem _)
  obtain ⟨g, hg, he, hgm⟩ := lifts_and_natDegree_eq_and_monic hc ((monic_scaleRoots_iff _).mpr hm)
  have hs := (PerfectField.separable_of_irreducible hf).scaleRoots hy.isUnit
  have hn : 0 < g.natDegree := by rw [he, natDegree_scaleRoots]; exact hf.natDegree_pos
  have hd : g.resultant g.derivative ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hs
    rw [← hg, derivative_map, natDegree_map_eq_of_injective hi,
      natDegree_map_eq_of_injective hi, resultant_map_map, h, map_zero]
  obtain ⟨x, hx⟩ := tilt_root g hgm hn hd
  refine ⟨i x / i y, (pow_ne_zero f.natDegree hy).isUnit.mul_right_eq_zero.mp ?_⟩
  rw [← scaleRoots_eval_mul, mul_div_cancel₀ _ hy, ← hg, eval_map_apply, hx, map_zero]

end

section
open Polynomial Filter Topology

-- Approximate the minimal polynomial over ℚ_p by monic polynomials over ℚ.
-- This is the dense-subfield argument of TauCeti.Analysis.Normed.Field.Approximation.
private theorem dense_embedding {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : Ω →+* ℂ_[p]) :
    DenseRange e := by
  have : CharZero Ω := (RingHom.charZero_iff e.injective).mpr inferInstance
  let := e.toAlgebra
  let := (inferInstance : Algebra ℚ ℂ_[p]).toSMul
  have : IsScalarTower ℚ Ω ℂ_[p] :=
    .of_algebraMap_eq (R := ℚ) (S := Ω) (A := ℂ_[p]) fun q => by
      simp [RingHom.algebraMap_toAlgebra]
  have hd : DenseRange (algebraMap (PadicAlgCl p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  intro x
  refine hd.induction_on (p := fun y => y ∈ closure (Set.range e)) x isClosed_closure fun a => ?_
  let y := algebraMap (PadicAlgCl p) ℂ_[p] a
  have hy : IsIntegral ℚ_[p] y := (Algebra.IsIntegral.isIntegral a).map
    (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
  let f := minpoly ℚ_[p] y
  have hf : f.Monic := minpoly.monic hy
  have hn : f.natDegree ≠ 0 := (minpoly.natDegree_pos hy).ne'
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  have hm : 0 < max ‖y‖ 1 := lt_max_of_lt_right one_pos
  have hε : 0 < (δ / max ‖y‖ 1) ^ f.natDegree / (f.natDegree + 1) := by positivity
  have hdq : DenseRange (algebraMap ℚ ℚ_[p]) := Padic.denseRange_ratCast p
  obtain ⟨g, hgm, hdeg, hco⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hdq hf hε
  obtain ⟨z, hz, hdist⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε
    (minpoly.aeval ℚ_[p] y) hf (hgm.map _) (by rw [natDegree_map, hdeg]) hco (IsAlgClosed.splits _)
  have hz' : IsIntegral ℚ z := ⟨g, hgm, by
    rw [← aeval_def]
    simpa using (mem_aroots.mp hz).2⟩
  have hzΩ : IsIntegral Ω z := hz'.tower_top
  refine ⟨z, minpoly.mem_range_of_degree_eq_one Ω z
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hzΩ)), ?_⟩
  rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (div_pos hδ hm).le hn,
    div_mul_cancel₀ _ hm.ne'] at hdist
  rw [dist_eq_norm]
  exact hdist

local notation "L" => HeightOneSpectrum.adicCompletion H w

/-- The embedding of the coefficient ring extends to a dense embedding of the
algebraic closure, inducing the given topology on the base field. -/
public theorem embedding (U : DivisionTower G v w p) :
    ∃ e : AlgebraicClosure L →+* ℂ_[p], DenseRange e ∧
      Topology.IsEmbedding (e.comp (algebraMap L _)) ∧
      ∀ a : V, e (algebraMap L _ a) = (U.emb a : ℂ_[p]) := by
  let i := algebraMap V L
  let l := (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp U.emb
  have hl : Function.Injective l := Subtype.val_injective.comp U.injective
  let f : L →+* ℂ_[p] := IsFractionRing.lift hl
  have he (a : V) : f (i a) = l a := IsFractionRing.lift_algebraMap hl a
  let := f.toAlgebra
  let e : AlgebraicClosure L →ₐ[L] ℂ_[p] := IsAlgClosed.lift
  have heq : e.toRingHom.comp (algebraMap L _) = f := RingHom.ext e.commutes
  refine ⟨e.toRingHom, dense_embedding _, ?_, fun a => (e.commutes (i a)).trans (he a)⟩
  rw [heq]
  refine ⟨IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr ?_, f.injective⟩
  have hi : Topology.IsOpenEmbedding i :=
    (Valued.isOpen_valuationSubring L).isOpenEmbedding_subtypeVal
  have hlc : Continuous l := continuous_subtypeVal.comp U.continuous
  have hlin : Topology.IsInducing l := (hlc.isClosedEmbedding hl).isEmbedding.isInducing
  have hsmall : Set.range i ∈ comap f (𝓝 0) := by
    refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
    intro z hz
    have hlt : ‖f z‖ < 1 := by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hz
    rcases (V).mem_or_inv_mem z with hz | hz
    · exact ⟨⟨z, hz⟩, rfl⟩
    · by_cases hz₀ : z = 0
      · exact ⟨0, i.map_zero.trans hz₀.symm⟩
      have hle : ‖f z⁻¹‖ ≤ 1 := by
        rw [show f z⁻¹ = l ⟨z⁻¹, hz⟩ from he ⟨z⁻¹, hz⟩]
        exact (complex_integer _).mp (U.emb ⟨z⁻¹, hz⟩).property
      rw [map_inv₀, norm_inv] at hle
      exact False.elim ((one_lt_inv₀ (norm_pos_iff.mpr ((_root_.map_ne_zero f).mpr hz₀))).mpr hlt |>.not_ge hle)
  calc
    𝓝 (0 : L) = Filter.map i (𝓝 0) := by rw [hi.map_nhds_eq, map_zero]
    _ = Filter.map i (comap i (comap f (𝓝 0))) := by
      rw [hlin.nhds_eq_comap, map_zero, Filter.comap_comap, show f ∘ i = l from funext he]
    _ = _ := map_comap_of_mem hsmall

end

section
variable (W : RamifiedPeriods R U)
local notation "d" => RamifiedPeriods.θL W (RamifiedPeriods.ol W π)

private theorem divisor : d ≠ 0 ∧ ¬IsUnit d ∧ d ∣ (p : 𝓞_ℂ_[p]) := by
  let t := (s).intMap π
  have ht : Irreducible t :=
    localUniformizer_irreducible _ _ (canonicalLocalUniformizer_irreducible v)
  have hn : ¬IsUnit (p : V) := fun h => period_prime_nonunit p
    (by simpa only [map_natCast] using h.map U.emb)
  have hmem := (IsLocalRing.mem_maximalIdeal _).mpr hn
  rw [← localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v),
    mem_span_singleton] at hmem
  have hp : (p : V) ≠ 0 := fun h =>
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞_ℂ_[p]) ≠ 0)
      (by simpa only [map_natCast, map_zero] using congrArg U.emb h)
  obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp ht
  have hd : (p : 𝓞_ℂ_[p]) ∣ U.emb t ^ n := by
    simpa only [map_natCast, map_pow] using map_dvd U.emb h.dvd
  rw [W.theta_ol]
  refine ⟨fun he => ht.ne_zero (U.injective (he.trans U.emb.map_zero.symm)),
    fun hu => period_prime_nonunit p (isUnit_of_dvd_unit hd (hu.pow n)), ?_⟩
  simpa only [map_natCast] using map_dvd U.emb hmem

/-- Reduction of the inverse Frobenius orbit gives the tilt coordinates modulo the base uniformizer. -/
public theorem tilt_coordinates :
    let I := span {d}
    let q := Ideal.Quotient.mk I
    let seq (z : W.P) (n : ℕ) := q (W.θL ((W.φ.symm ^ n) z))
    (∀ z, (∀ n, seq z n = 0) ↔ z ∈ span {W.ol π}) ∧
    ∀ a : ℕ → 𝓞_ℂ_[p] ⧸ I, (∀ n, a (n+1) ^ Q = a n) ↔ ∃ z, seq z = a := by
  intro I q seq
  have := R.complete
  obtain ⟨_, hn, hp⟩ := divisor W
  let f := v.asIdeal.inertiaDeg ℤ
  have hf : f ≠ 0 := by
    intro h
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (by
      rw [absNorm_eq_residueChar_pow_inertiaDeg, show v.asIdeal.inertiaDeg ℤ = 0 from h, pow_zero]))
  have hQ : Q = p ^ f := by rw [absNorm_eq_residueChar_pow_inertiaDeg, U.below]
  have : Nontrivial (𝓞_ℂ_[p] ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (span_singleton_ne_top hn)
  have : CharP (𝓞_ℂ_[p] ⧸ I) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
    exact hp
  have hl : span {(p : 𝓞_ℂ_[p])} ≤ I := span_singleton_le_span_singleton.mpr hp
  have : IsAdicComplete I 𝓞_ℂ_[p] := complex_integers.isAdicComplete_span_singleton
    (complex_integers.norm_algebraMap_lt_one_iff.mpr hn)
  let i := Ideal.Quotient.factor hl
  let e : T ≃+* Perfection (𝓞_ℂ_[p] ⧸ I) p :=
    PreTilt.equivPerfection.trans (Perfection.quotientRingEquiv p hl)
  let u := Perfection.powIndexEquiv (M := 𝓞_ℂ_[p] ⧸ I) (p := p) hf
  have base (z : W.P) : q (W.θL z) = i (PreTilt.coeff 0 (W.modπ z)) := by
    let y := R.witt.symm (WittVector.teichmuller p (W.modπ z))
    have hy : z - W.base y ∈ RingHom.ker W.modπ := by
      rw [RingHom.mem_ker, map_sub, W.coeff, R.witt.apply_symm_apply,
        WittVector.teichmuller_coeff_zero, sub_self]
    have hz : q (W.θL z) = q (W.θL (W.base y)) := by
      rw [Ideal.Quotient.eq, mem_span_singleton, ← map_sub]
      rw [W.kernel, mem_span_singleton] at hy
      exact map_dvd W.θL hy
    rw [hz, W.theta_base, R.theta_spec, R.witt.apply_symm_apply, WittVector.fontaineTheta_teichmuller,
      ← PreTilt.mk_untilt_eq_coeff_zero]
    rfl
  have hpw (n : ℕ) (z : W.P) : W.modπ ((W.φ.symm ^ n) z) ^ (p ^ (n * f)) = W.modπ z := by
    induction n generalizing z with
    | zero => rw [zero_mul, pow_zero, pow_zero, pow_one]; rfl
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul, pow_add, pow_mul]
      change (W.modπ ((W.φ.symm ^ n) (W.φ.symm z)) ^ _) ^ _ = _
      rw [ih, ← hQ, ← W.phi_mod, W.φ.apply_symm_apply]
  have spec (z : W.P) (n : ℕ) :
      Perfection.coeffMonoidHom _ _ n (u (e (W.modπ z))) = seq z n := by
    rw [Perfection.coeffMonoidHom_powIndexEquiv, Perfection.coeffMonoidHom_eq_coeff,
      RingEquiv.trans_apply, Perfection.coeff_quotientRingEquiv, PreTilt.coeff_equivPerfection,
      ← hpw n z]
    exact (congrArg i (Perfection.coeffMonoidHom_pow_p_pow_self _ (n * f))).trans (base _).symm
  constructor
  · intro z
    rw [← W.kernel, RingHom.mem_ker]
    refine ⟨fun h => e.injective (u.injective (Perfection.extMonoid fun n => ?_)), fun h n => ?_⟩
    · rw [spec, h, map_zero]
      rw [Perfection.coeffMonoidHom_powIndexEquiv, Perfection.coeffMonoidHom_eq_coeff, map_zero]
    · rw [← spec, h, map_zero, Perfection.coeffMonoidHom_powIndexEquiv,
        Perfection.coeffMonoidHom_eq_coeff, map_zero]
  · intro a
    rw [hQ]
    constructor
    · intro ha
      let y : Perfection (𝓞_ℂ_[p] ⧸ I) (p ^ f) := ⟨a, ha⟩
      obtain ⟨z, hz⟩ := W.onto (e.symm (u.symm y))
      refine ⟨z, funext fun n => (spec z n).symm.trans ?_⟩
      rw [hz, e.apply_symm_apply, u.apply_symm_apply]; rfl
    · rintro ⟨z, rfl⟩ n
      rw [← spec, ← spec]
      exact (u (e (W.modπ z))).property n

end

section
variable (J : PeriodEvaluation R U)
local notation "t" => RamifiedPeriods.ol (PeriodEvaluation.W J) π
local notation "η" => RingHom.comp (PeriodEvaluation.η J) b
local notation "u" => RingHom.comp (PeriodEvaluation.i J 1) b
local notation "ξ" => PeriodEvaluation.i J 1 (familyDivisionFactor G v w (𝓞 F) 1)
local notation "m" => RamifiedPeriods.modπ (PeriodEvaluation.W J)

/-- The untwisted first evaluation commutes with Frobenius. -/
public theorem untwisted_frob :
    (u).comp (G.localFrobenius s) = J.W.φ.toRingHom.comp u := by
  rw [RingHom.comp_assoc, ← familyLocalFrobenius_fromBase, ← RingHom.comp_assoc,
    J.first_equivariant, RingHom.comp_assoc]

/-- The first evaluation restricts to the base coefficient map. -/
public theorem untwisted_coeff (z : O) :
    u (PowerSeries.C ((s).intMap z)) = J.W.ol z := by
  let a := PowerSeries.C ((s).intMap z)
  have ha : G.localFrobenius s a = a := by
    dsimp only [a]; rw [G.localFrobenius_C, (s).tauInt_intMap]
  have hf : J.W.φ (u a) = u a :=
    (DFunLike.congr_fun (untwisted_frob J).symm a).trans (congrArg (u) ha)
  have ho : J.W.θL (u a) = J.W.θL (J.W.ol z) := by
    change J.W.θL (J.i 1 (b (PowerSeries.C ((s).intMap z)))) = _
    rw [← RingHom.comp_apply, J.theta_i, U.constants, pow_one, J.W.theta_ol]
    exact congrArg U.emb ((s).tauInt.symm_apply_eq.mpr ((s).tauInt_intMap _).symm)
  have := J.W.complete
  apply sub_eq_zero.mp
  apply IsHausdorff.eq_zero_of_forall_pow_dvd t
  have aux (n : ℕ) (y : J.W.P) (hφ : J.W.φ y = y) (hθ : J.W.θL y = 0) : t ^ n ∣ y := by
    induction n generalizing y with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have hpow (j : ℕ) : (J.W.φ.symm ^ j) y = y := by
        induction j with
        | zero => rfl
        | succ j hj =>
          rw [pow_succ']
          exact (congrArg J.W.φ.symm hj).trans (J.W.φ.symm_apply_eq.mpr hφ.symm)
      have hdiv := (tilt_coordinates J.W).1 y
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp (hdiv.mp (fun j => by simp only [hpow, hθ, map_zero]))
      have hn : t ≠ 0 := fun h => (canonicalLocalUniformizer_irreducible v).ne_zero
        (J.W.faithful (h.trans (map_zero _).symm))
      rw [map_mul, J.W.phi_ol] at hφ
      rw [map_mul] at hθ
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih _ (mul_left_cancel₀ hn hφ)
        ((mul_eq_zero.mp hθ).resolve_left (divisor J.W).1))
  exact fun n => aux n _ (by rw [map_sub, hf, J.W.phi_ol]) (by rw [map_sub, ho, sub_self])

private theorem untilt_lift (z : 𝓞_ℂ_[p]) :
    ∃ y, J.W.θL y = z ∧ (letI := R.complete; (m y).untilt = z) := by
  have := R.complete
  have : IsIntegrallyClosed 𝓞_ℂ_[p] := (PadicComplexInt.integers p).isIntegrallyClosed
  have : TauCeti.IsAbsolutelyIntegrallyClosed 𝓞_ℂ_[p] :=
    .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]
  obtain ⟨x, hx⟩ := PreTilt.untilt_surjective (p := p)
    (fun y => TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos) z
  refine ⟨J.W.base (R.witt.symm (WittVector.teichmuller p x)), ?_, ?_⟩
  · rw [J.W.theta_base, R.theta_spec, R.witt.apply_symm_apply,
      WittVector.fontaineTheta_teichmuller, hx]
  · rw [J.W.coeff, R.witt.apply_symm_apply, WittVector.teichmuller_coeff_zero, hx]

private theorem integral_parameter : m ξ ≠ 0 ∧ ¬IsUnit (m ξ) := by
  have := R.complete
  obtain ⟨hn, hu, -⟩ := divisor J.W
  have ht : m t = 0 := RingHom.mem_ker.mp (by rw [J.W.kernel]; exact mem_span_singleton_self _)
  have hx : J.W.θL ξ = 0 :=
    RingHom.mem_ker.mp (by rw [← J.first_parameter]; exact mem_span_singleton_self _)
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := untilt_lift J (J.W.θL t)
    have hd : y - t ∈ RingHom.ker J.W.θL := by rw [RingHom.mem_ker, map_sub, hy, sub_self]
    rw [← J.first_parameter, mem_span_singleton] at hd
    have hy0 := map_dvd m hd
    rw [map_sub, ht, sub_zero, h, zero_dvd_iff] at hy0
    exact hn (hy'.symm.trans (PreTilt.untilt_eq_zero_iff.mpr hy0))
  · intro h
    obtain ⟨z, hz⟩ := J.W.onto (↑h.unit⁻¹)
    have hd : 1 - ξ * z ∈ RingHom.ker m := by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, hz]
      exact sub_eq_zero.mpr h.unit.mul_inv.symm
    rw [J.W.kernel, mem_span_singleton] at hd
    apply hu
    apply isUnit_of_dvd_one
    simpa only [map_sub, map_one, map_mul, hx, zero_mul, sub_zero] using map_dvd J.W.θL hd

private theorem power_ker {A B : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing B] [IsDomain B]
    (a : A) (ha : Irreducible a) (f : PowerSeries A →+* B)
    (hz : f (PowerSeries.C a) = 0) (hx : f PowerSeries.X ≠ 0) :
    RingHom.ker f = span {PowerSeries.C a} := by
  have : (span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha
  let : Field (A ⧸ span {a}) := Ideal.Quotient.field _
  let l := PowerSeries.map (Ideal.Quotient.mk (span {a}))
  have hl : RingHom.ker l = span {PowerSeries.C a} := by
    exact Ideal.ext fun y => by
      rw [RingHom.mem_ker, mem_span_singleton, PowerSeries.C_dvd_iff_map_mk_eq_zero]
  have hs : Function.Surjective l := PowerSeries.map_surjective _ Ideal.Quotient.mk_surjective
  have hle : RingHom.ker l ≤ RingHom.ker f := by
    rw [hl, span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hz
  let g := RingHom.liftOfSurjective l hs ⟨f, hle⟩
  have hg (z) : g (l z) = f z := RingHom.liftOfSurjective_comp_apply _ _ _ _
  have hgX : g PowerSeries.X ≠ 0 := by
    have he := hg PowerSeries.X
    rw [show l PowerSeries.X = PowerSeries.X from PowerSeries.map_X _] at he
    exact he.symm ▸ hx
  rw [← hl]
  apply le_antisymm _ hle
  intro y hy
  rw [RingHom.mem_ker] at hy ⊢
  by_contra h
  obtain ⟨n, z, hzy⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h PowerSeries.irreducible_X
  rw [← hg, hzy, map_mul, map_pow] at hy
  exact (mul_ne_zero (z.isUnit.map g).ne_zero (pow_ne_zero _ hgX)) hy

private theorem parameter_ker :
    RingHom.ker ((m).comp u) = span {PowerSeries.C ((s).intMap π)} := by
  let a := (s).intMap π
  have ha : Irreducible a := localUniformizer_irreducible _ _ (canonicalLocalUniformizer_irreducible v)
  have hz : ((m).comp u) (PowerSeries.C a) = 0 := by
    rw [RingHom.comp_apply, untwisted_coeff, ← RingHom.mem_ker, J.W.kernel]
    exact mem_span_singleton_self _
  have := R.complete
  apply power_ker a ha _ hz
  intro h
  have hn : Q - 1 ≠ 0 := by
    have hq : 1 < Q := by
      rw [Nat.one_lt_iff_ne_zero_and_ne_one, ne_eq, Ideal.absNorm_eq_zero_iff, ne_eq,
        Ideal.absNorm_eq_one_iff]
      exact ⟨v.ne_bot, v.isPrime.ne_top⟩
    omega
  have hd : PowerSeries.C a ∣ G.localDivisionFactor v w 1 - PowerSeries.X ^ (Q - 1) := by
    rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub,
      G.localDivisionFactor_mod_uniformizer s _ (canonicalLocalUniformizer_irreducible v),
      map_pow, PowerSeries.map_X, pow_zero, one_mul, sub_self]
  have he := map_dvd ((m).comp u) hd
  rw [hz, map_sub, map_pow, h, zero_pow hn, sub_zero, zero_dvd_iff] at he
  exact (integral_parameter J).1 he

/-- The Fontaine map is onto by Teichmüller lifts. -/
public theorem theta_surjective : Function.Surjective J.W.θL := fun z => by
  obtain ⟨y, h, _⟩ := untilt_lift J z
  exact ⟨y, h⟩

/-- Paper: Complete (IV.2.5.3.4), p. 425. Localization and completion of
the integral period ring at π, including its residue field and the
position of the first division parameter in the tilt. -/
public theorem laurent_ring :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
      (j : J.W.P →+* W) (φ : W ≃+* W),
      let q := (IsLocalRing.residue W).comp j
      Function.Injective j ∧ span {j t} = IsLocalRing.maximalIdeal W ∧
      IsAdicComplete (IsLocalRing.maximalIdeal W) W ∧
      IsAlgClosed (IsLocalRing.ResidueField W) ∧
      (∀ z, j (J.W.φ z) = φ (j z)) ∧
      (∀ z, IsLocalRing.residue W (φ z) = IsLocalRing.residue W z ^ Q) ∧
      RingHom.ker q = span {t} ∧
      (∀ z, z ∈ Set.range q ∨ z⁻¹ ∈ Set.range q) ∧
      (q ξ ≠ 0 ∧ (q ξ)⁻¹ ∉ Set.range q) ∧
      (∀ z, ∃ n : ℕ, z * (q ξ) ^ n ∈ Set.range q) ∧
      RingHom.ker (q.comp u) = span {PowerSeries.C ((s).intMap π)} := by
  have := R.complete
  have := J.W.complete
  have hn : t ≠ 0 := fun h => (canonicalLocalUniformizer_irreducible v).ne_zero
    (J.W.faithful (h.trans (map_zero _).symm))
  obtain ⟨W, comm, dom, dvr, j, φ, e, hj, hu, hc, hf, hq, he⟩ :=
    witt_lift m t hn J.W.onto J.W.kernel J.W.φ (J.W.phi_ol _) Q J.W.phi_mod
  let q := (IsLocalRing.residue W).comp j
  let K := FractionRing T
  let i := algebraMap T K
  have hi := IsFractionRing.injective T K
  have := tilt_closed (p := p)
  have h0 (z) : q z = 0 ↔ m z = 0 := by
    rw [← e.injective.eq_iff, map_zero, show e (q z) = i (m z) from he z, ← i.map_zero, hi.eq_iff]
  have hr (z) : z ∈ Set.range q ↔ ∃ a, i a = e z := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (he x).symm⟩
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := J.W.onto a
      exact ⟨x, e.injective ((he x).trans ha)⟩
  have : IsIntegrallyClosed 𝓞_ℂ_[p] := (PadicComplexInt.integers p).isIntegrallyClosed
  obtain ⟨hξ, hnon⟩ := integral_parameter J
  refine ⟨W, comm, dom, dvr, j, φ, hj, hu, hc, IsAlgClosed.of_ringEquiv K _ e.symm,
    hf, hq, ?_, ?_, ⟨(h0 _).not.mpr hξ, ?_⟩, ?_, ?_⟩
  · exact (Ideal.ext fun z => h0 z).trans J.W.kernel
  · intro z
    rw [hr, hr, map_inv₀, ← ValuationRing.mem_integer_iff, ← ValuationRing.mem_integer_iff]
    exact (ValuationRing.valuation T K).valuationSubring.mem_or_inv_mem _
  · rw [hr, map_inv₀, RingHom.comp_apply, he]
    rintro ⟨a, ha⟩
    have hne : i (m ξ) ≠ 0 := fun h => hξ (hi (h.trans i.map_zero.symm))
    exact hnon (isUnit_of_dvd_one ⟨a, hi (by rw [map_one, map_mul, ha, mul_inv_cancel₀ hne])⟩)
  · intro z
    obtain ⟨a, d, hd, had⟩ := IsFractionRing.div_surjective T (e z)
    obtain ⟨n, y, hy⟩ := cofinal (mem_nonZeroDivisors_iff_ne_zero.mp hd) hnon
    refine ⟨n, (hr _).mpr ⟨a * y, ?_⟩⟩
    have hd' : algebraMap T (FractionRing T) d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    rw [map_mul, map_mul, map_pow, RingHom.comp_apply, he, ← had, ← map_pow, hy, map_mul,
      ← mul_assoc, div_mul_cancel₀ _ hd']
  · exact (Ideal.ext fun z => h0 (u z)).trans (parameter_ker J)

end

end Masullo.PartIV.Shtukas.FixedVectorPeriod
