module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry_MixedCharts
import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry_GeometricConnectedness_Imports

/-! Connectedness of a geometric mixed annulus, Complete §IV.1.8.2, p. 398.
The two endpoint Gauss points bound every Laurent coefficient, and finite
Laurent polynomials are dense. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalChart TauCeti TauCeti.ValuationSpectrum Filter Topology

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H

section GaussPoints

open GeometricBand AddMonoidAlgebra

variable (A : ClosureData D) (T : TowerParameter D.w M)

local notation "O" => normedFieldPlus A.C
local notation "πC" => A.inc (D.w.π : K)
local notation "I" => exponents D.w.p

private theorem pi_ne_zero : πC ≠ 0 :=
  (map_ne_zero A.inc).mpr (Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero))

private theorem pi_norm_pos : 0 < ‖πC‖ := norm_pos_iff.mpr (pi_ne_zero A)

private theorem pi_norm_lt_one : ‖πC‖ < 1 := by
  have h : IsTopologicallyNilpotent (D.w.π : K) :=
    Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp (h.map A.topology.continuous)

private def coeffWeight : Weight O where
  v a := ‖(a : A.C)‖
  zero := norm_zero
  pos a ha := (norm_pos_iff (a := (a : A.C))).mpr (fun h ↦ ha (Subtype.ext h))
  one := norm_one
  mul a b := norm_mul (a : A.C) (b : A.C)
  add a b := IsUltrametricDist.norm_add_le_max (a : A.C) (b : A.C)
  neg a := norm_neg (a : A.C)
  bound a := a.property

private def gaussBaseMap : 𝓞 H →+* O := A.integers.comp (algebraMap (𝓞 H) V)

private theorem frac : IsFractionRing O A.C := by
  refine isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective ?_ Subtype.coe_injective
  intro x
  by_cases h : ‖x‖ ≤ 1
  · exact ⟨⟨x,h⟩, Or.inl rfl⟩
  · refine ⟨⟨x⁻¹, ?_⟩, Or.inr rfl⟩
    change ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)

private theorem isometric_extension {L : Type} [NormedField L] (j : O →+* L)
    (hj : ∀ b : O, ‖j b‖ = ‖(b : A.C)‖) :
    ∃ i : A.C →+* L, (∀ b : O, i b = j b) ∧ ∀ b : A.C, ‖i b‖ = ‖b‖ := by
  have := frac A
  have hinj : Function.Injective j := (RingHom.injective_iff_ker_eq_bot j).mpr (by
    ext b
    rw [RingHom.mem_ker, Ideal.mem_bot, ← norm_eq_zero, hj, norm_eq_zero]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)
  let i : A.C →+* L := IsFractionRing.lift hinj
  have hi (b : O) : i b = j b := IsFractionRing.lift_algebraMap hinj b
  refine ⟨i,hi,fun b ↦ ?_⟩
  by_cases h : ‖b‖ ≤ 1
  · exact (congrArg norm (hi ⟨b,h⟩)).trans (hj ⟨b,h⟩)
  · let u : O := ⟨b⁻¹, by change ‖b⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)⟩
    have he : ‖i b⁻¹‖ = ‖b⁻¹‖ := (congrArg norm (hi u)).trans (hj u)
    rw [map_inv₀, norm_inv, norm_inv, inv_inj] at he
    exact he

private theorem num_eq_mul_den {b : ℚ} (hb : 0 ≤ b) : (b.num.toNat : ℚ) = b * b.den := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hb)]
  exact (div_eq_iff (by exact_mod_cast b.den_ne_zero)).mp b.num_div_den

private def endpointRadius (b : ℚ) (hb : 0 < b) : Radius where
  val := ‖πC‖ ^ (1 / (b : ℝ))
  pos := Real.rpow_pos_of_pos (pi_norm_pos A) _
  lt := Real.rpow_lt_one (pi_norm_pos A).le (pi_norm_lt_one A) (one_div_pos.mpr (by exact_mod_cast hb))

private theorem endpoint_radius_pow (b : ℚ) (hb : 0 < b) :
    (endpointRadius A b hb).val ^ b.num.toNat = ‖πC‖ ^ b.den := by
  have h : (b.num.toNat : ℝ) = (b : ℝ) * b.den := by exact_mod_cast num_eq_mul_den hb.le
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  dsimp only [endpointRadius]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (pi_norm_pos A).le, h, ← mul_assoc,
    one_div_mul_cancel hb', one_mul, Real.rpow_natCast]

private theorem endpoint_radius_mono {b b' : ℚ} (hb : 0 < b) (hb' : 0 < b') (h : b ≤ b') :
    (endpointRadius A b hb).val ≤ (endpointRadius A b' hb').val := by
  dsimp only [endpointRadius]
  exact Real.rpow_le_rpow_of_exponent_ge (pi_norm_pos A) (pi_norm_lt_one A).le
    (one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast h))

private theorem root_monomial_pow {b : ℚ} {hb : 0 < b}
    (L : Model (coeffWeight A) (endpointRadius A b hb) D.w.p) (n : ℕ) :
    L.poly (single (rootIndex D.w.p (n+1)) 1) ^ D.w.p = L.poly (single (rootIndex D.w.p n) 1) := by
  have h : D.w.p • rootIndex D.w.p (n+1) = rootIndex D.w.p n := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex, pow_succ, mul_inv_rev]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast D.w.prime.ne_zero : (D.w.p : ℚ) ≠ 0), one_mul]
  rw [← map_pow, single_pow, h, one_pow]

private def gaussPoint {b : ℚ} {hb : 0 < b}
    (L : Model (coeffWeight A) (endpointRadius A b hb) D.w.p) :
    RankOneSpectrum (L.test (gaussBaseMap A))
      (L.poly (single (rootIndex D.w.p 0) 1)) (endpointRadius A b hb).val := by
  let q : MulRingSeminorm L.A :=
    { toFun := fun a ↦ ‖a‖
      map_zero' := norm_zero
      map_one' := norm_one
      map_mul' := norm_mul
      neg' := norm_neg
      add_le' := norm_add_le }
  have hcont : Continuous (fun a : L.A ↦ ‖a‖) := continuous_norm
  exact ⟨q, hcont, fun a ha ↦ (L.plus (gaussBaseMap A) a).mp ha, L.root_size⟩

private theorem norm_single {b : ℚ} {hb : 0 < b}
    (L : Model (coeffWeight A) (endpointRadius A b hb) D.w.p) (i : I) (a : O) :
    ‖L.poly (single i a)‖ = term (coeffWeight A) (endpointRadius A b hb) i a := by
  classical
  rw [L.size]
  refine le_antisymm (gauss_le _ _ _ fun j ↦ ?_) ?_
  · by_cases h : i = j
    · subst j
      rw [coeff_single, Finsupp.single_eq_same]
    · rw [coeff_single, Finsupp.single_apply, ite_eq_right h, term_zero]
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (endpointRadius A b hb).pos.le _)
  · simpa only [coeff_single, Finsupp.single_eq_same] using term_le (coeffWeight A) (endpointRadius A b hb)
      (single i a) i

open Polynomial in
private theorem scale_coefficients (P : A.C[X]) :
    ∃ a : O, (a : A.C) ≠ 0 ∧ ∀ i : ℕ, ‖(a : A.C) * P.coeff i‖ ≤ 1 := by
  have ht : ∀ i : ℕ, Tendsto (fun n : ℕ ↦ πC ^ n * P.coeff i) atTop (𝓝 0) := by
    intro i
    have h := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (pi_norm_lt_one A)
    simpa only [zero_mul] using h.mul_const (P.coeff i)
  have h (i : ℕ) : ∀ᶠ n in atTop, ‖πC ^ n * P.coeff i‖ ≤ 1 := by
    have h' := (continuous_norm.tendsto 0).comp (ht i)
    rw [norm_zero] at h'
    exact h'.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨n, hn⟩ := ((eventually_all_finset P.support).mpr fun i _ ↦ h i).exists
  refine ⟨⟨πC ^ n, by change ‖πC ^ n‖ ≤ 1; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (pi_norm_lt_one A).le⟩,
    pow_ne_zero _ (pi_ne_zero A), fun i ↦ ?_⟩
  by_cases hi : i ∈ P.support
  · exact hn i hi
  · have he := Polynomial.notMem_support_iff.mp hi
    change ‖πC ^ n * P.coeff i‖ ≤ 1
    rw [he, mul_zero, norm_zero]
    exact zero_le_one

private theorem nsmul_root_injective (d : ℕ) : Function.Injective (fun n : ℕ ↦ n • rootIndex D.w.p d) := by
  intro i j h
  have he := congrArg Subtype.val h
  simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex] at he
  exact_mod_cast mul_right_cancel₀ (inv_ne_zero (pow_ne_zero d (by exact_mod_cast D.w.prime.ne_zero : (D.w.p : ℚ) ≠ 0))) he

open Polynomial in
private theorem gauss_eval_bound {b : ℚ} {hb : 0 < b}
    (L : Model (coeffWeight A) (endpointRadius A b hb) D.w.p)
    {E : Type} [NormedField E] (j : L.A →+* E) (hj : ∀ a, ‖j a‖ = ‖a‖)
    (iC : A.C →+* E) (hi : ∀ a : O, iC a = j (L.poly (single 0 a)))
    (d : ℕ) (P : A.C[X]) (k : ℕ) :
    ‖P.coeff k‖ * ‖j (L.poly (single (rootIndex D.w.p d) 1))‖ ^ k ≤
      ‖P.eval₂ iC (j (L.poly (single (rootIndex D.w.p d) 1)))‖ := by
  classical
  obtain ⟨a,ha,ha'⟩ := scale_coefficients A P
  let z := rootIndex D.w.p d
  let t := j (L.poly (single z 1))
  let v (i : ℕ) : O := ⟨(a : A.C) * P.coeff i, ha' i⟩
  let Q : AddMonoidAlgebra O I := ∑ i ∈ P.support, single (i • z) (v i)
  have hQ : Q.coeff (k • z) = v k := by
    simp only [Q, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, show ∀ i : ℕ, i • z = k • z ↔ i = k from fun i ↦
        (nsmul_root_injective (D := D) d).eq_iff]
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · rename_i h
      apply Subtype.ext
      simp only [v, Polynomial.notMem_support_iff.mp h, mul_zero, Subring.coe_zero]
  have hmap : j (L.poly Q) = iC a * P.eval₂ iC t := by
    dsimp only [Q]
    rw [show P.eval₂ iC t = ∑ i ∈ P.support, iC (P.coeff i) * t ^ i from Polynomial.eval₂_eq_sum,
      Finset.mul_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he : (single (i • z) (v i) : AddMonoidAlgebra O I) =
        single 0 (v i) * single z 1 ^ i := by rw [single_pow, single_mul_single, zero_add, one_pow, mul_one]
    rw [he, map_mul, map_mul, map_pow, map_pow, ← hi (v i)]
    change iC ((a : A.C) * P.coeff i) * t ^ i = _
    rw [map_mul, mul_assoc]
  have ht : ‖t‖ = (endpointRadius A b hb).val ^ (z.val : ℝ) := by
    rw [show ‖t‖ = ‖L.poly (single z 1)‖ from hj _, norm_single, term]
    change ‖(1 : A.C)‖ * (endpointRadius A b hb).val ^ (z.val : ℝ) = _
    rw [norm_one, one_mul]
  have hbound := term_le (coeffWeight A) (endpointRadius A b hb) Q (k • z)
  rw [hQ, ← L.size, ← hj, hmap, term, AddSubgroup.coe_nsmul, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast,
    mul_comm (k : ℝ), Real.rpow_mul (endpointRadius A b hb).pos.le, Real.rpow_natCast, ← ht] at hbound
  change ‖(a : A.C) * P.coeff k‖ * ‖t‖ ^ k ≤ ‖iC a * P.eval₂ iC t‖ at hbound
  have haNorm : ‖iC a‖ = ‖(a : A.C)‖ := by rw [hi, hj, L.coeff_size]; rfl
  rw [norm_mul, norm_mul, haNorm, mul_assoc] at hbound
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)).mp hbound

open Polynomial in
private structure Endpoint (l r : ℚ) (hl : 0 < l) (hr : l < r) (b : ℚ) where
  U : X M (geometric A)
  domain : IsDomain U.test.carrier
  factors : Factors T U.toIntegralLocalTest (.mixed l r hl hr)
  q : MulRingSeminorm U.test.carrier
  bounded : ∀ a ∈ U.test.plus, q a ≤ 1
  coeff : ∀ a : A.C, q (U.coeff a) = ‖a‖
  root_pos : ∀ d, 0 < q (T.root U.toIntegralLocalTest d)
  root_pow : ∀ d, q (T.root U.toIntegralLocalTest d) ^ (D.w.p ^ d * b.num.toNat) = ‖πC‖ ^ b.den
  eval_bound : ∀ (d : ℕ) (P : A.C[X]) (k : ℕ),
    ‖P.coeff k‖ * q (T.root U.toIntegralLocalTest d) ^ k ≤
      q (P.eval₂ U.coeff (T.root U.toIntegralLocalTest d))

private theorem endpoint_exists {l r b : ℚ} (hl : 0 < l) (hr : l < r) (hb₁ : l ≤ b) (hb₂ : b ≤ r) :
    Nonempty (Endpoint A T l r hl hr b) := by
  have hb : 0 < b := hl.trans_le hb₁
  let R := endpointRadius A b hb
  obtain ⟨L⟩ := model_exists (coeffWeight A) R D.w.p
  let x := gaussPoint A L
  let E := x.CompletedResidueField
  let : NormedField E := RankOneSpectrum.instNormedFieldCompletedResidueField x
  have : CompleteSpace E := RankOneSpectrum.instCompleteSpaceCompletedResidueField x
  have : IsUltrametricDist E := x.isUltrametricDist_completedResidueField
  let j : L.A →+* E := x.residueMap
  have hj (a : L.A) : ‖j a‖ = ‖a‖ := x.norm_residueMap a
  let j₀ : O →+* E := j.comp (L.poly.comp singleZeroRingHom)
  have hj₀ (a : O) : ‖j₀ a‖ = ‖(a : A.C)‖ := (hj _).trans (L.coeff_size a)
  obtain ⟨i, hi, hnorm⟩ := isometric_extension A j₀ hj₀
  have hic : Continuous i := (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm]).continuous
  let f : V →+* E := i.comp (geometric A).ι
  have hf : Continuous f := hic.comp (A.topology.continuous.comp continuous_subtypeVal)
  have hfv (a : V) : ‖f a‖ ≤ 1 := (hnorm _).trans_le ((A.bounded a).mpr a.property)
  let t (n : ℕ) : E := j (L.poly (single (rootIndex D.w.p n) 1))
  have hstep (n : ℕ) : t (n+1) ^ D.w.p = t n := by rw [← map_pow, root_monomial_pow]
  have hpow (n : ℕ) : t n ^ (D.w.p ^ n) = t 0 := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ', pow_mul, hstep, ih]
  have ht₀ : ‖t 0‖ = R.val := (hj _).trans L.root_size
  have htpos (n : ℕ) : 0 < ‖t n‖ := by
    have h := congrArg norm (hpow n)
    rw [norm_pow, ht₀] at h
    by_contra! hn
    have he := le_antisymm hn (norm_nonneg _)
    rw [he, zero_pow (pow_ne_zero n D.w.prime.ne_zero)] at h
    exact R.pos.ne' h.symm
  have hnil (n : ℕ) : IsTopologicallyNilpotent (t n) := by
    apply (isTopologicallyNilpotent_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp
    rw [hpow]
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (ht₀.trans_lt R.lt)
  let S := normedFieldTest E (t 0) (ht₀.trans_lt R.lt) (norm_pos_iff.mp (htpos 0))
    (f.comp (algebraMap (𝓞 H) V)) (fun a ↦ hfv _)
  have hfplus (a : V) : f a ∈ S.plus := hfv a
  obtain ⟨pt, hpt⟩ := division_of_roots T S f hf hfplus rfl t
    (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (htpos 0))) hnil hstep
  let U : X M (geometric A) :=
    { test := S
      pt := pt
      toV := f
      continuous_toV := hf
      map_plus := hfplus
      commutes := rfl
      coeff := i
      cont := hic
      bounded := fun a ha ↦ (hnorm a).trans_le ha
      comm := rfl }
  have hroot (n : ℕ) : T.root U.toIntegralLocalTest n = t n := hpt n
  have hπ : ‖f D.w.π‖ = ‖πC‖ := hnorm _
  have hπl : ‖f D.w.π‖ ^ l.den ≤ ‖t 0‖ ^ l.num.toNat := by
    rw [hπ, ht₀, ← endpoint_radius_pow A l hl]
    exact pow_le_pow_left₀ (endpointRadius A l hl).pos.le (endpoint_radius_mono A hl hb hb₁) _
  have hπr : ‖t 0‖ ^ r.num.toNat ≤ ‖f D.w.π‖ ^ r.den := by
    rw [hπ, ht₀, ← endpoint_radius_pow A r (hl.trans hr)]
    exact pow_le_pow_left₀ R.pos.le (endpoint_radius_mono A hb (hl.trans hr) hb₂) _
  have hπne : f D.w.π ≠ 0 := norm_pos_iff.mp (hπ.symm ▸ pi_norm_pos A)
  have hfactors : Factors T U.toIntegralLocalTest (.mixed l r hl hr) := by
    let a := (f D.w.π) ^ l.den / (t 0) ^ l.num.toNat
    let a' := (t 0) ^ r.num.toNat / (f D.w.π) ^ r.den
    refine ⟨hπne.isUnit, ⟨a, ?_, ?_⟩, ⟨a', ?_, ?_⟩⟩
    · change ‖a‖ ≤ 1
      rw [norm_div, norm_pow, norm_pow, div_le_one (pow_pos (htpos 0) _)]
      exact hπl
    · rw [hroot]
      change (f D.w.π) ^ l.den = (t 0) ^ l.num.toNat * a
      rw [mul_comm]
      exact (div_mul_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.mp (htpos 0)))).symm
    · change ‖a'‖ ≤ 1
      rw [norm_div, norm_pow, norm_pow, div_le_one (pow_pos (hπ.symm ▸ pi_norm_pos A) _)]
      exact hπr
    · rw [hroot]
      change (t 0) ^ r.num.toNat = (f D.w.π) ^ r.den * a'
      rw [mul_comm]
      exact (div_mul_cancel₀ _ (pow_ne_zero _ hπne)).symm
  let q : MulRingSeminorm E :=
    { toFun := fun a ↦ ‖a‖
      map_zero' := norm_zero
      map_one' := norm_one
      map_mul' := norm_mul
      neg' := norm_neg
      add_le' := norm_add_le }
  refine ⟨⟨U, inferInstanceAs (IsDomain E), hfactors, q, fun a ha ↦ ha, hnorm, ?_, ?_, ?_⟩⟩
  · intro d
    rw [hroot]
    change 0 < ‖t d‖
    exact htpos d
  · intro d
    rw [hroot]
    change ‖t d‖ ^ (D.w.p ^ d * b.num.toNat) = ‖πC‖ ^ b.den
    rw [← norm_pow, pow_mul, hpow, norm_pow, ht₀]
    exact endpoint_radius_pow A b hb
  · intro d P k
    rw [hroot]
    change ‖P.coeff k‖ * ‖t d‖ ^ k ≤ ‖P.eval₂ i (t d)‖
    exact gauss_eval_bound A L j hj i hi d P k

end GaussPoints

section ConnectedChart

open Polynomial

variable (A : ClosureData D) (T : TowerParameter D.w M)
  (U : X M (geometric A))

local notation "πC" => A.inc (D.w.π : K)
local notation "πU" => U.toV D.w.π

private theorem image_pi (U : X M (geometric A)) : U.coeff πC = U.toV D.w.π :=
  RingHom.congr_fun U.comm D.w.π

private theorem normalized_coefficients (q : RankOneSpectrum U.test πU ‖πC‖) (b : A.C) :
    q.seminorm (U.coeff b) = ‖b‖ := by
  let f : A.C →+* U.test.carrier := U.coeff
  let s : MulRingSeminorm A.C :=
    { toFun := fun a ↦ q.seminorm (f a)
      map_zero' := by rw [map_zero, map_zero]
      map_one' := by rw [map_one, map_one]
      map_mul' := by intro a b; rw [map_mul, map_mul]
      neg' := by intro a; rw [map_neg, map_neg_eq_map]
      add_le' := by intro a b; rw [map_add]; exact map_add_le_add q.seminorm _ _ }
  let n : MulRingSeminorm A.C :=
    { toFun := fun b ↦ ‖b‖
      map_zero' := norm_zero
      map_one' := norm_one
      map_mul' := norm_mul
      neg' := norm_neg
      add_le' := norm_add_le }
  let u := Units.mk0 πC (pi_ne_zero A)
  have hs : s u = ‖πC‖ := by change q.seminorm (U.coeff πC) = _; rw [image_pi, q.normalized]
  have hm (a b : A.C) (h : n a ≤ n b) : s a ≤ s b := by
    change ‖a‖ ≤ ‖b‖ at h
    by_cases hb : b = 0
    · subst b
      rw [norm_zero, norm_le_zero_iff] at h
      rw [h]
    · have hd : a / b ∈ (geometric A).plus := by
        change ‖a / b‖ ≤ 1
        rw [norm_div, div_le_one (norm_pos_iff.mpr hb)]
        exact h
      have hq : s (a / b) ≤ 1 := q.le_one_on_plus _ (U.bounded _ hd)
      have he := congrArg s (div_mul_cancel₀ a hb)
      rw [map_mul] at he
      exact he ▸ mul_le_of_le_one_left (apply_nonneg s b) hq
  have he := mulRingSeminorm_eq_of_normalized_le u (pi_norm_pos A) (pi_norm_lt_one A) s n hs rfl hm
  exact congrArg (fun p : MulRingSeminorm A.C ↦ p b) he

private theorem root_power (d : ℕ) : T.root U.toIntegralLocalTest d ^ (D.w.p ^ d) =
    T.root U.toIntegralLocalTest 0 := by
  induction d with
  | zero => rw [pow_zero, pow_one]
  | succ d ih => rw [pow_succ', pow_mul, T.root_pow, ih]

private theorem root_values {l r : ℚ} {hl : 0 < l} {hr : l < r}
    (h : Factors T U.toIntegralLocalTest (.mixed l r hl hr))
    (q : RankOneSpectrum U.test πU ‖πC‖) (d : ℕ) :
    0 < q.seminorm (T.root U.toIntegralLocalTest d) ∧
      ‖πC‖ ^ l.den ≤ q.seminorm (T.root U.toIntegralLocalTest d) ^ (D.w.p ^ d * l.num.toNat) ∧
      q.seminorm (T.root U.toIntegralLocalTest d) ^ (D.w.p ^ d * r.num.toNat) ≤ ‖πC‖ ^ r.den := by
  obtain ⟨_, ⟨a,ha,he⟩, ⟨b,hb,he'⟩⟩ := h
  have hL := congrArg q.seminorm he
  have hR := congrArg q.seminorm he'
  rw [map_mul, map_pow, map_pow, q.normalized] at hL hR
  have hL' := hL.trans_le (mul_le_of_le_one_right (pow_nonneg (apply_nonneg _ _) _) (q.le_one_on_plus a ha))
  have hR' := hR.trans_le (mul_le_of_le_one_right (pow_nonneg (pi_norm_pos A).le _) (q.le_one_on_plus b hb))
  have hpow := congrArg q.seminorm (root_power A T U d)
  rw [map_pow] at hpow
  have hu : IsUnit (T.root U.toIntegralLocalTest d) :=
    (isUnit_pow_iff (pow_ne_zero d D.w.prime.ne_zero)).mp (by rw [root_power A T U d]; exact (T.punctured U.toIntegralLocalTest).isUnit)
  have hn : q.seminorm (T.root U.toIntegralLocalTest d) ≠ 0 :=
    (hu.map q.seminorm.toMonoidWithZeroHom.toMonoidHom).ne_zero
  have hpos := lt_of_le_of_ne (apply_nonneg q.seminorm _) hn.symm
  exact ⟨hpos, by rw [pow_mul, hpow]; exact hL', by rw [pow_mul, hpow]; exact hR'⟩

private theorem num_pos {l : ℚ} (hl : 0 < l) : l.num.toNat ≠ 0 := by
  have h := Rat.num_pos.mpr hl
  omega

private theorem monomial_between {a v lo hi ρ : ℝ} (ha : 0 ≤ a) (hlo : 0 < lo)
    (hhi : 0 < hi) (hl : lo ≤ v) (hr : v ≤ hi) (hρ : 0 ≤ ρ) (k N : ℕ)
    (hL : a * lo ^ k ≤ ρ * lo ^ N) (hR : a * hi ^ k ≤ ρ * hi ^ N) :
    a * v ^ k ≤ ρ * v ^ N := by
  rcases le_total N k with h | h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_left_comm] at hR
    have h' : a * hi ^ m ≤ ρ := (mul_le_mul_iff_right₀ (pow_pos hhi N)).mp (by rwa [mul_comm ρ] at hR)
    have h'' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlo.le.trans hl) hr m) ha).trans h'
    rw [pow_add, mul_left_comm, mul_comm ρ]
    exact mul_le_mul_of_nonneg_left h'' (pow_nonneg (hlo.le.trans hl) _)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_left_comm] at hL
    have h' : a ≤ ρ * lo ^ m := (mul_le_mul_iff_right₀ (pow_pos hlo k)).mp (by rwa [mul_comm a] at hL)
    have h'' := h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo.le hl m) hρ)
    rw [pow_add, mul_left_comm, mul_comm a]
    exact mul_le_mul_of_nonneg_left h'' (pow_nonneg (hlo.le.trans hl) _)

private theorem endpoint_bound {l r b : ℚ} {hl : 0 < l} {hr : l < r}
    (E : Endpoint A T l r hl hr b) (f : Arrow ⟨geometric A, ⊥⟩ U E.U)
    {e x a : U.test.carrier} (he : IsIdempotentElem e) (ha : a ∈ U.test.plus) (hxa : x - e = πU * a)
    (d N : ℕ) (P : A.C[X])
    (hP : x * T.root U.toIntegralLocalTest d ^ N = P.eval₂ U.coeff (T.root U.toIntegralLocalTest d)) :
    ∃ c : A.C, (c = 0 ∨ c = 1) ∧ ∀ k : ℕ,
      ‖(P - Polynomial.C c * Polynomial.X ^ N).coeff k‖ * E.q (T.root E.U.toIntegralLocalTest d) ^ k ≤
        ‖πC‖ * E.q (T.root E.U.toIntegralLocalTest d) ^ N := by
  let φ := f.φ.toRingHom
  have hπmap : φ πU = E.U.coeff πC := by
    rw [← image_pi A U]
    exact RingHom.congr_fun f.coeff πC
  have hq : E.q (φ x - φ e) ≤ ‖πC‖ := by
    rw [← map_sub, hxa, map_mul, map_mul, hπmap, E.coeff]
    exact mul_le_of_le_one_right (norm_nonneg _) (E.bounded _ (f.φ.map_mem_plus _ ha))
  have := E.domain
  obtain ⟨c,hc,hce⟩ : ∃ c : A.C, (c = 0 ∨ c = 1) ∧ φ e = E.U.coeff c := by
    rcases (he.map φ).eq_zero_or_one with hz | ho
    · exact ⟨0,Or.inl rfl,hz.trans (map_zero _).symm⟩
    · exact ⟨1,Or.inr rfl,ho.trans (map_one _).symm⟩
  have hroot := trivialArrow_map_root T f d
  let P' : Polynomial (geometric A).R := P
  let c' : (geometric A).R := c
  have hp : x * T.root U.toIntegralLocalTest d ^ N = P'.eval₂ U.coeff (T.root U.toIntegralLocalTest d) := hP
  have hPx := congrArg φ hp
  change φ (x * T.root U.toIntegralLocalTest d ^ N) = _ at hPx
  rw [map_mul, map_pow, show φ (T.root U.toIntegralLocalTest d) = _ from hroot,
    Polynomial.hom_eval₂, show φ (T.root U.toIntegralLocalTest d) = _ from hroot,
    show φ.comp U.coeff = E.U.coeff from f.coeff] at hPx
  let Q := P' - Polynomial.C c' * Polynomial.X ^ N
  have hEval : Q.eval₂ E.U.coeff (T.root E.U.toIntegralLocalTest d) =
      (φ x - φ e) * T.root E.U.toIntegralLocalTest d ^ N := by
    dsimp only [Q]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      ← show φ e = E.U.coeff c' from hce, ← hPx, sub_mul]
  refine ⟨c,hc,fun k ↦ ?_⟩
  refine (E.eval_bound d Q k).trans ?_
  rw [hEval, map_mul, map_pow]
  exact mul_le_mul_of_nonneg_right hq (pow_nonneg (apply_nonneg E.q _) _)

private theorem endpoint_constant_agrees (P : A.C[X]) (N : ℕ) (c c' : A.C)
    (hc : c = 0 ∨ c = 1) (hc' : c' = 0 ∨ c' = 1) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hL : ‖(P - Polynomial.C c * Polynomial.X ^ N).coeff N‖ * lo ^ N ≤ ‖πC‖ * lo ^ N)
    (hR : ‖(P - Polynomial.C c' * Polynomial.X ^ N).coeff N‖ * hi ^ N ≤ ‖πC‖ * hi ^ N) : c = c' := by
  have hcoeff (z : A.C) : (P - Polynomial.C z * Polynomial.X ^ N).coeff N = P.coeff N - z := by
    rw [Polynomial.coeff_sub, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_same]
  rw [hcoeff] at hL hR
  have h₁ := (mul_le_mul_iff_left₀ (pow_pos hlo N)).mp hL
  have h₂ := (mul_le_mul_iff_left₀ (pow_pos hhi N)).mp hR
  have h : ‖c - c'‖ < 1 := calc
    ‖c - c'‖ = ‖-(P.coeff N - c) + (P.coeff N - c')‖ := by rw [neg_sub, sub_add_sub_cancel]
    _ ≤ max ‖-(P.coeff N - c)‖ ‖P.coeff N - c'‖ := IsUltrametricDist.norm_add_le_max _ _
    _ < 1 := by rw [norm_neg]; exact (max_le h₁ h₂).trans_lt (pi_norm_lt_one A)
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> try rfl
  · rw [zero_sub, norm_neg, norm_one] at h
    exact (lt_irrefl _ h).elim
  · rw [sub_zero, norm_one] at h
    exact (lt_irrefl _ h).elim

private theorem eval_bound_between (q : RankOneSpectrum U.test πU ‖πC‖) (d N : ℕ)
    (P : A.C[X]) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hl : lo ≤ q.seminorm (T.root U.toIntegralLocalTest d))
    (hr : q.seminorm (T.root U.toIntegralLocalTest d) ≤ hi)
    (hL : ∀ k : ℕ, ‖P.coeff k‖ * lo ^ k ≤ ‖πC‖ * lo ^ N)
    (hR : ∀ k : ℕ, ‖P.coeff k‖ * hi ^ k ≤ ‖πC‖ * hi ^ N) :
    q.seminorm (P.eval₂ U.coeff (T.root U.toIntegralLocalTest d)) ≤
      ‖πC‖ * q.seminorm (T.root U.toIntegralLocalTest d) ^ N := by
  let t := T.root U.toIntegralLocalTest d
  let f : A.C →+* U.test.carrier := U.coeff
  change q.seminorm (P.eval₂ f t) ≤ ‖πC‖ * q.seminorm t ^ N
  rw [show P.eval₂ f t = ∑ k ∈ P.support, f (P.coeff k) * t ^ k from Polynomial.eval₂_eq_sum]
  have hterm (k : ℕ) : q.seminorm (f (P.coeff k) * t ^ k) ≤ ‖πC‖ * q.seminorm t ^ N := by
    rw [map_mul, map_pow, show q.seminorm (f (P.coeff k)) = ‖P.coeff k‖ from normalized_coefficients A U q _]
    exact monomial_between (norm_nonneg _) hlo hhi hl hr (norm_nonneg _) k N (hL k) (hR k)
  by_cases hs : P.support.Nonempty
  · exact (q.isNonarchimedean.apply_sum_le_sup hs).trans ((Finset.sup'_le_iff hs _).mpr fun k _ ↦ hterm k)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, map_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (apply_nonneg _ _) _)

private theorem root_value_between {l r : ℚ} {hl : 0 < l} {hr : l < r}
    (h : Factors T U.toIntegralLocalTest (.mixed l r hl hr))
    (q : RankOneSpectrum U.test πU ‖πC‖) (d : ℕ)
    (L : Endpoint A T l r hl hr l) (R : Endpoint A T l r hl hr r) :
    L.q (T.root L.U.toIntegralLocalTest d) ≤ q.seminorm (T.root U.toIntegralLocalTest d) ∧
    q.seminorm (T.root U.toIntegralLocalTest d) ≤ R.q (T.root R.U.toIntegralLocalTest d) := by
  obtain ⟨hp,hL,hR⟩ := root_values A T U h q d
  refine ⟨(pow_le_pow_iff_left₀ (L.root_pos d).le hp.le
    (mul_ne_zero (pow_ne_zero d D.w.prime.ne_zero) (num_pos hl))).mp ?_,
    (pow_le_pow_iff_left₀ hp.le (R.root_pos d).le
    (mul_ne_zero (pow_ne_zero d D.w.prime.ne_zero) (num_pos (hl.trans hr)))).mp ?_⟩
  · rwa [L.root_pow]
  · rwa [R.root_pow]

private theorem approximate_idempotent (hπ : IsUnit πU)
    (hd : Dense (laurentPolynomials T U : Set U.test.carrier)) (e : U.test.carrier) :
    ∃ (x a : U.test.carrier), a ∈ U.test.plus ∧ x - e = πU * a ∧ x ∈ laurentPolynomials T U := by
  obtain ⟨w,hw⟩ := hπ
  let S := {x : U.test.carrier | (↑(w⁻¹) : U.test.carrier) * (x - e) ∈ U.test.plus}
  have hS : IsOpen S := U.test.isOpen_plus.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have he : e ∈ S := by change (↑(w⁻¹) : U.test.carrier) * (e-e) ∈ U.test.plus; rw [sub_self,mul_zero]; exact U.test.plus.zero_mem
  obtain ⟨x,hx,ha⟩ := hd.exists_mem_open hS ⟨e,he⟩
  let a := (↑(w⁻¹) : U.test.carrier) * (x-e)
  refine ⟨x,a,ha,?_ ,hx⟩
  rw [← hw, show a = (↑(w⁻¹) : U.test.carrier) * (x-e) from rfl, ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

private theorem seminorm_close_constant (q : RankOneSpectrum U.test πU ‖πC‖)
    {x e a : U.test.carrier} (ha : a ∈ U.test.plus) (hxa : x-e = πU*a) (d N : ℕ)
    (P : A.C[X]) (hP : x * T.root U.toIntegralLocalTest d ^ N = P.eval₂ U.coeff (T.root U.toIntegralLocalTest d))
    (c : A.C) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hl : lo ≤ q.seminorm (T.root U.toIntegralLocalTest d)) (hr : q.seminorm (T.root U.toIntegralLocalTest d) ≤ hi)
    (hL : ∀ k : ℕ, ‖(P-Polynomial.C c*Polynomial.X^N).coeff k‖ * lo^k ≤ ‖πC‖ * lo^N)
    (hR : ∀ k : ℕ, ‖(P-Polynomial.C c*Polynomial.X^N).coeff k‖ * hi^k ≤ ‖πC‖ * hi^N) :
    q.seminorm (e - U.coeff c) ≤ ‖πC‖ := by
  let t := T.root U.toIntegralLocalTest d
  let f : A.C →+* U.test.carrier := U.coeff
  let Q := P-Polynomial.C c*Polynomial.X^N
  have hQ : (x - f c) * t^N = Q.eval₂ f t := by
    dsimp only [Q]
    have hP' : x * t^N = P.eval₂ f t := hP
    rw [sub_mul, hP', Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have hbound := eval_bound_between A T U q d N Q hlo hhi hl hr hL hR
  change q.seminorm (Q.eval₂ f t) ≤ ‖πC‖ * q.seminorm t ^ N at hbound
  rw [← hQ, map_mul, map_pow] at hbound
  have hx := (mul_le_mul_iff_left₀ (pow_pos (hlo.trans_le hl) N)).mp hbound
  have he : q.seminorm (e-x) ≤ ‖πC‖ := by
    rw [← neg_sub, map_neg_eq_map, hxa, map_mul, q.normalized]
    exact mul_le_of_le_one_right (norm_nonneg _) (q.le_one_on_plus a ha)
  rw [show e - U.coeff c = (e-x)+(x-f c) by abel]
  exact (q.isNonarchimedean _ _).trans (max_le he hx)

/-- Paper: Complete IV.1.8.2, p. 398. A geometric mixed chart is connected.
Approximate its clopen idempotent by a finite Laurent polynomial. The two
Gauss endpoint tests force the same constant term of the idempotent, and
bound its difference from that constant at every normalized seminorm. -/
theorem geometric_chart_connected {l r : ℚ} {hl : 0 < l} {hr : l < r}
    (hRep : ∀ W : X M (geometric A), Factors T W.toIntegralLocalTest (.mixed l r hl hr) ↔
      Nonempty (Arrow ⟨geometric A, ⊥⟩ U W))
    (hd : Dense (laurentPolynomials T U : Set U.test.carrier)) : ConnectedSpace (spa U.test.plus) := by
  obtain ⟨L⟩ := endpoint_exists A T hl hr le_rfl hr.le
  obtain ⟨R⟩ := endpoint_exists A T hl hr hr.le le_rfl
  obtain ⟨f⟩ := (hRep L.U).mp L.factors
  obtain ⟨g⟩ := (hRep R.U).mp R.factors
  have := L.domain
  have : Nontrivial U.test.carrier := f.φ.toRingHom.domain_nontrivial
  obtain ⟨i,_,_⟩ := (arrow_laws (Q := ⟨geometric A, ⊥⟩) U).1
  have hSelf := (hRep U).mpr ⟨i⟩
  have hπ : IsUnit πU := hSelf.1
  have hπnil : IsTopologicallyNilpotent πU := by
    rw [← image_pi A U]
    have h : IsTopologicallyNilpotent πC := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (pi_norm_lt_one A)
    exact h.map U.cont
  refine connectedSpace_iff_clopen.mpr ⟨spa_nonempty, fun S hS ↦ ?_⟩
  obtain ⟨e,he,hS'⟩ := spa_clopen_idempotent S hS
  obtain ⟨x,a,ha,hxa,hx⟩ := approximate_idempotent A T U hπ hd e
  obtain ⟨d,N,P,hP⟩ := (mem_laurentPolynomials T U x).mp hx
  obtain ⟨c,hc,hL⟩ := endpoint_bound A T U L f he ha hxa d N P hP
  obtain ⟨c',hc',hR⟩ := endpoint_bound A T U R g he ha hxa d N P hP
  have hcEq := endpoint_constant_agrees A P N c c' hc hc' (L.root_pos d) (R.root_pos d) (hL N) (hR N)
  subst c'
  let fC : A.C →+* U.test.carrier := U.coeff
  have hsmall (q : RankOneSpectrum U.test πU ‖πC‖) : q.seminorm (e-fC c) ≤ ‖πC‖ := by
    obtain ⟨hl',hr'⟩ := root_value_between A T U hSelf q d L R
    exact seminorm_close_constant A T U q ha hxa d N P hP c (L.root_pos d) (R.root_pos d) hl' hr' hL hR
  have hz (q : RankOneSpectrum U.test πU ‖πC‖) : q.seminorm (e-fC c) = 0 := by
    have h := (hsmall q).trans_lt (pi_norm_lt_one A)
    rcases hc with rfl | rfl
    · rw [map_zero, sub_zero] at h ⊢
      exact ((he.map q.seminorm).eq_zero_or_one).resolve_right fun h' ↦ by rw [h'] at h; exact (lt_irrefl _ h)
    · rw [map_one, ← neg_sub, map_neg_eq_map] at h ⊢
      exact ((he.one_sub.map q.seminorm).eq_zero_or_one).resolve_right fun h' ↦ by rw [h'] at h; exact (lt_irrefl _ h)
  have hzero : normalizedSpectralNorm U.test πU ‖πC‖ (e-fC c) = 0 := by
    refine le_antisymm (Real.iSup_le (fun q ↦ (hz q).le) le_rfl)
      (Real.iSup_nonneg (fun q : RankOneSpectrum U.test πU ‖πC‖ ↦ apply_nonneg q.seminorm _))
  have heq := ((normalizedSpectralNorm_spec U.test πU hπ hπnil ‖πC‖
    (pi_norm_pos A) (pi_norm_lt_one A)).2.2.2.2.2.2.1 _).mp hzero
  have heq' : e = fC c := sub_eq_zero.mp heq
  rcases hc with rfl | rfl
  · rw [map_zero] at heq'
    exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ (hS' v).mp hv (heq'.symm ▸ map_zero _))
  · rw [map_one] at heq'
    exact Or.inr (Set.eq_univ_of_forall fun v ↦ (hS' v).mpr (by rw [heq',map_one]; exact one_ne_zero))

end ConnectedChart

end Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools
