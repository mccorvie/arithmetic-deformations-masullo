module

public import Masullo.AppendixA.CoordinateChange.FlagFaceMaps
public import Masullo.AppendixA.Graphs.RankOneComposition
public import Mathlib.Algebra.DualNumber
import Masullo.AppendixA.CoordinateChange.LiftGraphExamples_Imports

/-! Complete, Appendix A.

ADI v1, §§3.1–3.4. Concrete coefficient tests and roofs for enlarged targets. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory Limits
open scoped Classical TensorProduct
attribute [local instance] HasDerivedCategory.standard
open Masullo.ADII (h)
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

section purePowersHelpers
open MvPolynomial Finsupp

private abbrev ppM1 : Fin 2 →₀ ℕ := single 0 2 + single 1 1
private abbrev ppM2 : Fin 2 →₀ ℕ := single 0 1 + single 1 2

/-- The integral functional `coeff(u²v) - coeff(uv²)`. -/
private def ppPsi (g : MvPolynomial (Fin 2) ℤ) : ℤ := (g).coeff (ppM1) - (g).coeff (ppM2)

private lemma ppFin2_ext {x y : Fin 2 →₀ ℕ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ Finsupp.ext fun i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma ppDegree (x : Fin 2 →₀ ℕ) : x.degree = x 0 + x 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma ppPsi_eq_zero {g : MvPolynomial (Fin 2) ℤ} {k : ℕ} (hk : 4 ≤ k)
    (hg : g ∈ idealOfVars (Fin 2) ℤ ^ k) : ppPsi g = 0 := by
  rw [mem_pow_idealOfVars_iff'] at hg
  rw [ppPsi, hg ppM1 (by simp [ppDegree]; omega), hg ppM2 (by simp [ppDegree]; omega), sub_zero]

private lemma ppPsi_add (f g : MvPolynomial (Fin 2) ℤ) : ppPsi (f + g) = ppPsi f + ppPsi g := by
  simp only [ppPsi, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring

private lemma ppPsi_smul (c : ℤ) (f : MvPolynomial (Fin 2) ℤ) : ppPsi (C c * f) = c * ppPsi f := by
  simp only [ppPsi, coeff_C_mul]; ring

/-- Linear part of an element of the variable ideal. -/
private def ppLin (c0 c1 : ℤ) : MvPolynomial (Fin 2) ℤ :=
  monomial (single 0 1) c0 + monomial (single 1 1) c1

private lemma ppLin_mem (c0 c1 : ℤ) : ppLin c0 c1 ∈ idealOfVars (Fin 2) ℤ := by
  rw [← pow_one (idealOfVars (Fin 2) ℤ), mem_pow_idealOfVars_iff']
  intro x hx
  rw [ppDegree] at hx
  have : x = 0 := ppFin2_ext.2 ⟨by simp; omega, by simp; omega⟩
  subst this
  simp [ppLin, coeff_monomial]

private lemma ppDecomp {a : MvPolynomial (Fin 2) ℤ} (ha : a ∈ idealOfVars (Fin 2) ℤ) :
    a - ppLin ((a).coeff (single 0 1)) ((a).coeff (single 1 1)) ∈ idealOfVars (Fin 2) ℤ ^ 2 := by
  rw [← pow_one (idealOfVars (Fin 2) ℤ), mem_pow_idealOfVars_iff'] at ha
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [ppDegree] at hx
  rw [AddMonoidAlgebra.coeff_sub_apply, ppLin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial]
  rcases (by omega : x 0 + x 1 = 0 ∨ (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1)) with h | h | h
  · have hx0 : x = 0 := ppFin2_ext.2 ⟨by simp; omega, by simp; omega⟩
    subst hx0
    simp [ha 0 (by simp)]
  · have hx0 : x = single 0 1 := ppFin2_ext.2 ⟨by simp; omega, by simp; omega⟩
    subst hx0
    simp [ppFin2_ext]
  · have hx0 : x = single 1 1 := ppFin2_ext.2 ⟨by simp; omega, by simp; omega⟩
    subst hx0
    simp [ppFin2_ext]

private lemma ppPsi_lin_sq (c0 c1 : ℤ) : ppPsi (ppLin c0 c1 ^ 2) = 0 := by
  simp only [ppPsi, ppLin, sq, add_mul, mul_add, monomial_mul_monomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    ppFin2_ext]
  simp

private lemma ppPsi_lin_cube (c0 c1 : ℤ) :
    ppPsi (ppLin c0 c1 ^ 3) = 3 * (c0 * c1 * (c0 - c1)) := by
  simp only [ppPsi, ppLin, pow_succ, pow_zero, one_mul, add_mul, mul_add, monomial_mul_monomial,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ppFin2_ext]
  simp
  ring

private lemma ppMain {a : MvPolynomial (Fin 2) ℤ} (ha : a ∈ idealOfVars (Fin 2) ℤ) (n : ℕ) :
    (n.factorial : ℤ) ∣ ppPsi (a ^ n) := by
  set L := ppLin ((a).coeff (single 0 1)) ((a).coeff (single 1 1)) with hL
  have hr := ppDecomp ha
  rw [← hL] at hr
  set r := a - L with hrdef
  have hLm : L ∈ idealOfVars (Fin 2) ℤ := ppLin_mem _ _
  have har : a = L + r := by rw [hrdef]; ring
  match n with
  | 0 => simp [ppPsi, coeff_one]  -- check
  | 1 => simp
  | 2 =>
    have h4 : r ^ 2 ∈ idealOfVars (Fin 2) ℤ ^ 4 := by
      simpa [← pow_mul] using Ideal.pow_mem_pow hr 2
    have : a ^ 2 = L ^ 2 + C 2 * (L * r) + r ^ 2 := by rw [har]; simp only [map_ofNat]; ring
    rw [this, ppPsi_add, ppPsi_add, ppPsi_smul, ppPsi_lin_sq, ppPsi_eq_zero le_rfl h4]
    exact ⟨ppPsi (L * r), by simp⟩
  | 3 =>
    have h4 : 3 * (L ^ 2 * r) + 3 * (L * r ^ 2) + r ^ 3 ∈ idealOfVars (Fin 2) ℤ ^ 4 := by
      have hL2 : L ^ 2 ∈ idealOfVars (Fin 2) ℤ ^ 2 := Ideal.pow_mem_pow hLm 2
      have hr2 : r ^ 2 ∈ idealOfVars (Fin 2) ℤ ^ 4 := by
        simpa [← pow_mul] using Ideal.pow_mem_pow hr 2
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · refine Ideal.mul_mem_left _ _ ?_
        simpa [← pow_add] using Ideal.mul_mem_mul hL2 hr
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hr2)
      · rw [pow_succ]; exact Ideal.mul_mem_right _ _ hr2
    have : a ^ 3 = L ^ 3 + (3 * (L ^ 2 * r) + 3 * (L * r ^ 2) + r ^ 3) := by rw [har]; ring
    rw [this, ppPsi_add, ppPsi_eq_zero le_rfl h4, add_zero, ppPsi_lin_cube]
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ((a).coeff (single 0 1)) * ((a).coeff (single 1 1)) *
        (((a).coeff (single 0 1)) - ((a).coeff (single 1 1))) := by
      rcases Int.even_or_odd ((a).coeff (single 0 1)) with h0 | h0 <;>
      rcases Int.even_or_odd ((a).coeff (single 1 1)) with h1 | h1
      · exact (h0.mul_right _).mul_right _ |>.two_dvd
      · exact (h0.mul_right _).mul_right _ |>.two_dvd
      · exact (h1.mul_left _).mul_right _ |>.two_dvd
      · exact ((h0.sub_odd h1).mul_left _).two_dvd
    exact ⟨k, by rw [hk]; simp [Nat.factorial]; ring⟩
  | n + 4 =>
    rw [ppPsi_eq_zero (k := n + 4) (by omega) (Ideal.pow_mem_pow ha _)]
    exact dvd_zero _

end purePowersHelpers

/-- Paper: Complete Remark A.3.1.8, p. 467. After specializing both source coordinates to zero,
the integral span of pure divided powers of elements of (u,v) misses u²v/2. -/
theorem Graph.pure_powers_miss_mixed :
    let A := MvPolynomial (Fin 2) ℤ
    let B := MvPolynomial (Fin 2) ℚ
    let I : Ideal A := Ideal.span (Set.range MvPolynomial.X)
    let red : A →+* B := MvPolynomial.map (Int.castRingHom ℚ)
    let u : B := MvPolynomial.X 0
    let v : B := MvPolynomial.X 1
    (1/2 : ℚ) • (u^2*v) ∉ Submodule.span ℤ
      {z : B | ∃ (n : ℕ) (a : A), a ∈ I ∧ z = (n.factorial : ℚ)⁻¹ • (red a)^n} := by
  intro A B I red u v hmem
  let φ : B →ₗ[ℤ] ℚ := (MvPolynomial.lcoeff ℚ ppM1 - MvPolynomial.lcoeff ℚ ppM2).restrictScalars ℤ
  have hφ : ∀ g : B, φ g = (g).coeff (ppM1) - (g).coeff (ppM2) := fun g ↦ rfl
  have hle : Submodule.span ℤ
      {z : B | ∃ (n : ℕ) (a : A), a ∈ I ∧ z = (n.factorial : ℚ)⁻¹ • (red a)^n} ≤
      (Submodule.span ℤ {(1 : ℚ)}).comap φ := by
    rw [Submodule.span_le]
    rintro z ⟨n, a, ha, rfl⟩
    obtain ⟨k, hk⟩ := ppMain ha n
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_span_singleton]
    refine ⟨k, ?_⟩
    rw [hφ, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, ← map_pow,
      MvPolynomial.coeff_map, MvPolynomial.coeff_map, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← map_sub]
    have : (Int.castRingHom ℚ) (((a ^ n)).coeff (ppM1) - ((a ^ n)).coeff (ppM2))
        = (n.factorial : ℚ) * k := by
      rw [show ((a ^ n)).coeff (ppM1) - ((a ^ n)).coeff (ppM2) = ppPsi (a ^ n)
        from rfl, hk]
      simp
    rw [this, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul,
      zsmul_eq_mul, mul_one]
  have h := hle hmem
  rw [Submodule.mem_comap, Submodule.mem_span_singleton, hφ] at h
  obtain ⟨k, hk⟩ := h
  have hu : u ^ 2 * v = MvPolynomial.monomial ppM1 (1 : ℚ) := by
    simp only [u, v]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hu, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial] at hk
  simp [ppFin2_ext] at hk
  have : (2 * k : ℚ) = 1 := by rw [hk]; norm_num
  have : (2 * k : ℤ) = 1 := by exact_mod_cast this
  omega


section splitSelectorHelpers
variable (C : Type*) [CommRing C]

private lemma sel_decomp (a : C × C) :
    a = algebraMap C (C × C) a.1 + (a.2 - a.1) • ((0,1) : C × C) := by
  ext <;> simp

private lemma sel_key (e : (C × C) ⊗[C] (C × C))
    (he : e * (((0,1) : C × C) ⊗ₜ[C] (1 : C × C)) = e * ((1 : C × C) ⊗ₜ[C] ((0,1) : C × C)))
    (a : C × C) :
    e * (a ⊗ₜ[C] (1 : C × C)) = e * ((1 : C × C) ⊗ₜ[C] a) := by
  rw [sel_decomp C a]
  simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_add, mul_smul_comm, he]

private lemma sel_mu (e : (C × C) ⊗[C] (C × C))
    (he : ∀ a : C × C, e * (a ⊗ₜ[C] (1 : C × C)) = e * ((1 : C × C) ⊗ₜ[C] a))
    (x : (C × C) ⊗[C] (C × C)) :
    e * x = e * ((1 : C × C) ⊗ₜ[C] (Algebra.TensorProduct.lmul' C x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have : a ⊗ₜ[C] b = (a ⊗ₜ[C] (1 : C × C)) * ((1 : C × C) ⊗ₜ[C] b) := by simp
    rw [this, ← mul_assoc, he, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.lmul'_apply_tmul,
      mul_one]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, TensorProduct.tmul_add, mul_add]

end splitSelectorHelpers

/-- Paper: Complete Example A.3.3.18, p. 479. On the split étale double cover the selector
has the displayed polynomial representative and kills exactly the off-diagonal factors. -/
theorem split_selector (C : Type*) [CommRing C] [Nontrivial C] :
    let R := C × C
    let z : R := (0,1)
    let l := z ⊗ₜ[C] (1 : R)
    let r := (1 : R) ⊗ₜ[C] z
    let e := l*r + (1-l)*(1-r)
    let μ : (R ⊗[C] R) →ₐ[C] R := Algebra.TensorProduct.lmul' C
    IsIdempotentElem e ∧ μ e = 1 ∧ e ≠ 1 ∧ (∀ x, μ x = 0 ↔ e*x = 0) ∧
      ∃ f : Localization.Away e ≃+* R, ∀ x, f (algebraMap _ _ x) = μ x := by
  intro R z l r e μ
  have hz : z * z = z := by
    exact Prod.ext (mul_zero (0 : C)) (mul_one (1 : C))
  have hl : IsIdempotentElem l := by
    simp only [IsIdempotentElem, l, Algebra.TensorProduct.tmul_mul_tmul, hz, mul_one]
  have hr : IsIdempotentElem r := by
    simp only [IsIdempotentElem, r, Algebra.TensorProduct.tmul_mul_tmul, hz, mul_one]
  have hee : IsIdempotentElem e := by
    show e * e = e
    simp only [e]
    linear_combination (1 - 4*r + 4*r^2) * hl.eq + hr.eq
  have hμl : μ l = z := by simp [μ, l]
  have hμr : μ r = z := by simp [μ, r]
  have hμe : μ e = 1 := by
    simp only [e, map_add, map_mul, map_sub, map_one, hμl, hμr]; linear_combination 2 * hz
  have helr : e * l = e * r := by
    have h1 : e * l = l * r := by
      simp only [e]; linear_combination (2*r - 1) * hl.eq
    have h2 : e * r = l * r := by
      simp only [e]; linear_combination (2*l - 1) * hr.eq
    rw [h1, h2]
  have hkey := sel_mu C e (sel_key C e helr)
  have hμ1 : ∀ x, μ (e * x) = μ x := fun x ↦ by rw [map_mul, hμe, one_mul]
  have hiff : ∀ x y, μ x = μ y ↔ e * x = e * y := fun x y ↦
    ⟨fun h ↦ by rw [hkey x, hkey y, h], fun h ↦ by rw [← hμ1 x, h, hμ1]⟩
  refine ⟨hee, hμe, ?_, fun x ↦ by simpa [mul_zero, map_zero] using hiff x 0, ?_⟩
  · intro h1
    let g : R ⊗[C] R →ₐ[C] C :=
      Algebra.TensorProduct.productMap (AlgHom.snd C C C) (AlgHom.fst C C C)
    have : g e = 0 := by
      simp [g, e, l, r]
      exact (by simp : (1 : C) * 0 + (1 - 1) * (1 - 0) = 0)
    rw [h1, map_one] at this
    exact one_ne_zero this
  · let _ : Algebra (R ⊗[C] R) R := μ.toRingHom.toAlgebra
    have hloc : IsLocalization.Away e R :=
      IsLocalization.away_of_isIdempotentElem_of_mul hee (fun x y ↦ hiff x y)
        (fun y ↦ ⟨(1 : R) ⊗ₜ[C] y, by simp [RingHom.algebraMap_toAlgebra, μ]⟩)
    exact ⟨(IsLocalization.algEquiv (Submonoid.powers e) (Localization.Away e) R).toRingEquiv,
      fun x ↦ by simp [RingHom.algebraMap_toAlgebra]⟩


section nonregularEquation

open TauCeti
open TrivSqZeroExt
open scoped Classical Pointwise
local notation "DA" => DualNumber S
local notation "epsS" => (DualNumber.eps : DA)

section

private theorem sec3s_polynomial_split (x : Polynomial S) :
    x = x.divX.divX * Polynomial.X ^ 2 + Polynomial.C (x.coeff 1) * Polynomial.X +
      Polynomial.C (x.coeff 0) := by
  conv_lhs => rw [← Polynomial.divX_mul_X_add x, ← Polynomial.divX_mul_X_add x.divX]
  rw [Polynomial.coeff_divX]
  ring

private theorem sec3s_aeval (x : Polynomial S) :
    Polynomial.aeval epsS x = inl (x.coeff 0) + inr (x.coeff 1) := by
  conv_lhs => rw [sec3s_polynomial_split x]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    DualNumber.eps_pow_two, mul_zero, zero_add, TrivSqZeroExt.algebraMap_eq_inl]
  ext <;> simp

-- Newton's recurrence detects λ-stability after evaluation in the torsion-free quotient.
private theorem sec3s_lambda_kernel (V : Presentation (Polynomial S) S)
    (hX : V.lambda.IsLine Polynomial.X) :
    V.lambda.IsLambdaIdeal (RingHom.ker (Polynomial.aeval epsS).toRingHom) := by
  let f : Polynomial S →ₐ[S] DA := Polynomial.aeval epsS
  apply V.lambda.isLambdaIdeal_iff.mpr
  intro n hn x hx
  have hz : f x = 0 := RingHom.mem_ker.mp hx
  rw [show f x = inl (x.coeff 0) + inr (x.coeff 1) from sec3s_aeval x] at hz
  have h0 := congrArg (fst (M := S)) hz
  have h1 := congrArg (snd (R := S)) hz
  simp only [fst_add, fst_inl, fst_inr, add_zero, fst_zero] at h0
  simp only [snd_add, snd_inl, snd_inr, zero_add, snd_zero] at h1
  obtain ⟨b, rfl⟩ : ∃ b, x = b * Polynomial.X ^ 2 := by
    refine ⟨x.divX.divX, ?_⟩
    conv_lhs => rw [sec3s_polynomial_split x]
    rw [h0, h1, map_zero, zero_mul, add_zero, add_zero]
  let x : Polynomial S := b * Polynomial.X ^ 2
  have had (k : ℕ) (hk : k ≠ 0) : f (V.lambda.adams k x) = 0 := by
    have hp : V.lambda.adams k (Polynomial.X ^ 2) =
        V.lambda.adams k Polynomial.X ^ 2 := by
      simpa only [PreLambdaStructure.IsSpecial.coe_adamsRingHom] using
        map_pow (V.special.adamsRingHom hk) Polynomial.X 2
    have hv : f Polynomial.X = epsS := Polynomial.aeval_X _
    dsimp only [x]
    rw [V.special.adams_mul, hp, hX.adams_eq_pow hk, map_mul, map_pow, map_pow, hv,
      ← pow_mul, pow_eq_zero_of_le (by omega : 2 ≤ k * 2)
        (DualNumber.eps_pow_two (R := S)), mul_zero]
  apply RingHom.mem_ker.mpr
  have hnew := congrArg f (V.lambda.adams_eq_sum n x)
  simp only [had n hn, map_add, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
    at hnew
  have hz : (∑ i ∈ Finset.Ico 1 n, (-1 : DA) ^ (i + 1) * f (V.lambda.lambda i x) *
      f (V.lambda.adams (n - i) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := (Finset.mem_Ico.mp hi).2
    rw [had (n - i) (by omega), mul_zero]
  rw [hz, zero_add, mul_assoc] at hnew
  have hc := ((isUnit_one (M := DA)).neg.pow (n + 1)).mul_right_inj.mp
    (hnew.symm.trans (mul_zero _).symm)
  have hn' : (n : S) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfst := congrArg (fst (M := S)) hc
  have hsnd := congrArg (snd (R := S)) hc
  simp only [fst_mul, fst_natCast, fst_zero] at hfst
  simp only [DualNumber.snd_mul, fst_natCast, snd_natCast, zero_mul, add_zero, snd_zero] at hsnd
  exact TrivSqZeroExt.ext ((mul_eq_zero.mp hfst).resolve_left hn')
    ((mul_eq_zero.mp hsnd).resolve_left hn')

private theorem sec3s_augmentation_kernel :
    Ideal.span {epsS} = RingHom.ker (fstHom S S S).toRingHom := by
  apply le_antisymm
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr rfl))
  · intro a ha
    have hfst : a.fst = 0 := RingHom.mem_ker.mp ha
    refine Ideal.mem_span_singleton'.mpr ⟨inl a.snd, ?_⟩
    ext
    · simp only [fst_mul, fst_inl, DualNumber.fst_eps, mul_zero, hfst]
    · simp only [DualNumber.snd_mul, fst_inl, snd_inl, DualNumber.fst_eps,
        DualNumber.snd_eps, mul_one, mul_zero, add_zero]

private theorem sec3s_dual_presentation :
    ∃ U : Presentation DA S, U.arity = 1 ∧
      (∀ i, U.equation i = epsS) ∧ U.ε = fstHom S S S ∧ U.lambda.IsLine epsS := by
  obtain ⟨V, _, hX, _, _, _⟩ := Presentation.nonLambdaKernel_witness
  let f : Polynomial S →ₐ[S] DA := Polynomial.aeval epsS
  have honto : Function.Surjective f := by
    intro a
    refine ⟨Polynomial.C a.fst + Polynomial.C a.snd * Polynomial.X, ?_⟩
    simp only [f, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      TrivSqZeroExt.algebraMap_eq_inl]
    apply TrivSqZeroExt.ext <;> simp
  let I := RingHom.ker f.toRingHom
  let e : (Polynomial S ⧸ I) ≃ₐ[S] DA := Ideal.quotientKerAlgEquivOfSurjective honto
  have hf (x : Polynomial S) : e (Ideal.Quotient.mk I x) = f x :=
    Ideal.quotientKerAlgEquivOfSurjective_mk honto x
  have hs : V.lambda.IsLambdaIdeal I := sec3s_lambda_kernel V hX
  let Λ := V.lambda.quotient I hs
  let L : PreLambdaStructure DA := {
    lambda := fun n a ↦ e (Λ.lambda n (e.symm a))
    lambda_zero := fun a ↦ by rw [Λ.lambda_zero, map_one]
    lambda_one := fun a ↦ by rw [Λ.lambda_one, e.apply_symm_apply]
    lambda_add := fun n a b ↦ by simp only [map_add, Λ.lambda_add, map_sum, map_mul] }
  let g : PreLambdaHom Λ L :=
    ⟨e.toRingEquiv.toRingHom, fun n a ↦ by
      show e (Λ.lambda n a) = e (Λ.lambda n (e.symm (e a)))
      rw [e.symm_apply_apply]⟩
  let p := g.comp (V.lambda.quotientMk I hs)
  have hp (x : Polynomial S) : p x = f x := by
    simp only [p, PreLambdaHom.comp_apply]
    have hmk := congrFun (V.lambda.coe_quotientMk I hs) x
    rw [hmk]
    exact hf x
  have hq : p (algebraMap S (Polynomial S) Polynomial.X) = algebraMap S DA Polynomial.X :=
    (hp _).trans (f.commutes _)
  have hv : p Polynomial.X = epsS := (hp _).trans (Polynomial.aeval_X _)
  let U : Presentation DA S :=
    { lambda := L
      special := (V.special.quotient hs).of_surjective g e.surjective
      adams_q := fun n hn ↦ by rw [← hq, ← p.map_adams, V.adams_q n hn, map_pow]
      flat := inferInstanceAs (Module.Flat S (S × S))
      finiteType := Algebra.FiniteType.of_surjective f honto
      smooth := inferInstance
      ε := fstHom S S S
      onto := fun a ↦ ⟨inl a, rfl⟩
      arity := 1
      equation := fun _ ↦ epsS
      generates := by rw [Set.range_const, sec3s_augmentation_kernel] }
  exact ⟨U, rfl, fun _ ↦ rfl, rfl, hv ▸ p.map_isLine hX⟩
end

section
open Crystalline DividedPowers

local notation "K" => ZMod 2
local notation "B" => DividedPowerAlgebra K (Unit →₀ K)
local notation "u" => dividedPowerPolynomialVariable K ()
local notation "PD" => (dividedPowerPolynomialDividedPowerRing (botDPRing K) Unit)
local notation "idx" => (Finsupp.single () : ℕ → Unit →₀ ℕ)

private theorem sec3s_char_two : (2 : B) = 0 := by
  exact (map_ofNat (algebraMap K B) 2).symm.trans
    ((congrArg (algebraMap K B) (ZMod.natCast_self 2)).trans (map_zero _))

private theorem sec3s_variable_sq : u * u = 0 := by
  rw [dividedPowerPolynomialVariable, DividedPowerAlgebra.dp_mul, nsmul_eq_mul]
  have hchoose : (Nat.choose (1 + 1) 1 : B) = 2 := by rfl
  rw [hchoose, sec3s_char_two, zero_mul]

private theorem sec3s_pd_coefficient (n : ℕ) :
    (dividedPowerPolynomialMonomialBasis K Unit).repr
      (dividedPowerPolynomialVariableMonomial K () n) (idx 2) =
      if idx n = idx 2 then 1 else 0 := by
  have hmono : dividedPowerPolynomialMonomialBasis K Unit (idx n) =
      dividedPowerPolynomialVariableMonomial K () n := by
    rw [dividedPowerPolynomialMonomialBasis_apply, dividedPowerPolynomialMonomial,
      Finsupp.prod_single_index (by exact DividedPowerAlgebra.dp_zero)]
    rfl
  rw [← hmono, Module.Basis.repr_self, Finsupp.single_apply]

private def sec3s_pd_eval : DA →ₐ[ℤ] B :=
  DualNumber.lift ⟨(Polynomial.aeval (1 : B), u), sec3s_variable_sq,
    fun _ ↦ Commute.all _ _⟩

private theorem sec3s_pd_eval_coeff (a : DA) :
    (dividedPowerPolynomialMonomialBasis K Unit).repr (sec3s_pd_eval a) (idx 2) = 0 := by
  let e : S →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) 1
  have hf (p : S) : Polynomial.aeval (1 : B) p = algebraMap K B (e p) := by
    exact DFunLike.congr_fun (f := Polynomial.aeval (1 : B))
      (g := ((algebraMap K B).comp e).toIntAlgHom)
      (Polynomial.algHom_ext (by
        rw [Polynomial.aeval_X]
        show (1 : B) = algebraMap K B (Polynomial.eval₂RingHom (Int.castRingHom K) 1 Polynomial.X)
        have he : Polynomial.eval₂RingHom (Int.castRingHom K) 1 Polynomial.X = 1 :=
          Polynomial.eval₂_X _ _
        rw [he, map_one])) p
  have heval : sec3s_pd_eval a =
      Polynomial.aeval (1 : B) a.fst + Polynomial.aeval (1 : B) a.snd * u :=
    DualNumber.lift_apply_apply _ a
  rw [heval, hf, hf, ← Algebra.smul_def,
    Algebra.algebraMap_eq_smul_one, map_add, map_smul, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply]
  have h1 := sec3s_pd_coefficient 0
  rw [dividedPowerPolynomialVariableMonomial, DividedPowerAlgebra.dp_zero] at h1
  rw [h1, show u = dividedPowerPolynomialVariableMonomial K () 1 from rfl,
    sec3s_pd_coefficient 1]
  have hne (n : ℕ) (hn : n ≠ 2) : idx n ≠ idx 2 := fun he ↦
    hn (by simpa only [Finsupp.single_eq_same] using congrArg (fun a : Unit →₀ ℕ ↦ a ()) he)
  simp only [ite_eq_right (hne 0 (by decide)), ite_eq_right (hne 1 (by decide)), smul_zero, add_zero]

private theorem sec3s_classical_map (U : Presentation DA S)
    (hker : RingHom.ker U.ε.toRingHom = Ideal.span {epsS}) :
    ∃ w : DividedPowers.DPMorphism U.classicalEnvelope.object.dividedPowers (PD).dividedPowers,
      ∀ x : DA, w.toRingHom (U.classicalEnvelope.algebraMap.toRingHom
        (Ideal.Quotient.mk (hIdeal DA) x)) = sec3s_pd_eval x := by
  let E := U.classicalEnvelope
  let C := PD
  let J := (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal DA))
  have hev : sec3s_pd_eval epsS = u := DualNumber.lift_apply_eps _
  have hh : hIdeal DA ≤ RingHom.ker sec3s_pd_eval.toRingHom := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    show sec3s_pd_eval (inl h) = 0
    rw [sec3s_pd_eval, DualNumber.lift_apply_inl, h, map_sub, map_one, Polynomial.aeval_X,
      sub_self]
  let f := Ideal.Quotient.lift (hIdeal DA) sec3s_pd_eval.toRingHom
    (fun _ hx ↦ RingHom.mem_ker.mp (hh hx))
  have hfm (x : DA) : f (Ideal.Quotient.mk (hIdeal DA) x) = sec3s_pd_eval x :=
    Ideal.Quotient.lift_mk _ _ _
  have hf : J.map f ≤ C.ideal := by
    have hJ : J.map f = Ideal.span {u} := by
      dsimp only [J]
      rw [hker, Ideal.map_map, Ideal.map_span, Set.image_singleton, RingHom.comp_apply, hfm, hev]
    intro z hz
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (variable_mem_polynomialIdeal (botDPRing K) ()))) (hJ ▸ hz)
  let t : IdealPair.Hom J C.ideal := IdealPair.Hom.ofRingHom f hf
  let a : DividedPowers.DPMorphism (botDPRing (DA ⧸ hIdeal DA)).dividedPowers C.dividedPowers :=
    DividedPowers.DPMorphism.mk' (f := f) (by
      apply DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
      · exact fun x hx ↦ (Set.notMem_empty x hx).elim
      · intro n x hx
        exact (Set.notMem_empty x hx).elim)
  obtain ⟨w, ht⟩ := (E.homEquiv C a).surjective ⟨t, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  have hw := E.homEquiv_apply C a w
  rw [ht] at hw
  have hwcomp : w.val.toRingHom.comp E.algebraMap.toRingHom = f :=
    congrArg IdealPair.Hom.toRingHom hw.symm
  exact ⟨w.val, fun x ↦
    (RingHom.congr_fun hwcomp (Ideal.Quotient.mk (hIdeal DA) x)).trans (hfm x)⟩

private theorem sec3s_classical (U : Presentation DA S) (hker : RingHom.ker U.ε.toRingHom =
    Ideal.span {epsS}) :
    let E := U.classicalEnvelope
    let F := pdSystem E.object.dividedPowers
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal DA))
    F.of (E.object.dividedPowers.dpow 2 (red epsS)) ∉ Set.range (F.of.comp red) := by
  dsimp only
  let E := U.classicalEnvelope
  let F := pdSystem E.object.dividedPowers
  let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal DA))
  obtain ⟨w, hw⟩ := sec3s_classical_map U hker
  have hred (x : DA) : w.toRingHom (red x) = sec3s_pd_eval x := hw x
  have hev : sec3s_pd_eval epsS = u := DualNumber.lift_apply_eps _
  have hv0 : epsS ∈ RingHom.ker U.ε.toRingHom := by
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton epsS)
  have hv : red epsS ∈ E.object.ideal :=
    E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hv0))
  have hw2 : w.toRingHom (E.object.dividedPowers.dpow 2 (red epsS)) =
      dividedPowerPolynomialVariableMonomial K () 2 := by
    rw [w.isDPMorphism.map_dpow hv, hred, hev]
    exact dividedPowerPolynomialDividedPowers_dpow_variable (botDPRing K) Unit () 2
  -- The second factorial ideal maps to zero over the field of two elements.
  have hlevel : F.level 2 ≤ RingHom.ker w.toRingHom := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [RingHom.mem_ker, smul_eq_mul, map_mul, map_natCast]
    exact mul_eq_zero_of_left (show (2 : B) = 0 from sec3s_char_two) _
  let p := Ideal.Quotient.lift (F.level 2) w.toRingHom
    (fun _ hx ↦ RingHom.mem_ker.mp (hlevel hx))
  rintro ⟨x, hx⟩
  have hx2 := congrArg (fun z : F.limit ↦ p (z.val 2)) hx
  have hxy : sec3s_pd_eval x = dividedPowerPolynomialVariableMonomial K () 2 :=
    (hred x).symm.trans (hx2.trans hw2)
  have heq := congrArg (fun z : B ↦ (dividedPowerPolynomialMonomialBasis K Unit).repr z (idx 2)) hxy
  rw [sec3s_pd_eval_coeff, sec3s_pd_coefficient, ite_eq_left rfl] at heq
  exact zero_ne_one heq

end

/-- Paper: Complete Example A.3.3.26, p. 484. For the square-zero rank-one equation its higher
corrected powers vanish. The second ordinary divided power survives factorial completion
and is independent of the image of the ambient dual numbers. -/
theorem nonregular_equation :
    let A := DualNumber S
    let v : A := DualNumber.eps
    let loc := algebraMap A (Localization (scalarDenoms A))
    ∃ U : Presentation A S, List.ofFn U.equation = [v] ∧ (∀ a, U.ε a = a.fst) ∧
      U.lambda.IsLine v ∧ ¬ U.RegularEquations ∧ (∀ n, U.power (n+2) (loc v) = 0) ∧
      (∀ n, U.tail (n+2) = ⊥) ∧
      let E := U.classicalEnvelope
      let F := pdSystem E.object.dividedPowers
      let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
      F.of (E.object.dividedPowers.dpow 2 (red v)) ∉ Set.range (F.of.comp red) := by
  dsimp only
  obtain ⟨U, hU, heq, hε, hline⟩ := sec3s_dual_presentation
  have hker : RingHom.ker U.ε.toRingHom = Ideal.span {epsS} := by
    rw [hε, sec3s_augmentation_kernel]
  have hlist : List.ofFn U.equation = [epsS] := by
    rw [show U.equation = (fun _ ↦ epsS) from funext heq, List.ofFn_const, hU, List.replicate_one]
  have hpow (n : ℕ) : U.power (n+2) (algebraMap DA (Localization (scalarDenoms DA)) epsS) = 0 := by
    have h := U.power_sub_lines 0 epsS U.lambda.isLine_zero hline (n + 2)
    simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_range, ← map_pow,
      pow_eq_zero_of_le (by omega : 2 ≤ n+2) (DualNumber.eps_pow_two (R := S)), map_zero] at h
    exact ((factorial_unit DA _).mul_right_inj).mp (h.trans (mul_zero _).symm)
  refine ⟨U, hlist, fun a ↦ by rw [hε]; rfl, hline, ?_, hpow, ?_, sec3s_classical U hker⟩
  · rw [Presentation.RegularEquations, hlist, RingTheory.Sequence.isRegular_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    rintro ⟨hreg, _⟩
    have hzero : epsS = 0 := hreg (by simp only [smul_eq_mul, DualNumber.eps_mul_eps, mul_zero])
    exact one_ne_zero (by simpa only [DualNumber.snd_eps, snd_zero] using congrArg snd hzero)
  · intro n
    rw [Presentation.tail, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    apply (Submodule.mem_bot DA).mpr
    apply Subtype.ext
    show U.mixed ν = 0
    rw [Presentation.mixed]
    have hone (r : ℕ) (hr : r = 1) (μ : Fin r → ℕ) :
        n + 2 ≤ ∑ i, μ i → ∃ i, n + 2 ≤ μ i := by
      subst r
      rw [Fin.sum_univ_one]
      exact fun hμ ↦ ⟨0, hμ⟩
    obtain ⟨i, hi⟩ := hone _ hU ν hν
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [heq, ← Nat.sub_add_cancel (show 2 ≤ ν i by omega)]
    exact hpow (ν i - 2)

end nonregularEquation

section w355_3_graphHelpers
/-! The factor inclusion for a presentation obtained by adjoining equations.
The determinant and completion arguments specialize the inclusion proof in
OrderedFamilies to an injection of the source equation list. -/

private theorem w355_3_det_zero {r m : ℕ} (I u : Fin r → Fin m) (i : Fin r) (hi : ∀ j, I i ≠ u j) :
    (Matrix.of fun a b : Fin r ↦ if I a = u b then (1 : S) else 0).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
    simp only [Matrix.of_apply, hi j, ↓reduceIte]

private theorem w355_3_mul {r m l : ℕ} (K : Fin r → Fin l) (w : Fin m → Fin l) (I : Fin r ↪o Fin m)
    (u : Fin r → Fin m) (hu : ∀ j, u j ∈ Set.range I) :
    (Matrix.of fun a b : Fin r ↦ if K a = w (I b) then (1 : S) else 0) *
      (Matrix.of fun a b : Fin r ↦ if I a = u b then (1 : S) else 0) =
    Matrix.of fun a b : Fin r ↦ if K a = w (u b) then (1 : S) else 0 := by
  ext a b
  obtain ⟨c, hc⟩ := hu b
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp only [Matrix.of_apply, hc, ↓reduceIte, mul_one]
  · intro d _ hd
    simp only [Matrix.of_apply, ← hc, I.injective.eq_iff, hd, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

private theorem w355_3_exists_range {r m : ℕ} (u : Fin r → Fin m) (hu : Function.Injective u) :
    ∃ I0 : Fin r ↪o Fin m, (∀ j, u j ∈ Set.range I0) ∧
      ∀ I : Fin r ↪o Fin m, I ≠ I0 → ∃ i, ∀ j, I i ≠ u j := by
  have hc : (Finset.univ.image u).card = r := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  refine ⟨(Finset.univ.image u).orderEmbOfFin hc, fun j ↦ ?_, fun I hI ↦ ?_⟩
  · rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_univ j))
  · by_contra h
    push Not at h
    refine hI (Finset.orderEmbOfFin_unique' hc fun x ↦ ?_)
    obtain ⟨j, hj⟩ := h x
    rw [hj]
    exact Finset.mem_image_of_mem u (Finset.mem_univ j)

private theorem w355_3_rename_mem {a b : ℕ} (v : Fin a → Fin b) {x : P[a]}
    (hx : x ∈ scalarDenoms P[a]) : MvPolynomial.rename (R := S) v x ∈ scalarDenoms P[b] := by
  have hle : scalarDenoms P[a] ≤ (scalarDenoms P[b]).comap (MvPolynomial.rename (R := S) v).toMonoidHom := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show MvPolynomial.rename (R := S) v (algebraMap S P[a] (Masullo.ADII.qInt (k + 1))) ∈ scalarDenoms P[b]
    rw [(MvPolynomial.rename (R := S) v).commutes]
    exact Submonoid.subset_closure ⟨k, rfl⟩
  exact hle hx

private theorem w355_3_val_eq_zero_of_le {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (x : T.data.completedModule) {n k : ℕ} (hnk : n ≤ k)
    (hx : x.val k = 0) : x.val n = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    have hc : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ k))
        (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k := x.2 k
    exact ih (by rw [← hc, hx, map_zero])

section w355_3_Wedge
variable {r n : ℕ}

private def w355_3_wedgeDet (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem w355_3_wedgeDet_eq_zero {I K : Fin r → Fin n} (t : Fin r) (ht : ∀ s, I s ≠ K t) :
    w355_3_wedgeDet I K = 0 := by
  rw [w355_3_wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]
end w355_3_Wedge


section w355_3_Pullback

private theorem w355_3_mem_range_succAbove_iff {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1))
    (x : Fin n) : x ∈ Set.range J ↔ x = J i ∨ x ∈ Set.range (i.succAboveOrderEmb.trans J) := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = i
    · exact Or.inl (congrArg J ha)
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      exact Or.inr ⟨b, rfl⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩

private theorem w355_3_not_mem_range_succAbove {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1)) :
    J i ∉ Set.range (i.succAboveOrderEmb.trans J) := by
  rintro ⟨a, ha⟩
  exact Fin.succAbove_ne i a (J.injective ha)

private theorem w355_3_sum_insert_remove {M : Type*} [AddCommMonoid M] {r n : ℕ} (t : Fin n)
    (G : (Fin r ↪o Fin n) → M) :
    ∑ J : Fin (r+1) ↪o Fin n, ∑ i, (if J i = t then G (i.succAboveOrderEmb.trans J) else 0) =
      ∑ K : Fin r ↪o Fin n, (if t ∉ Set.range K then G K else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨J, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    rw [← hp]
    exact w355_3_not_mem_range_succAbove J i
  · rintro ⟨J₁, i₁⟩ h₁ ⟨J₂, i₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at h₁ h₂
    simp only at heq
    have hJ : J₁ = J₂ := by
      rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      rw [w355_3_mem_range_succAbove_iff J₁ i₁, w355_3_mem_range_succAbove_iff J₂ i₂, h₁, h₂, heq]
    subst hJ
    exact Prod.ext rfl (J₁.injective (h₁.trans h₂.symm))
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    have htK : t ∉ Finset.univ.image K := fun h ↦ hK (by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
      exact ⟨a, ha⟩)
    let s := Finset.cons t (Finset.univ.image K) htK
    have hs : s.card = r + 1 := by
      rw [Finset.card_cons, Finset.card_image_of_injective _ K.injective, Finset.card_univ,
        Fintype.card_fin]
    let i := (s.orderIsoOfFin hs).symm ⟨t, Finset.mem_cons_self _ _⟩
    have hi : s.orderEmbOfFin hs i = t := by
      simp only [i, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨(s.orderEmbOfFin hs, i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact hi
    · rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      have h1 := w355_3_mem_range_succAbove_iff (s.orderEmbOfFin hs) i x
      rw [Finset.range_orderEmbOfFin, hi] at h1
      have h2 := w355_3_not_mem_range_succAbove (s.orderEmbOfFin hs) i
      rw [hi] at h2
      simp only [s, Finset.coe_cons, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff] at h1
      by_cases hx : x = t
      · subst hx
        exact iff_of_false h2 hK
      · simpa only [hx, false_or] using h1.symm

private theorem w355_3_wedgeDet_succ_column {r n : ℕ} (I : Fin (r+1) ↪o Fin n) (K : Fin (r+1) → Fin n)
    (i : Fin (r+1)) :
    w355_3_wedgeDet I K = ∑ j : Fin (r+1), (-1 : S) ^ (j + i : ℕ) * (if I j = K i then 1 else 0) *
      w355_3_wedgeDet (j.succAboveOrderEmb.trans I) (K ∘ i.succAbove) := by
  rw [w355_3_wedgeDet, Matrix.det_succ_column _ i]
  rfl

private theorem w355_3_sign_cancel (i j : ℕ) : (-1 : S) ^ (j + i) * (-1) ^ i = (-1) ^ j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem w355_3_pullback_comm_core {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] {nT nU r : ℕ} (v : Fin nT ↪ Fin nU) (E : Fin nU → M →ₗ[S] N)
    (hE : ∀ u, u ∉ Set.range v → E u = 0) (y : (Fin r ↪o Fin nT) → M)
    (I' : Fin (r+1) ↪o Fin nU) :
    ∑ j : Fin (r+1), (-1 : S) ^ (j : ℕ) •
        ∑ K : Fin r ↪o Fin nT, w355_3_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K) =
      ∑ J' : Fin (r+1) ↪o Fin nT, w355_3_wedgeDet I' (v ∘ J') •
        ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
  have hR : ∀ J' : Fin (r+1) ↪o Fin nT, w355_3_wedgeDet I' (v ∘ J') •
      ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
      ∑ j : Fin (r+1), ∑ i : Fin (r+1), ((-1 : S) ^ (j : ℕ) *
        ((if I' j = v (J' i) then 1 else 0) *
          w355_3_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')))) •
        E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
    intro J'
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [w355_3_wedgeDet_succ_column I' _ i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (v ∘ J') ∘ i.succAbove = v ∘ (i.succAboveOrderEmb.trans J') := rfl
    have hs (a b : S) : (-1) ^ (j + i : ℕ) * a * b * (-1) ^ (i : ℕ) = (-1) ^ (j : ℕ) * (a * b) := by
      rw [← w355_3_sign_cancel i j]
      ring
    rw [hc, Function.comp_apply, smul_smul, hs]
  rw [Finset.sum_congr rfl fun J' _ ↦ hR J', Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_smul, ← Finset.smul_sum]
  congr 1
  have hIu : ∀ s, (j.succAboveOrderEmb.trans I') s ≠ I' j := fun s hs ↦
    Fin.succAbove_ne j s (I'.injective hs)
  by_cases hu : I' j ∈ Set.range v
  · obtain ⟨t, ht⟩ := hu
    have hterm : ∀ (J' : Fin (r+1) ↪o Fin nT) (i : Fin (r+1)),
        (if I' j = v (J' i) then (1 : S) else 0) •
          w355_3_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
        if J' i = t then w355_3_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (I' j) (y (i.succAboveOrderEmb.trans J')) else 0 := by
      intro J' i
      by_cases hJ : J' i = t
      · rw [ite_eq_left hJ, ← ht, hJ, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right hJ, ← ht, ite_eq_right (fun h ↦ hJ (v.injective h).symm), zero_smul]
    simp only [hterm]
    rw [w355_3_sum_insert_remove t (fun K ↦ w355_3_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : t ∈ Set.range K
    · obtain ⟨a, ha⟩ := hK
      rw [ite_eq_right (fun h ↦ h ⟨a, ha⟩), w355_3_wedgeDet_eq_zero a (fun s hs ↦ hIu s (by
        rw [hs, Function.comp_apply, ha, ht])), zero_smul]
    · rw [ite_eq_left hK]
  · have hE0 := hE _ hu
    rw [hE0]
    simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun J' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (fun h ↦ hu ⟨_, h.symm⟩), zero_smul]

end w355_3_Pullback

section w355_3_Jackson
open Masullo.ADII (qInt)

private theorem w355_3_jackson_monomial {e : ℕ} (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    ADII.jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a :=
  Finsupp.lsum_single S (fun d : Fin e →₀ ℕ ↦
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem w355_3_mapDomain_tsub_single {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a)
    (m : Fin a →₀ ℕ) :
    m.mapDomain v - Finsupp.single (v t) 1 = (m - Finsupp.single t 1).mapDomain v := by
  ext x
  by_cases hx : x ∈ Set.range v
  · obtain ⟨s, rfl⟩ := hx
    rw [Finsupp.tsub_apply, Finsupp.mapDomain_apply_of_injective v.injective, Finsupp.mapDomain_apply_of_injective v.injective,
      Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [v.injective.eq_iff]
  · rw [Finsupp.tsub_apply, Finsupp.mapDomain_of_notMem_range _ _ hx,
      Finsupp.mapDomain_of_notMem_range _ _ hx, zero_tsub]

private theorem w355_3_jackson_rename {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a) (p : P[a]) :
    ADII.jacksonPolynomial (v t) (MvPolynomial.rename v p) =
      MvPolynomial.rename v (ADII.jacksonPolynomial t p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, w355_3_jackson_monomial, w355_3_jackson_monomial, map_smul,
      MvPolynomial.rename_monomial, Finsupp.mapDomain_apply_of_injective v.injective, w355_3_mapDomain_tsub_single]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

private theorem w355_3_jackson_rename_eq_zero {a b : ℕ} (v : Fin a ↪ Fin b) (u : Fin b)
    (hu : u ∉ Set.range v) (p : P[a]) :
    ADII.jacksonPolynomial u (MvPolynomial.rename v p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, w355_3_jackson_monomial, Finsupp.mapDomain_of_notMem_range _ _ hu,
      ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

private theorem w355_3_jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (b : ℕ) (y : (Fin b ↪o Fin k) → A) (I : Fin (b+1) ↪o Fin k) :
    ADII.jacksonDifferential D b y I =
      ∑ j : Fin (b+1), (-1 : S) ^ (j : ℕ) • D (I j) (y (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S]
  push_cast
  rfl
end w355_3_Jackson

section w355_3_Lambda
open MvPolynomial TauCeti


private theorem w355_3_map_lambda_of_adams {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [CharZero B] {L : PreLambdaStructure A} {M : PreLambdaStructure B}
    (f : A →+* B) (h : ∀ n, n ≠ 0 → ∀ x, f (L.adams n x) = M.adams n (f x))
    (n : ℕ) (x : A) : f (L.lambda n x) = M.lambda n (f x) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain rfl | hn := eq_or_ne n 0
    · rw [L.lambda_zero, M.lambda_zero, map_one]
    have he := h n hn x
    rw [L.adams_eq_sum, M.adams_eq_sum, map_add, map_sum, map_mul, map_mul, map_pow,
      map_neg, map_one, map_natCast] at he
    have hs :
        ∑ i ∈ Finset.Ico 1 n, f ((-1) ^ (i + 1) * L.lambda i x * L.adams (n - i) x) =
          ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * M.lambda i (f x) * M.adams (n - i) (f x) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := (Finset.mem_Ico.mp hi).2
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ih i hin, h _ (Nat.sub_ne_zero_of_lt hin)]
    rw [hs, add_right_inj] at he
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr hn)) he

private theorem w355_3_rename_lambda {R₁ R₂ : Type*} [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (T : PolynomialPresentation R₁)
    (W : PolynomialPresentation R₂) (v : Fin T.vars → Fin W.vars) (n : ℕ) (x : P[T.vars]) :
    rename v (T.data.lambda.lambda n x) = W.data.lambda.lambda n (rename v x) := by
  apply w355_3_map_lambda_of_adams (rename v).toRingHom _ n x
  intro k hk x
  let φ := (rename v (R := S)).toRingHom
  let ψ₁ := T.data.special.adamsRingHom hk
  let ψ₂ := W.data.special.adamsRingHom hk
  have hcomp : φ.comp ψ₁ = ψ₂.comp φ := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro z
        change φ (ψ₁ (z : P[T.vars])) = ψ₂ (φ (z : P[T.vars]))
        simp only [map_intCast]
      · simp only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
          W.data.special.coe_adamsRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          ← MvPolynomial.algebraMap_eq, T.data.adams_q k hk, W.data.adams_q k hk, map_pow,
          AlgHom.commutes]
    · intro i
      simp only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
        W.data.special.coe_adamsRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        (T.toric i).adams_eq_pow hk, rename_X, map_pow, (W.toric (v i)).adams_eq_pow hk]
  simpa only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
    W.data.special.coe_adamsRingHom] using RingHom.congr_fun hcomp x


end w355_3_Lambda

section w355_3_Envelope
variable {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (v : Fin T.vars → Fin U.vars)
local notation "LT" => Localization (scalarDenoms P[T.vars])
local notation "LU" => Localization (scalarDenoms P[U.vars])
local notation "ιT" => algebraMap P[T.vars] LT
local notation "ιU" => algebraMap P[U.vars] LU

/-- Renaming of variables on the localized polynomial rings. -/
private def w355_3_loc : LT →+* LU :=
  IsLocalization.map (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars]) LU
    (MvPolynomial.rename v (R := S)).toRingHom (fun _ hx ↦ w355_3_rename_mem v hx)

private theorem w355_3_loc_alg (p : P[T.vars]) :
    w355_3_loc T U v (ιT p) = ιU (MvPolynomial.rename v p) :=
  IsLocalization.map_eq (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars])
    (fun _ hx ↦ w355_3_rename_mem v hx) p

private theorem w355_3_loc_mk (p : P[T.vars]) (s : scalarDenoms P[T.vars]) :
    w355_3_loc T U v (IsLocalization.mk' LT p s) =
      IsLocalization.mk' LU (MvPolynomial.rename v p)
        (⟨_, w355_3_rename_mem v s.property⟩ : scalarDenoms P[U.vars]) :=
  IsLocalization.map_mk' (M := scalarDenoms P[T.vars]) (T := scalarDenoms P[U.vars])
    (fun _ hx ↦ w355_3_rename_mem v hx) p s

private theorem w355_3_rename_algebraMap (c : S) :
    MvPolynomial.rename v (algebraMap S P[T.vars] c) = algebraMap S P[U.vars] c :=
  (MvPolynomial.rename v (R := S)).commutes c

private theorem w355_3_qInt_unit {n : ℕ} (hn : 0 < n) :
    IsUnit (ιU (algebraMap S P[U.vars] (Masullo.ADII.qInt n))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact IsLocalization.map_units (M := scalarDenoms P[U.vars]) LU
    ⟨_, Submonoid.subset_closure ⟨k, rfl⟩⟩

private theorem w355_3_loc_power (x : P[T.vars]) (hx : x ∈ RingHom.ker T.data.ε.toRingHom)
    (hx' : MvPolynomial.rename v x ∈ RingHom.ker U.data.ε.toRingHom) (n : ℕ) :
    w355_3_loc T U v (T.data.power n (ιT x)) =
      U.data.power n (ιU (MvPolynomial.rename v x)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [T.data.power_zero, U.data.power_zero, map_one]
    refine (w355_3_qInt_unit U hn).mul_left_cancel ?_
    have e := congrArg (w355_3_loc T U v) (T.data.power_rec x hx hn)
    rw [map_mul, w355_3_loc_alg, w355_3_rename_algebraMap, map_sum] at e
    rw [e, U.data.power_rec _ hx' hn]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [map_mul, w355_3_loc_alg, ih (n - j) (by omega), map_mul (MvPolynomial.rename v), map_pow,
      w355_3_rename_algebraMap, w355_3_rename_lambda T U v]

private def w355_3_EquationEmbedding : Prop :=
  ∃ e : Fin T.data.arity ↪ Fin U.data.arity,
    ∀ i, U.data.equation (e i) = MvPolynomial.rename v (T.data.equation i)

variable {T U v}

private theorem w355_3_appended (L : List P[U.vars])
    (hL : List.ofFn U.data.equation =
      (List.ofFn T.data.equation).map (MvPolynomial.rename v) ++ L) :
    w355_3_EquationEmbedding T U v := by
  have hlen : U.data.arity = T.data.arity + L.length := by
    simpa only [List.length_ofFn, List.length_append, List.length_map] using
      congrArg List.length hL
  let e : Fin T.data.arity ↪ Fin U.data.arity :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j hij ↦ Fin.ext (congrArg (fun k : Fin U.data.arity ↦ k.val) hij)⟩
  refine ⟨e, fun i ↦ ?_⟩
  have hi : i.val < (List.ofFn U.data.equation).length := by
    rw [List.length_ofFn]
    omega
  have hi' : i.val < ((List.ofFn T.data.equation).map (MvPolynomial.rename v)).length := by
    simpa only [List.length_ofFn, List.length_map] using i.isLt
  have he := congrArg (fun L : List P[U.vars] ↦ L[i.val]?) hL
  rw [List.getElem?_eq_getElem hi, List.getElem?_append_left hi',
    List.getElem?_eq_getElem hi', List.getElem_map, List.getElem_ofFn,
    List.getElem_ofFn, Option.some.injEq] at he
  exact he

private theorem w355_3_loc_mixed (H : w355_3_EquationEmbedding T U v) (ν : Fin T.data.arity → ℕ) :
    w355_3_loc T U v (T.data.mixed ν) ∈
      (U.data.tail (∑ i, ν i)).map U.data.mixedSpan.subtype := by
  obtain ⟨e, he⟩ := H
  let μ := Function.extend e ν (fun _ ↦ 0)
  have hμ (i : Fin T.data.arity) : μ (e i) = ν i :=
    e.injective.extend_apply ν _ i
  have hzero (j : Fin U.data.arity) (hj : j ∉ Finset.univ.map e) : μ j = 0 :=
    Function.extend_apply' ν _ j (fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩))
  have hw : ∑ i, ν i ≤ ∑ j, μ j := by
    calc
      ∑ i, ν i = ∑ j ∈ Finset.univ.map e, μ j := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun i _ ↦ (hμ i).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine ⟨U.data.generator μ, Submodule.subset_span ⟨μ, hw, rfl⟩, ?_⟩
  change U.data.mixed μ = w355_3_loc T U v (T.data.mixed ν)
  rw [Presentation.mixed, Presentation.mixed, map_prod]
  calc
    ∏ j, U.data.power (μ j) (ιU (U.data.equation j)) =
        ∏ j ∈ Finset.univ.map e, U.data.power (μ j) (ιU (U.data.equation j)) :=
      (Finset.prod_subset (Finset.subset_univ _) (fun j _ hj ↦ by
        rw [hzero j hj, U.data.power_zero])).symm
    _ = _ := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hμ, he]
      refine (w355_3_loc_power T U v _ (T.data.generates ▸ Ideal.subset_span ⟨i, rfl⟩) ?_ _).symm
      rw [← he]
      exact U.data.generates ▸ Ideal.subset_span ⟨e i, rfl⟩


private theorem w355_3_loc_smul (p : P[T.vars]) (z : LT) :
    w355_3_loc T U v (p • z) = MvPolynomial.rename v p • w355_3_loc T U v z := by
  rw [Algebra.smul_def, map_mul, w355_3_loc_alg, Algebra.smul_def]

private theorem w355_3_loc_mem (H : w355_3_EquationEmbedding T U v) (z : T.data.mixedSpan) :
    w355_3_loc T U v z.val ∈ U.data.mixedSpan := by
  obtain ⟨z, hz⟩ := z
  dsimp only
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    obtain ⟨y, -, hy⟩ := w355_3_loc_mixed H ν
    exact hy ▸ y.property
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul p x _ hx => rw [w355_3_loc_smul]; exact Submodule.smul_mem _ _ hx

/-- Renaming on the algebraic mixed spans. -/
private def w355_3_span (H : w355_3_EquationEmbedding T U v) :
    T.data.mixedSpan →ₛₗ[(MvPolynomial.rename v (R := S)).toRingHom] U.data.mixedSpan where
  toFun z := ⟨w355_3_loc T U v z.val, w355_3_loc_mem H z⟩
  map_add' x y := Subtype.ext (map_add (w355_3_loc T U v) x.val y.val)
  map_smul' p x := Subtype.ext (w355_3_loc_smul p x.val)

private theorem w355_3_span_val (H : w355_3_EquationEmbedding T U v) (z : T.data.mixedSpan) :
    (w355_3_span H z).val = w355_3_loc T U v z.val := rfl

private theorem w355_3_span_tail (H : w355_3_EquationEmbedding T U v) (N : ℕ) :
    T.data.tail N ≤ (U.data.tail N).comap (w355_3_span H) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ν, hν, rfl⟩
  obtain ⟨y, hy, hyz⟩ := w355_3_loc_mixed H ν
  have he : w355_3_span H (T.data.generator ν) = y := Subtype.ext hyz.symm
  have ht : U.data.tail (∑ i, ν i) ≤ U.data.tail N :=
    Submodule.span_mono (Set.image_mono fun ν' (h : ∑ i, ν i ≤ ∑ i, ν' i) ↦ show N ≤ _ from le_trans hν h)
  exact Submodule.mem_comap.mpr (he ▸ ht hy)

private theorem w355_3_span_level (H : w355_3_EquationEmbedding T U v) (m N : ℕ) :
    T.data.level m N ≤ (U.data.level m N).comap (w355_3_span H) := by
  have hc (c : S) (x : T.data.mixedSpan) : w355_3_span H (algebraMap S P[T.vars] c • x) =
      algebraMap S P[U.vars] c • w355_3_span H x := by
    rw [LinearMap.map_smulₛₗ]
    exact congrArg (· • w355_3_span H x) (w355_3_rename_algebraMap T U v c)
  refine sup_le ?_ ?_
  · intro x hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine Submodule.mem_comap.mpr (Submodule.mem_sup_left ?_)
    rw [← map_pow (algebraMap S P[T.vars]), hc, map_pow (algebraMap S P[U.vars])]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine Submodule.mem_comap.mpr (Submodule.mem_sup_right ?_)
    rw [hc]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (w355_3_span_tail H N hy)

/-- Renaming on the two-precision completion. -/
private def w355_3_coeff (H : w355_3_EquationEmbedding T U v) :
    T.data.completedModule →ₗ[S] U.data.completedModule where
  toFun x := ⟨fun n ↦ Submodule.mapQ _ _ (w355_3_span H) (w355_3_span_level H (n+1) (n+1)) (x.val n), by
    intro n
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (x.val (n+1))
    have hx : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ n))
        (Nat.succ_le_succ (Nat.le_succ n))) (x.val (n+1)) = x.val n := x.2 n
    dsimp only
    rw [← hx, ← hz]
    rfl⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add _ (x.val n) (y.val n))
  map_smul' c x := by
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (x.val n)
    change Submodule.mapQ _ _ (w355_3_span H) (w355_3_span_level H (n+1) (n+1)) (c • x.val n) =
      c • Submodule.mapQ _ _ (w355_3_span H) (w355_3_span_level H (n+1) (n+1)) (x.val n)
    rw [← algebraMap_smul P[T.vars] c (x.val n), LinearMap.map_smulₛₗ,
      ← algebraMap_smul P[U.vars] c]
    exact congrArg (· • _) (w355_3_rename_algebraMap T U v c)

private theorem w355_3_coeff_cont (H : w355_3_EquationEmbedding T U v) (n : ℕ) (x : T.data.completedModule)
    (hx : x.val n = 0) : (w355_3_coeff H x).val n = 0 := by
  change Submodule.mapQ _ _ (w355_3_span H) (w355_3_span_level H (n+1) (n+1)) (x.val n) = 0
  rw [hx, map_zero]

private theorem w355_3_coeff_of (H : w355_3_EquationEmbedding T U v) (z : T.data.mixedSpan) :
    w355_3_coeff H (T.data.toCompleted z) = U.data.toCompleted (w355_3_span H z) := rfl

private theorem w355_3_coeff_ext (F G : T.data.completedModule →ₗ[S] U.data.completedModule)
    (hF : ∀ n, ∃ k, ∀ x, x.val k = 0 → (F x).val n = 0)
    (hG : ∀ n, ∃ k, ∀ x, x.val k = 0 → (G x).val n = 0)
    (h : ∀ z, F (T.data.toCompleted z) = G (T.data.toCompleted z)) : F = G := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := hF n
  obtain ⟨b, hb⟩ := hG n
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (x.val (max a b))
  have hd' : (x - T.data.toCompleted d).val (max a b) = 0 := sub_eq_zero.mpr hd.symm
  have e1 := ha _ (w355_3_val_eq_zero_of_le T _ (le_max_left a b) hd')
  have e2 := hb _ (w355_3_val_eq_zero_of_le T _ (le_max_right a b) hd')
  rw [map_sub] at e1 e2
  have e1' : (F x).val n = (F (T.data.toCompleted d)).val n := sub_eq_zero.mp e1
  have e2' : (G x).val n = (G (T.data.toCompleted d)).val n := sub_eq_zero.mp e2
  rw [e1', e2', h]

private theorem w355_3_coeff_partial (H : w355_3_EquationEmbedding T U v) (hv : Function.Injective v)
    (t : Fin T.vars) : w355_3_coeff H ∘ₗ T.partialOp t = U.partialOp (v t) ∘ₗ w355_3_coeff H := by
  obtain ⟨hT, hTc⟩ := T.partialOp_spec t
  obtain ⟨hU, hUc⟩ := U.partialOp_spec (v t)
  refine w355_3_coeff_ext _ _ (fun n ↦ ?_) (fun n ↦ ?_) fun z ↦ ?_
  · obtain ⟨k, hk⟩ := hTc n
    exact ⟨k, fun x hx ↦ w355_3_coeff_cont H n _ (hk x hx)⟩
  · obtain ⟨k, hk⟩ := hUc n
    exact ⟨k, fun x hx ↦ hk _ (w355_3_coeff_cont H k x hx)⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT, w355_3_coeff_of, w355_3_coeff_of, hU]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change w355_3_loc T U v (localPartial t z.val) = localPartial (v t) (w355_3_loc T U v z.val)
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
    rw [← hps]
    dsimp only
    rw [w355_3_loc_mk, localPartial_fraction, localPartial_fraction, w355_3_loc_mk]
    exact congrArg (fun x ↦ IsLocalization.mk' LU x _) (w355_3_jackson_rename ⟨v, hv⟩ t p).symm

private theorem w355_3_partial_coeff_zero (H : w355_3_EquationEmbedding T U v) (hv : Function.Injective v)
    (u : Fin U.vars) (hu : u ∉ Set.range v) : U.partialOp u ∘ₗ w355_3_coeff H = 0 := by
  obtain ⟨hU, hUc⟩ := U.partialOp_spec u
  refine w355_3_coeff_ext _ _ (fun n ↦ ?_) (fun n ↦ ⟨0, fun x _ ↦ rfl⟩) fun z ↦ ?_
  · obtain ⟨k, hk⟩ := hUc n
    exact ⟨k, fun x hx ↦ hk _ (w355_3_coeff_cont H k x hx)⟩
  · rw [LinearMap.comp_apply, w355_3_coeff_of, hU, LinearMap.zero_apply, ← map_zero U.data.toCompleted]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change localPartial u (w355_3_loc T U v z.val) = 0
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
    rw [← hps]
    dsimp only
    rw [w355_3_loc_mk, localPartial_fraction]
    exact (congrArg (fun x ↦ IsLocalization.mk' LU x _)
      (w355_3_jackson_rename_eq_zero ⟨v, hv⟩ u hu p)).trans (IsLocalization.mk'_zero _)

/-- The induced map on forms in degree `r`. -/
private def w355_3_form (H : w355_3_EquationEmbedding T U v) (r : ℕ) :
    ((Fin r ↪o Fin T.vars) → T.data.completedModule) →ₗ[S]
      ((Fin r ↪o Fin U.vars) → U.data.completedModule) :=
  LinearMap.pi fun I ↦ ∑ K : Fin r ↪o Fin T.vars,
    w355_3_wedgeDet I (v ∘ K) • (w355_3_coeff H ∘ₗ LinearMap.proj K)

private theorem w355_3_form_apply (H : w355_3_EquationEmbedding T U v) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars) :
    w355_3_form H r y I = ∑ K : Fin r ↪o Fin T.vars, w355_3_wedgeDet I (v ∘ K) • w355_3_coeff H (y K) := by
  simp only [w355_3_form, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem w355_3_form_comm (H : w355_3_EquationEmbedding T U v) (hv : Function.Injective v) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) :
    ADII.jacksonDifferential U.partialOp r (w355_3_form H r y) =
      w355_3_form H (r+1) (ADII.jacksonDifferential T.partialOp r y) := by
  funext I'
  rw [w355_3_jd_apply, w355_3_form_apply]
  simp only [w355_3_form_apply, w355_3_jd_apply, map_sum, map_smul]
  have hΦ (t : Fin T.vars) (x : T.data.completedModule) :
      w355_3_coeff H (T.partialOp t x) = (U.partialOp (v t) ∘ₗ w355_3_coeff H) x := by
    rw [← w355_3_coeff_partial H hv]
    rfl
  simp only [hΦ]
  exact w355_3_pullback_comm_core ⟨v, hv⟩ (fun u ↦ U.partialOp u ∘ₗ w355_3_coeff H)
    (w355_3_partial_coeff_zero H hv) y I'

private theorem w355_3_complex_d {R : Type*} [CommRing R] [Algebra S R]
    (W : PolynomialPresentation R) (r : ℕ) :
    W.complex.d r (r+1) = ModuleCat.ofHom (ADII.jacksonDifferential W.partialOp r) := by
  simp only [PolynomialPresentation.complex, ADII.jacksonComplex, CochainComplex.of_d]

/-- Existence of the strict inclusion for an embedded equation list. -/
private theorem w355_3_exists_inclusion (H : w355_3_EquationEmbedding T U v) (hv : Function.Injective v) :
    ∃ f : T.complex ⟶ U.complex, T.IsInclusion U v f ∧
      ∀ r (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars),
        f.f r y I = ∑ K : Fin r ↪o Fin T.vars, w355_3_wedgeDet I (v ∘ K) • w355_3_coeff H (y K) := by
  let f : T.complex ⟶ U.complex := CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (w355_3_form H r)) (fun r ↦ by
      rw [w355_3_complex_d, w355_3_complex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (w355_3_form_comm H hv r y).symm))
  have hf (r : ℕ) (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars) :
      f.f r y I = ∑ K : Fin r ↪o Fin T.vars, w355_3_wedgeDet I (v ∘ K) • w355_3_coeff H (y K) := w355_3_form_apply H r y I
  refine ⟨f, ?_, hf⟩
  unfold PolynomialPresentation.IsInclusion
  refine ⟨hv, fun r k ↦ ⟨k, fun x hx I ↦ ?_⟩, fun z p s hz ↦ ⟨w355_3_span H z, ?_, fun r J I ↦ ?_⟩⟩
  · refine (congrArg (fun t : U.data.completedModule ↦ t.val k) (hf r x I)).trans ?_
    have h0 (K : Fin r ↪o Fin T.vars) : (w355_3_coeff H (x K)).val k = 0 :=
      w355_3_coeff_cont H k _ (hx K)
    have hs : ∀ s : Finset (Fin r ↪o Fin T.vars),
        (∑ K ∈ s, w355_3_wedgeDet I (v ∘ K) • w355_3_coeff H (x K)).val k = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (congrArg₂ (· + ·) ?_ ih).trans (add_zero _)
        exact (congrArg (w355_3_wedgeDet I (v ∘ a) • ·) (h0 a)).trans (smul_zero _)
    exact hs _
  · rw [w355_3_span_val, hz, w355_3_loc_mk]
    exact IsLocalization.mk'_spec' LU (MvPolynomial.rename v p)
      (⟨_, w355_3_rename_mem v s.property⟩ : scalarDenoms P[U.vars])
  · refine (hf r _ I).trans ?_
    refine (Finset.sum_eq_single_of_mem J (Finset.mem_univ _) fun K _ hK ↦ ?_).trans ?_
    · rw [ite_eq_right hK, map_zero, smul_zero]
    · rw [ite_eq_left rfl]
      rfl

end w355_3_Envelope

section w355_3_Dvd
open Masullo.ADII (qInt)

private theorem w355_3_h_dvd_qInt (k : ℕ) : h ∣ qInt k - (k : S) := by
  rw [Masullo.ADII.qInt_eq_sum]
  have : ((k : ℕ) : S) = ∑ i ∈ Finset.range k, (1 : S) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

private theorem w355_3_h_dvd_d (N : ℕ) : h ∣ Masullo.ADII.d N - (N.factorial : S) := by
  induction N with
  | zero => simp [Masullo.ADII.d_eq_prod]
  | succ N ih =>
    have hd : Masullo.ADII.d (N+1) = Masullo.ADII.d N * qInt (N+1) := by
      rw [Masullo.ADII.d_eq_prod, Masullo.ADII.d_eq_prod, Finset.prod_range_succ]
    have e : Masullo.ADII.d (N+1) - ((N+1).factorial : S) =
        (Masullo.ADII.d N - N.factorial) * qInt (N+1) +
          N.factorial * (qInt (N+1) - ((N+1 : ℕ) : S)) := by
      rw [hd, Nat.factorial_succ]; push_cast; ring
    rw [e]
    exact (ih.mul_right _).add ((w355_3_h_dvd_qInt (N+1)).mul_left _)

end w355_3_Dvd

section w355_3_Colon
open Masullo.ADII (qInt)
open scoped Pointwise
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R] (U : Presentation A R)
local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L
local notation "hA" => algebraMap S A h

private theorem w355_3_mixed_update (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
    U.mixed (Function.update ν j t) = U.power t (ι (U.equation j)) *
      ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i)) := by
  rw [Presentation.mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem w355_3_one_step (ν : Fin U.arity → ℕ) (j : Fin U.arity) :
    ∃ y : U.mixedSpan, U.equation j • U.generator ν -
      ((ν j + 1 : ℕ) : A) • U.generator (Function.update ν j (ν j + 1)) = hA • y := by
  set f := U.equation j
  set k := ν j + 1
  have hf : f ∈ RingHom.ker U.ε.toRingHom := U.generates ▸ Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨e, he⟩ := w355_3_h_dvd_qInt k
  refine ⟨algebraMap S A e • U.generator (Function.update ν j k) -
    ∑ i ∈ Finset.Ioc 1 k, (hA ^ (i - 2) * U.lambda.lambda i f) •
      U.generator (Function.update ν j (k - i)), ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum, Algebra.smul_def]
  change ι f * U.mixed ν - _ * U.mixed (Function.update ν j k) = _ *
    (_ * U.mixed (Function.update ν j k) - ∑ i ∈ Finset.Ioc 1 k, _ * U.mixed _)
  have hrec := U.power_rec f hf (Nat.succ_pos (ν j))
  rw [Finset.Icc_eq_cons_Ioc (Nat.succ_pos (ν j)), Finset.sum_cons] at hrec
  have hsum : ∑ i ∈ Finset.Ioc 1 k, ι (hA ^ (i - 1) * U.lambda.lambda i f) * U.power (k - i) (ι f) =
      ι hA * ∑ i ∈ Finset.Ioc 1 k, ι (hA ^ (i - 2) * U.lambda.lambda i f) * U.power (k - i) (ι f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : i - 1 = (i - 2) + 1 := by have := (Finset.mem_Ioc.mp hi).1; omega
    rw [this, pow_succ', map_mul, map_mul, map_mul]; ring
  rw [hsum, pow_zero, one_mul, U.lambda.lambda_one, Nat.succ_sub_one] at hrec
  change ι (algebraMap S A (qInt k)) * U.power k (ι f) = ι f * U.power (ν j) (ι f) + _ at hrec
  have hν : ν = Function.update ν j (ν j) := (Function.update_eq_self j ν).symm
  have hmν : U.mixed ν = U.power (ν j) (ι f) *
      ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i)) := by
    conv_lhs => rw [hν]
    exact w355_3_mixed_update U ν j (ν j)
  have hq : ι (algebraMap S A (qInt k)) - ι ((k : ℕ) : A) = ι hA * ι (algebraMap S A e) := by
    rw [← map_mul, ← map_mul, ← map_natCast (algebraMap S A), ← map_sub, ← map_sub, he]
  simp only [w355_3_mixed_update, hmν]
  simp only [← mul_assoc, ← Finset.sum_mul]
  set Rr := ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i))
  linear_combination (-Rr) * hrec + (U.power k (ι f) * Rr) * hq

private theorem w355_3_iter (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
    ∃ y : U.mixedSpan, U.equation j ^ t • U.generator ν -
      (((ν j + t).descFactorial t : ℕ) : A) • U.generator (Function.update ν j (ν j + t)) =
        hA • y := by
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul, Nat.descFactorial_zero, Nat.cast_one, one_smul, add_zero,
      Function.update_eq_self, sub_self, smul_zero]
  | succ t ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := w355_3_one_step U (Function.update ν j (ν j + t)) j
    rw [Function.update_self, Function.update_idem] at hz
    refine ⟨(((ν j + t).descFactorial t : ℕ) : A) • z + U.equation j • y, ?_⟩
    rw [← add_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul]
    linear_combination (norm := module) U.equation j • hy +
      (((ν j + t).descFactorial t : ℕ) : A) • hz

private theorem w355_3_pow_generator_mem (ν : Fin U.arity → ℕ) (j : Fin U.arity) (N : ℕ) :
    U.equation j ^ N • U.generator ν ∈ U.level 1 N := by
  obtain ⟨y, hy⟩ := w355_3_iter U ν j N
  set γ := U.generator (Function.update ν j (ν j + N))
  have hγ : γ ∈ U.tail N := by
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have := Finset.single_le_sum (f := Function.update ν j (ν j + N)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
    rw [Function.update_self] at this
    exact le_trans (Nat.le_add_left _ _) this
  obtain ⟨e, he⟩ := w355_3_h_dvd_d N
  have he' : algebraMap S A (Masullo.ADII.d N) - ((N.factorial : ℕ) : A) =
      hA * algebraMap S A e := by
    rw [← map_mul, ← he, map_sub, map_natCast]
  set c : A := (((ν j + N).choose N : ℕ) : A)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hy
  have key : U.equation j ^ N • U.generator ν =
      hA • (y - (c * algebraMap S A e) • γ) + algebraMap S A (Masullo.ADII.d N) • (c • γ) := by
    linear_combination (norm := module) hy - c • he' • γ
  rw [key, Presentation.level, pow_one]
  exact Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
    (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ hγ))

private theorem w355_3_pow_mem (j : Fin U.arity) (N : ℕ) (a : U.mixedSpan) :
    U.equation j ^ N • a ∈ U.level 1 N := by
  obtain ⟨z, hz⟩ := a
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    exact w355_3_pow_generator_mem U ν j N
  | zero => rw [show (⟨0, _⟩ : U.mixedSpan) = 0 from rfl, smul_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, Submodule.add_mem _ hx hy⟩ : U.mixedSpan) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      smul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    rw [show (⟨c • x, Submodule.smul_mem _ c hx⟩ : U.mixedSpan) = c • ⟨x, hx⟩ from rfl,
      smul_comm]
    exact Submodule.smul_mem _ _ ihx

private theorem w355_3_pow_colon (j : Fin U.arity) (N m : ℕ) :
    U.equation j ^ (N * m) ∈ (U.level m N).colon Set.univ := by
  rw [Submodule.mem_colon]
  intro a _
  induction m generalizing a with
  | zero =>
    rw [mul_zero, pow_zero, one_smul, Presentation.level]
    refine Submodule.mem_sup_left ?_
    rw [← one_smul A a, ← pow_zero hA]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, mul_comm, mul_smul]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (ih a (Set.mem_univ _))
    obtain ⟨u', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨v', hv', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    obtain ⟨w, hw, w', hw', hww⟩ := Submodule.mem_sup.mp (w355_3_pow_mem U j N u')
    obtain ⟨w₀, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    obtain ⟨w₁, hw₁, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw'
    have key : U.equation j ^ N • (U.equation j ^ (N * m) • a) =
        hA ^ (m+1) • w₀ + algebraMap S A (Masullo.ADII.d N) •
          (hA ^ m • w₁ + U.equation j ^ N • v') := by
      rw [← huv, smul_add, smul_comm _ (hA ^ m), ← hww, smul_comm _ (algebraMap S A _),
        smul_add, pow_one, smul_smul, ← pow_succ, smul_add, smul_comm (hA ^ m), add_assoc]
    rw [key, Presentation.level]
    exact Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
      (Submodule.smul_mem_pointwise_smul _ _ _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hw₁) (Submodule.smul_mem _ _ hv')))

private theorem w355_3_exists_pow_colon (m N : ℕ) :
    ∃ r, (hIdeal A ⊔ RingHom.ker U.ε.toRingHom) ^ r ≤ (U.level m N).colon Set.univ := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (sup_le ?_ ?_) ?_
  · refine (Ideal.span_le).mpr ?_
    rintro _ rfl
    refine ⟨m, ?_⟩
    rw [Submodule.mem_colon]
    intro a _
    rw [Presentation.level]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · rw [← U.generates]
    refine (Ideal.span_le).mpr ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨N * m, w355_3_pow_colon U j N m⟩
  · rw [← U.generates]
    exact Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton _))
      (Submodule.fg_span (Set.finite_range _))


end w355_3_Colon

section w355_3_Natural
variable {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  {T : PolynomialPresentation R} {U : PolynomialPresentation Q}


private theorem w355_3_coeffMap_cont (T : PolynomialPresentation R) (n : ℕ) :
    ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (T.coeffMap x).val n = 0 := by
  obtain ⟨r, hr⟩ := w355_3_exists_pow_colon T.data (n+1) (n+1)
  refine ⟨r, fun x hx ↦ ?_⟩
  have hfg : T.ordinaryIdeal.FG := by
    rw [PolynomialPresentation.ordinaryIdeal, ← T.data.generates]
    exact Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton _))
      (Submodule.fg_span (Set.finite_range _))
  have hmem : x ∈ (T.ordinaryIdeal ^ r • ⊤ : Submodule P[T.vars] (AdicCompletion T.ordinaryIdeal P[T.vars])) :=
    (AdicCompletion.pow_smul_top_eq_ker_eval hfg).ge (LinearMap.mem_ker.mpr hx)
  refine Submodule.smul_induction_on hmem (fun p hp y _ ↦ ?_) fun y z hy hz ↦ ?_
  · rw [map_smul]
    change p • (T.coeffMap y).val n = 0
    obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ ((T.coeffMap y).val n)
    rw [← hd, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_colon.mp (hr hp) d (Set.mem_univ _))
  · rw [map_add]
    exact (congrArg₂ (· + ·) hy hz).trans (add_zero _)



private theorem w355_3_map_cont {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    {I : Ideal A} {I' : Ideal B} (f : A →ₐ[S] B) (hf : I ≤ I'.comap f) (n : ℕ)
    (x : AdicCompletion I A) (hx : x.val n = 0) : (AdicCompletion.mapₐ f hf x).val n = 0 := by
  have hle : I' ^ n ≤ I' ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have hge : I ^ n • ⊤ ≤ I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  have h1 := AdicCompletion.factor_evalₐ_eq_eval I' (AdicCompletion.mapₐ f hf x) hle
  have h2 := AdicCompletion.factor_eval_eq_evalₐ I x hge
  rw [AdicCompletion.eval_apply] at h1 h2
  rw [hx, map_zero] at h2
  rw [← h1, AdicCompletion.evalₐ_mapₐ, ← h2, map_zero, map_zero]

private theorem w355_3_adic_val_zero_of_le {A : Type*} [CommRing A] {I : Ideal A}
    (x : AdicCompletion I A) {m n : ℕ} (hmn : m ≤ n) (hx : x.val n = 0) : x.val m = 0 := by
  rw [← x.property hmn, hx, map_zero]

variable {φ : R →ₐ[S] Q} (l : ParameterLift T U φ)

/-- The envelope map and the ordinary map agree through the coefficient maps. -/
private theorem w355_3_coeff_natural (H : w355_3_EquationEmbedding T U l.vars)
    (x : AdicCompletion T.ordinaryIdeal P[T.vars]) :
    w355_3_coeff H (T.coeffMap x) = U.coeffMap (l.ordinaryMap x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := w355_3_coeffMap_cont T n
  obtain ⟨b, hb⟩ := w355_3_coeffMap_cont U n
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ (x.val (max a b))
  set y := algebraMap P[T.vars] (AdicCompletion T.ordinaryIdeal P[T.vars]) p with hy
  have hxy : (x - y).val (max a b) = 0 := by
    rw [AdicCompletion.val_sub_apply, ← hp]
    exact sub_self _
  have e1 : (w355_3_coeff H (T.coeffMap (x - y))).val n = 0 :=
    w355_3_coeff_cont H n _ (ha _ (w355_3_adic_val_zero_of_le _ (le_max_left a b) hxy))
  have e2 : (U.coeffMap (l.ordinaryMap (x - y))).val n = 0 :=
    hb _ (w355_3_map_cont _ _ b _ (w355_3_adic_val_zero_of_le _ (le_max_right a b) hxy))
  rw [map_sub, map_sub] at e1 e2
  have hyy : w355_3_coeff H (T.coeffMap y) = U.coeffMap (l.ordinaryMap y) := by
    have h1 : l.ordinaryMap (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename l.vars p) := by
      rw [ParameterLift.ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        AdicCompletion.mapₐ_of, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
    rw [hy, h1, T.ordinary_maps_spec.1, U.ordinary_maps_spec.1, PolynomialPresentation.coeff,
      PolynomialPresentation.coeff, w355_3_coeff_of]
    refine congrArg U.data.toCompleted (Subtype.ext ?_)
    change w355_3_loc T U l.vars (p • T.data.mixed fun _ ↦ 0) =
      MvPolynomial.rename l.vars p • U.data.mixed fun _ ↦ 0
    rw [w355_3_loc_smul, T.data.mixed_zero, U.data.mixed_zero, map_one]
  have e1' : (w355_3_coeff H (T.coeffMap x)).val n = (w355_3_coeff H (T.coeffMap y)).val n :=
    sub_eq_zero.mp e1
  have e2' : (U.coeffMap (l.ordinaryMap x)).val n = (U.coeffMap (l.ordinaryMap y)).val n :=
    sub_eq_zero.mp e2
  rw [e1', e2', hyy]

private theorem w355_3_map_f_apply (r : ℕ) (y : T.ordinaryComplex.X r) (I : Fin r ↪o Fin U.vars) :
    (l.map.f r).hom y I = ∑ K : Fin r ↪o Fin T.vars,
      w355_3_wedgeDet I (l.vars ∘ K) • l.ordinaryMap (y K) := by
  let z : (Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars] := y
  have hz : z = ∑ J, fun K ↦ if K = J then z J else 0 := by
    funext K
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
  let F : ((Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars]) →ₗ[S]
    ((Fin r ↪o Fin U.vars) → AdicCompletion U.ordinaryIdeal P[U.vars]) := (l.map.f r).hom
  change F z I = _
  conv_lhs => rw [hz]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun K _ ↦ l.map_apply r K I (z K)

/-- The strict inclusion of envelopes extends the ordinary parameter lift. -/
private theorem w355_3_k_natural (H : w355_3_EquationEmbedding T U l.vars) (u : T.complex ⟶ U.complex)
    (hfa : ∀ r (y : (Fin r ↪o Fin T.vars) → T.data.completedModule) (I : Fin r ↪o Fin U.vars),
      u.f r y I = ∑ K : Fin r ↪o Fin T.vars, w355_3_wedgeDet I (l.vars ∘ K) • w355_3_coeff H (y K)) :
    T.k ≫ u = l.map ≫ U.k := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  funext I
  have h1 := hfa r (T.k.f r y) I
  have h2 := U.ordinary_maps_spec.2.2 r (l.map.f r y) I

  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [show (l.map.f r y) I = _ from w355_3_map_f_apply l r y I, map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [LinearMap.map_smul_of_tower, ← w355_3_coeff_natural l H, ← T.ordinary_maps_spec.2.2 r y K]

end w355_3_Natural


private theorem w355_3_evalOne_map {A B : Type} [CommRing A] [Algebra S A]
    [CommRing B] [Algebra S B] {I : Ideal A} {J : Ideal B}
    (f : A →ₐ[S] B) (hf : I ≤ J.comap f)
    (x : AdicCompletion I A) (a : A)
    (ha : AdicCompletion.evalOneₐ I x = Ideal.Quotient.mk I a) :
    AdicCompletion.evalOneₐ J (AdicCompletion.mapₐ f hf x) = Ideal.Quotient.mk J (f a) := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 x)
  rw [← AdicCompletion.factorₐ_evalₐ_one, ← hb, Ideal.Quotient.factor_mk] at ha
  rw [← AdicCompletion.factorₐ_evalₐ_one, AdicCompletion.evalₐ_mapₐ, ← hb,
    Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
  change f b - f a ∈ J
  rw [← map_sub]
  exact hf ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 ha)


section w355_3_sameFrame
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
    (U V : FramedPresentation g)
    (u : ParameterLift U.toPolynomialPresentation V.toPolynomialPresentation (AlgHom.id S R))

private theorem w355_3_section_natural (hc : ∀ i, V.coord i = u.vars (U.coord i)) :
    u.ordinaryMap.comp U.sectionMap = V.sectionMap := by
  apply V.exists_section.unique _ V.sectionMap_spec
  constructor
  · intro i
    rw [AlgHom.comp_apply, U.sectionMap_spec.1, ParameterLift.ordinaryMap,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.mapₐ_of,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, MvPolynomial.rename_X, hc]
  · intro p
    obtain ⟨q, hq⟩ := U.data.onto (V.data.ε p)
    have h := AlgHom.congr_fun u.over q
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h
    rw [AlgHom.comp_apply, ← hq, ParameterLift.ordinaryMap]
    refine (w355_3_evalOne_map _ u.ideal_le _ q (U.sectionMap_spec.2 q)).trans ?_
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
    refine Ideal.mem_sup_right ?_
    rw [RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h, hq, sub_self]

private theorem w355_3_ell_natural (hc : ∀ i, V.coord i = u.vars (U.coord i)) :
    U.ell ≫ u.map = V.ell := by
  have hs := w355_3_section_natural U V u hc
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  let z : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R := y
  let F : ((Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) →ₗ[S]
      ((Fin r ↪o Fin V.vars) → AdicCompletion V.ordinaryIdeal P[V.vars]) :=
    ((U.ell ≫ u.map).f r).hom
  let G : ((Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) →ₗ[S]
      ((Fin r ↪o Fin V.vars) → AdicCompletion V.ordinaryIdeal P[V.vars]) := (V.ell.f r).hom
  change F z = G z
  have hz : z = ∑ J, fun K ↦ if K = J then z J else 0 := by
    funext K
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  funext I
  obtain ⟨K, hr, hne⟩ := w355_3_exists_range (fun j ↦ U.coord (J j)) (U.coord.injective.comp J.injective)
  set c := (Matrix.of fun i j : Fin r ↦ if K i = U.coord (J j) then (1 : S) else 0).det
  have hell : U.ell.f r (fun L ↦ if L = J then z J else 0) =
      fun L ↦ c • if L = K then U.sectionMap (z J) else 0 := by
    funext L
    rw [U.ell_apply]
    by_cases hL : L = K
    · subst L
      rw [ite_eq_left rfl]
    · obtain ⟨i, hi⟩ := hne L hL
      rw [ite_eq_right hL, smul_zero, w355_3_det_zero L (fun j ↦ U.coord (J j)) i hi, zero_smul]
  have hsmul : u.map.f r (fun L ↦ c • if L = K then U.sectionMap (z J) else 0) I =
      c • u.map.f r (fun L ↦ if L = K then U.sectionMap (z J) else 0) I :=
    congrFun ((u.map.f r).hom.map_smul c _) I
  show u.map.f r (U.ell.f r _) I = V.ell.f r _ I
  rw [hell, hsmul, u.map_apply, smul_smul, mul_comm, ← Matrix.det_mul,
    w355_3_mul I u.vars K (fun j ↦ U.coord (J j)) hr, V.ell_apply]
  have hsec := AlgHom.congr_fun hs (z J)
  rw [AlgHom.comp_apply] at hsec
  rw [hsec]
  simp only [hc]

end w355_3_sameFrame

end w355_3_graphHelpers

/-- Paper: Complete Lemma A.3.4.8, p. 489. A graph admitting arbitrary polynomial lifts, with
exactly the target list followed by the fresh graph equations, computes the affine
pullback by the roof through its quasi-isomorphic target inclusion. -/
theorem FramedPresentation.graph_roof {X Y : AffineChart} (T : FramedPresentation X.chart)
    (U : FramedPresentation Y.chart) (φ : X.ring →ₐ[S] Y.ring) (a : Fin T.vars → P[U.vars])
    (_ha : ∀ j, U.data.ε (a j) = φ (T.data.ε (MvPolynomial.X j))) :
    let newVar := fun j : Fin T.vars ↦ Fin.natAdd U.vars j
    ∃ (V : FramedPresentation Y.chart)
      (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation φ)
      (u : ParameterLift U.toPolynomialPresentation V.toPolynomialPresentation (AlgHom.id S Y.ring))
      (w : U.complex ⟶ V.complex),
      (∀ j, (l.vars j).val = (newVar j).val) ∧ (∀ j, (u.vars j).val = j.val) ∧
      List.ofFn V.data.equation =
        (List.ofFn U.data.equation).map (MvPolynomial.rename u.vars) ++
        List.ofFn (fun j ↦ MvPolynomial.X (l.vars j) - MvPolynomial.rename u.vars (a j)) ∧
      U.toPolynomialPresentation.IsInclusion V.toPolynomialPresentation u.vars w ∧ QuasiIso w ∧
      AffineChart.map (X := X) (Y := Y) φ ≫ overHat.map (U.j ≫ w) = overHat.map (T.ell ≫ l.map ≫ V.k) :=
  by
    intro newVar
    obtain ⟨W, t, V, l, u, _, heq, hV, hl, hu, hc⟩ :=
      T.adjoin_lift U φ a _ha false
    rcases V with ⟨P, coord, aux, ext, reg, jac⟩
    change P = _ at hV
    subst P
    let V : FramedPresentation Y.chart := ⟨⟨U.vars + T.vars, W, t⟩, coord, aux, ext, reg, jac⟩
    have hleft : (MvPolynomial.rename u.vars : P[U.vars] →ₐ[S] P[V.vars]) =
        Graph.left U.vars T.vars := by
      rw [Graph.left]
      exact congrArg (MvPolynomial.rename (R := S)) (funext fun i ↦ Fin.ext (hu i))
    have hright (j : Fin T.vars) : l.vars j = Fin.natAdd U.vars j :=
      Fin.ext (hl j)
    have hlist : List.ofFn V.data.equation =
        (List.ofFn U.data.equation).map (MvPolynomial.rename u.vars) ++
        List.ofFn (fun j ↦ MvPolynomial.X (l.vars j) - MvPolynomial.rename u.vars (a j)) := by
      rw [hleft]
      have hlast : (List.ofFn (fun j : Fin false.toNat ↦
          MvPolynomial.X (Fin.natAdd U.vars (Fin.natAdd T.vars j)) - (1 : P[U.vars + T.vars]))) = [] :=
        by rfl
      rw [hlast, List.append_nil] at heq
      refine heq.trans (congrArg (_ ++ ·) (congrArg List.ofFn (funext fun j ↦ ?_)))
      rw [hright]
      rfl
    have hframe (i : Fin Y.dim) : V.coord i = u.vars (U.coord i) :=
      Fin.ext ((hc i).trans (hu (U.coord i)).symm)
    have H := w355_3_appended _ hlist
    obtain ⟨w, hw, hfa⟩ := w355_3_exists_inclusion H u.vars.injective
    have hcomp : U.j ≫ w = V.j := by
      rw [FramedPresentation.j, Category.assoc, w355_3_k_natural u H w hfa,
        ← Category.assoc, w355_3_ell_natural U V u hframe]
      rfl
    have hquasi : QuasiIso w := by
      have := U.quasiIso_j
      have := V.quasiIso_j
      apply (quasiIso_iff_comp_left U.j w).mp
      rw [hcomp]
      infer_instance
    refine ⟨V, l, u, w, hl, hu, hlist, hw, hquasi, ?_⟩
    rw [hcomp, AffineChart.map_of_lift φ T V l, FramedPresentation.pullback]
    have := V.isIso_j
    exact (Category.assoc _ _ _).trans
      ((congrArg (overHat.map (T.ell ≫ l.map ≫ V.k) ≫ ·)
        (IsIso.inv_hom_id (overHat.map V.j))).trans (Category.comp_id _))

section faceFilteredHelper

/-- The poset of nonempty finite subsets of an inhabited type is filtered. -/
private theorem faceFiltered (ι : Type) [Nonempty ι] :
    IsFiltered {E : Finset ι // E.Nonempty} := by
  have : Nonempty {E : Finset ι // E.Nonempty} :=
    ⟨⟨{Classical.arbitrary ι}, Finset.singleton_nonempty _⟩⟩
  have : IsDirectedOrder {E : Finset ι // E.Nonempty} :=
    ⟨fun a b ↦ ⟨⟨a.1 ∪ b.1, a.2.mono Finset.subset_union_left⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
  infer_instance

end faceFilteredHelper

/-- Paper: Complete Proposition A.3.4.3, p. 486. The structure arrows from singleton faces into
the filtered colimit of the actual finite face diagram are quasi-isomorphisms.
This applies to a family of any small cardinality. -/
theorem face_colimit {ι : Type} [Nonempty ι] (D : {E : Finset ι // E.Nonempty} ⥤
    CochainComplex (ModuleCat.{0} Sh) ℕ)
    (_h : ∀ (E G) (i : E ⟶ G), QuasiIso (D.map i)) (a : ι) :
    QuasiIso (colimit.ι D ⟨{a},Finset.singleton_nonempty a⟩) := by
  have := faceFiltered ι
  have : IsCardinalFiltered {E : Finset ι // E.Nonempty} Cardinal.aleph0 :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  rw [quasiIso_iff]
  intro n
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} Sh) (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape {E : Finset ι // E.Nonempty} H :=
    Functor.IsCardinalAccessible.preservesColimitOfShape (F := H) Cardinal.aleph0 _
  have hc : IsColimit (H.mapCocone (colimit.cocone D)) :=
    isColimitOfPreserves H (colimit.isColimit D)
  have hev : (D ⋙ H).IsEventuallyConstantFrom ⟨{a},Finset.singleton_nonempty a⟩ := by
    intro j φ
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 (_h _ _ φ) n)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact hev.isIso_ι_of_isColimit hc

/-- Paper: Complete Proposition A.3.4.3, p. 486. For any two faces and their union the maps from
the singletons into the colimit coincide with the two routes through the union. -/
theorem face_colimit_transport {ι : Type} (D : {E : Finset ι // E.Nonempty} ⥤
    CochainComplex (ModuleCat.{0} Sh) ℕ) (a b : {E : Finset ι // E.Nonempty}) (u : a ⟶ b) :
    D.map u ≫ colimit.ι D b = colimit.ι D a :=
  colimit.w D u

end Masullo.ADI
