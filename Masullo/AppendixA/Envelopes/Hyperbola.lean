module

public import Masullo.AppendixA.Envelopes.ClassicalFibre
import Masullo.AppendixA.Envelopes.Hyperbola_Imports

/-! Complete, Appendix A.

ADI v1, §3.3.2. The hyperbola t,t⁻¹ and its rank-one difference powers. -/

public section
noncomputable section
namespace Masullo.ADI.Hyperbola
open Masullo.ADII (h qInt d)
open CategoryTheory
open scoped Classical Pointwise
local notation "S" => Polynomial ℤ
local notation "B" => MvPolynomial (Fin 1) S
local notation "A" => MvPolynomial (Fin 2) S
local notation "t₀" => (MvPolynomial.X (0 : Fin 1) : B)
local notation "R" => Localization.Away t₀
local notation "x" => (MvPolynomial.X (0 : Fin 2) : A)
local notation "y" => (MvPolynomial.X (1 : Fin 2) : A)
local notation "L" => Localization (scalarDenoms A)
local notation "loc" => algebraMap A L

section

private theorem hyperbola_nontrivial : Nontrivial R := by
  have ht : (t₀ : B) ≠ 0 := MvPolynomial.X_ne_zero _
  have hinj : Function.Injective (algebraMap B R) :=
    IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  exact ⟨⟨algebraMap B R 0, algebraMap B R 1, fun he ↦ zero_ne_one (hinj he)⟩⟩

/-- The augmentation `X ↦ t`, `Y ↦ t⁻¹`. -/
private def hyperbolaAug : A →ₐ[S] R :=
  MvPolynomial.aeval ![algebraMap B R t₀, IsLocalization.Away.invSelf t₀]

private theorem hyperbolaAug_x : hyperbolaAug x = algebraMap B R t₀ := by
  simp only [hyperbolaAug, MvPolynomial.aeval_X, Matrix.cons_val_zero]

private theorem hyperbolaAug_y : hyperbolaAug y = IsLocalization.Away.invSelf t₀ := by
  simp only [hyperbolaAug, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem hyperbolaAug_rename (p : B) :
    hyperbolaAug (MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin 2)) p) = algebraMap B R p := by
  have : hyperbolaAug.comp (MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin 2))) =
      IsScalarTower.toAlgHom S B R := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, IsScalarTower.coe_toAlgHom', Fin.fin_one_eq_zero i]
    exact hyperbolaAug_x
  exact DFunLike.congr_fun this p

private theorem hyperbolaAug_onto : Function.Surjective hyperbolaAug := by
  intro z
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t₀ z
  refine ⟨MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin 2)) a * y ^ n, ?_⟩
  rw [map_mul, map_pow, hyperbolaAug_rename, hyperbolaAug_y, ← ha, mul_assoc, ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private theorem hyperbolaAug_ker :
    Ideal.span {x*y-1} = RingHom.ker hyperbolaAug.toRingHom := by
  let K : Ideal A := Ideal.span {x*y-1}
  have hxy : Ideal.Quotient.mk K x * Ideal.Quotient.mk K y = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk K), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let φ₀ : B →ₐ[S] A ⧸ K := MvPolynomial.aeval fun _ ↦ Ideal.Quotient.mk K x
  have hφ₀ : φ₀ t₀ = Ideal.Quotient.mk K x := MvPolynomial.aeval_X _ _
  have hunit : IsUnit (φ₀ t₀) := by
    rw [hφ₀]
    exact IsUnit.of_mul_eq_one _ hxy
  let ψ : R →ₐ[S] A ⧸ K := IsLocalization.Away.liftAlgHom t₀ hunit
  have hψt : ψ (algebraMap B R t₀) = Ideal.Quotient.mk K x := by
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact hφ₀
  have hfact : ψ.comp hyperbolaAug = Ideal.Quotient.mkₐ S K := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    fin_cases i
    · exact (congrArg ψ hyperbolaAug_x).trans hψt
    · change ψ (hyperbolaAug y) = Ideal.Quotient.mk K y
      have h1 : ψ (algebraMap B R t₀) * ψ (hyperbolaAug y) = 1 := by
        rw [← map_mul, hyperbolaAug_y, IsLocalization.Away.mul_invSelf, map_one]
      rw [hψt] at h1
      calc ψ (hyperbolaAug y) = (Ideal.Quotient.mk K y * Ideal.Quotient.mk K x) *
            ψ (hyperbolaAug y) := by rw [mul_comm (Ideal.Quotient.mk K y), hxy, one_mul]
        _ = Ideal.Quotient.mk K y := by rw [mul_assoc, h1, mul_one]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    change hyperbolaAug (x*y-1) = 0
    rw [map_sub, map_mul, map_one, hyperbolaAug_x, hyperbolaAug_y,
      IsLocalization.Away.mul_invSelf, sub_self]
  · intro p hp
    have hz : hyperbolaAug p = 0 := hp
    change p ∈ K
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk S, ← hfact,
      AlgHom.comp_apply, hz, map_zero]

private theorem hyperbola_equation_ne_zero : (x*y-1 : A) ≠ 0 := by
  intro he
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : S))) he
  simp only [map_sub, map_mul, map_one, MvPolynomial.eval_X, mul_zero, zero_sub, map_zero,
    neg_eq_zero, one_ne_zero] at this

end

/-- Paper: Complete Definition A.3.3.9, p. 474. The ordered presentation of the Laurent line
sends X,Y to t,t⁻¹ and uses the single equation XY−1. -/
theorem exists_presentation : ∃ U : Presentation A R,
    U.ε x = algebraMap B R t₀ ∧ U.ε x * U.ε y = 1 ∧ List.ofFn U.equation = [x*y-1] ∧
    U.RegularEquations ∧ ∀ i : Fin 2, U.lambda.IsLine (MvPolynomial.X i) := by
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin 2)
  have : Nontrivial R := hyperbola_nontrivial
  let U : Presentation A R :=
    { lambda := Λ
      special := hs
      adams_q := fun n hn ↦ hq.adams_eq_pow hn
      flat := by infer_instance
      finiteType := by infer_instance
      smooth := Algebra.Smooth.comp S B R
      ε := hyperbolaAug
      onto := hyperbolaAug_onto
      arity := 1
      equation := fun _ ↦ x*y-1
      generates := by rw [Set.range_const]; exact hyperbolaAug_ker }
  have hl : List.ofFn U.equation = [x*y-1] := rfl
  refine ⟨U, hyperbolaAug_x, ?_, hl, ?_, hline⟩
  · change hyperbolaAug x * hyperbolaAug y = 1
    rw [hyperbolaAug_x, hyperbolaAug_y, IsLocalization.Away.mul_invSelf]
  rw [Presentation.RegularEquations, hl, RingTheory.Sequence.isRegular_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨(IsRegular.of_ne_zero hyperbola_equation_ne_zero).isSMulRegular, ?_⟩
  rw [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, Ideal.smul_eq_mul, Ideal.mul_top,
    hyperbolaAug_ker]
  exact (RingHom.ker_ne_top hyperbolaAug.toRingHom).symm

/-- Paper: Complete Definition A.3.3.9, p. 474. The two-variable toric presentation of the hyperbola. -/
@[expose] def presentation : PolynomialPresentation R :=
  ⟨2, exists_presentation.choose, exists_presentation.choose_spec.2.2.2.2⟩

/-- Paper: Complete Definition A.3.3.9, p. 474. The nth corrected power of XY−1. -/
@[expose] def symbol (n : ℕ) : L := presentation.data.power n (loc (x*y-1))

/-- Paper: Complete Definition A.3.3.9, p. 474. The index k ranges over 1, the positive X-powers
and the positive Y-powers, without duplicating the constant monomial. -/
@[expose] def beta : ℤ → A
  | .ofNat k => x ^ k
  | .negSucc k => y ^ (k+1)

section

private theorem presentation_spec :
    presentation.data.ε x = algebraMap B R t₀ ∧ presentation.data.ε x * presentation.data.ε y = 1 ∧
    List.ofFn presentation.data.equation = [x*y-1] ∧ presentation.data.RegularEquations ∧
    ∀ i : Fin 2, presentation.data.lambda.IsLine (MvPolynomial.X i) :=
  exists_presentation.choose_spec

private theorem arity_eq : presentation.data.arity = 1 := by
  have := congrArg List.length presentation_spec.2.2.1
  rw [List.length_ofFn] at this
  exact this

private theorem equation_eq (i : Fin presentation.data.arity) :
    presentation.data.equation i = (x*y-1 : A) := by
  have hm : presentation.data.equation i ∈ List.ofFn presentation.data.equation :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [presentation_spec.2.2.1] at hm
  exact List.mem_singleton.mp hm

private def index0 : Fin presentation.data.arity := ⟨0, by rw [arity_eq]; exact Nat.one_pos⟩

private theorem index_eq (i : Fin presentation.data.arity) : i = index0 :=
  Fin.ext (by have := i.isLt; have := arity_eq; simp only [index0]; omega)

private theorem isLine_x : presentation.data.lambda.IsLine x := presentation_spec.2.2.2.2 0

private theorem isLine_y : presentation.data.lambda.IsLine y := presentation_spec.2.2.2.2 1

private theorem isLine_xy : presentation.data.lambda.IsLine (x*y) :=
  isLine_x.mul presentation.data.special isLine_y

private theorem qInt_succ_ne_zero (n : ℕ) : qInt (n+1) ≠ 0 := by
  intro he
  have := congrArg (Polynomial.evalRingHom 1) he
  simp only [Masullo.ADII.qInt_eq_sum, map_sum, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    map_zero] at this
  omega

private theorem scalarDenoms_le : scalarDenoms A ≤ nonZeroDivisors A := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rw [MvPolynomial.algebraMap_eq]
  exact fun he ↦ qInt_succ_ne_zero n (MvPolynomial.C_injective _ _ (he.trans MvPolynomial.C_0.symm))

private theorem loc_injective : Function.Injective loc :=
  IsLocalization.injective L scalarDenoms_le

private theorem loc_ne_zero {a : A} (ha : a ≠ 0) : loc a ≠ 0 :=
  fun he ↦ ha (loc_injective (he.trans (map_zero loc).symm))

private theorem jackson_eq_of {i : Fin 2} {b c : A}
    (hc : MvPolynomial.C h * MvPolynomial.X i * c = Masullo.ADII.jacksonShift i b - b) :
    Masullo.ADII.jacksonPolynomial i b = c := by
  have hne : (MvPolynomial.C h * MvPolynomial.X i : A) ≠ 0 :=
    mul_ne_zero (fun he ↦ by
      have := MvPolynomial.C_injective _ _ (he.trans MvPolynomial.C_0.symm)
      exact Polynomial.X_sub_C_ne_zero 1 this) (MvPolynomial.X_ne_zero _)
  exact mul_left_cancel₀ hne ((Masullo.ADII.jacksonPolynomial_difference i b).trans hc.symm)

private theorem jackson_x_equation :
    Masullo.ADII.jacksonPolynomial (0 : Fin 2) (x*y-1) = y := by
  refine jackson_eq_of ?_
  simp only [Masullo.ADII.jacksonShift, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
    ↓reduceIte, Fin.isValue, h, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  ring

/-- Clearing the q-factorial: `[n]! eₙ = ∏_{i<n} (XY − qⁱ)`. -/
private theorem factorial_symbol (n : ℕ) :
    loc (algebraMap S A (d n)) * symbol n =
      ∏ i ∈ Finset.range n, loc (x*y - algebraMap S A Polynomial.X ^ i) := by
  have := presentation.data.power_sub_lines 1 (x*y) presentation.data.special.isLine_one
    isLine_xy n
  have h2 : loc (algebraMap S A (d n)) * symbol n =
      ∏ i ∈ Finset.range n, loc (x*y - algebraMap S A Polynomial.X ^ i * 1) := this
  simpa only [mul_one] using h2

private theorem factor_ne_zero (i : ℕ) : (x*y - algebraMap S A Polynomial.X ^ i : A) ≠ 0 := by
  intro he
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : S))) he
  simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_C, mul_zero, zero_sub, map_zero, neg_eq_zero] at this
  exact pow_ne_zero i Polynomial.X_ne_zero this

end

section

private theorem exists_laurentChart : ∃ g : Chart S R 1, ∀ p, g.map p = algebraMap B R p :=
  ⟨{ tower := inferInstance
     flatBase := inferInstance
     smooth := Algebra.Smooth.comp S B R
     map := IsScalarTower.toAlgHom S B R
     etale := RingHom.etale_algebraMap.mpr inferInstance }, fun _ ↦ rfl⟩

end

section

/-- The chosen presentation, with its ambient ring syntactically `A`. -/
private def U₀ : Presentation A R := exists_presentation.choose

private theorem equation_eq' (i : Fin U₀.arity) : U₀.equation i = x*y-1 := equation_eq i

private def idx : Fin U₀.arity := index0

private theorem idx_eq (i : Fin U₀.arity) : i = idx := index_eq i

private theorem mixed_eq (ν : Fin U₀.arity → ℕ) : U₀.mixed ν = symbol (ν idx) := by
  rw [Presentation.mixed, Fintype.prod_eq_single idx (fun i hi ↦ absurd (idx_eq i) hi),
    equation_eq']
  rfl

private theorem sum_eq (ν : Fin U₀.arity → ℕ) : ∑ i, ν i = ν idx :=
  Fintype.sum_eq_single idx (fun i hi ↦ absurd (idx_eq i) hi)

private theorem d_succ' (n : ℕ) : d (n+1) = d n * qInt (n+1) := by
  rw [Masullo.ADII.d_eq_prod, Finset.prod_range_succ, ← Masullo.ADII.d_eq_prod]

/-- The recurrence `W eₙ = [n+1] eₙ₊₁ + qⁿ eₙ` of (3.3.20). -/
private theorem xy_symbol (n : ℕ) :
    loc (x*y) * symbol n = loc (algebraMap S A (qInt (n+1))) * symbol (n+1) +
      loc (algebraMap S A Polynomial.X ^ n) * symbol n := by
  have h1 := factorial_symbol (n+1)
  rw [Finset.prod_range_succ, ← factorial_symbol n, d_succ', map_mul, map_mul] at h1
  have hu := factorial_unit A n
  apply hu.mul_left_cancel
  linear_combination h1.symm - loc (algebraMap S A (d n)) * symbol n *
    (map_sub loc (x*y) (algebraMap S A Polynomial.X ^ n))

private theorem beta_natCast (m : ℕ) : beta (m : ℤ) = x ^ m := rfl

private theorem beta_negSucc (m : ℕ) : beta (Int.negSucc m) = y ^ (m+1) := rfl

private theorem beta_neg (m : ℕ) : beta (-(m : ℤ)) = y ^ m := by
  cases m with
  | zero => exact (pow_zero x).trans (pow_zero y).symm
  | succ m => exact beta_negSucc m

/-- The S-span of the elements βₖ eₙ with n ≥ N. -/
private def Fspan (N : ℕ) : Submodule S L :=
  Submodule.span S {z | ∃ (k : ℤ) (n : ℕ), N ≤ n ∧ z = loc (beta k) * symbol n}

private theorem gen_mem {N : ℕ} (k : ℤ) {n : ℕ} (hn : N ≤ n) :
    loc (beta k) * symbol n ∈ Fspan N :=
  Submodule.subset_span ⟨k, n, hn, rfl⟩

private theorem loc_algebraMap_mul (s : S) (z : L) : loc (algebraMap S A s) * z = s • z := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S A L]

/-- Multiplying a generator by `W` stays in the span. -/
private theorem xy_gen_mem {N : ℕ} (b : A) {n : ℕ} (hn : N ≤ n) (k : ℤ) (hb : b = beta k) :
    loc (b * (x*y)) * symbol n ∈ Fspan N := by
  rw [map_mul, mul_assoc, xy_symbol, mul_add, ← mul_assoc, ← mul_assoc,
    mul_comm (loc b), mul_comm (loc b), mul_assoc, mul_assoc, loc_algebraMap_mul, ← map_pow,
    loc_algebraMap_mul, hb]
  exact add_mem (Submodule.smul_mem _ _ (gen_mem k (by omega)))
    (Submodule.smul_mem _ _ (gen_mem k hn))

private theorem x_gen_mem {N : ℕ} (k : ℤ) {n : ℕ} (hn : N ≤ n) :
    loc x * (loc (beta k) * symbol n) ∈ Fspan N := by
  rw [← mul_assoc, ← map_mul]
  rcases k with m | m
  · have : x * beta (Int.ofNat m) = beta ((m+1 : ℕ) : ℤ) := (pow_succ' x m).symm
    rw [this]
    exact gen_mem _ hn
  · have : x * beta (Int.negSucc m) = beta (-(m : ℤ)) * (x*y) := by
      rw [beta_negSucc, beta_neg]; ring
    rw [this]
    exact xy_gen_mem _ hn _ rfl

private theorem y_gen_mem {N : ℕ} (k : ℤ) {n : ℕ} (hn : N ≤ n) :
    loc y * (loc (beta k) * symbol n) ∈ Fspan N := by
  rw [← mul_assoc, ← map_mul]
  rcases k with m | m
  · cases m with
    | zero =>
      have : y * beta (Int.ofNat 0) = beta (Int.negSucc 0) := by
        rw [beta_negSucc]; exact (mul_one y).trans (pow_one y).symm
      rw [this]
      exact gen_mem _ hn
    | succ m =>
      have : y * beta (Int.ofNat (m+1)) = beta (m : ℤ) * (x*y) := by
        rw [beta_natCast]; exact (show y * x ^ (m+1) = x ^ m * (x*y) by ring)
      rw [this]
      exact xy_gen_mem _ hn _ rfl
  · have : y * beta (Int.negSucc m) = beta (Int.negSucc (m+1)) := by
      rw [beta_negSucc, beta_negSucc]; ring
    rw [this]
    exact gen_mem _ hn

private theorem var_mul_mem {N : ℕ} (i : Fin 2) {z : L} (hz : z ∈ Fspan N) :
    loc (MvPolynomial.X i) * z ∈ Fspan N := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, n, hn, rfl⟩ := hz
    fin_cases i
    · exact x_gen_mem k hn
    · exact y_gen_mem k hn
  | zero => rw [mul_zero]; exact zero_mem _
  | add z w _ _ hz hw => rw [mul_add]; exact add_mem hz hw
  | smul s z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hz

private theorem mul_mem_Fspan {N : ℕ} (a : A) : ∀ z ∈ Fspan N, loc a * z ∈ Fspan N := by
  induction a using MvPolynomial.induction_on with
  | C s =>
    intro z hz
    rw [← MvPolynomial.algebraMap_eq, loc_algebraMap_mul]
    exact Submodule.smul_mem _ _ hz
  | add p q hp hq => intro z hz; rw [map_add, add_mul]; exact add_mem (hp z hz) (hq z hz)
  | mul_X p i hp =>
    intro z hz
    rw [map_mul, mul_comm (loc p), mul_assoc]
    exact var_mul_mem i (hp z hz)

end

section

/-- Over a domain, a family is independent once nonzero scalar multiples of it are. -/
private theorem linIndep_of_smul {ι M : Type*} [AddCommGroup M] [Module S M] (v : ι → M)
    (c : ι → S) (hc : ∀ i, c i ≠ 0) (hv : LinearIndependent S fun i ↦ c i • v i) :
    LinearIndependent S v := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
  have key := linearIndependent_iff'.mp hv s (fun j ↦ g j * ∏ k ∈ s.erase j, c k) ?_ i hi
  · exact (mul_eq_zero.mp key).resolve_right (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc k)
  · calc ∑ j ∈ s, (g j * ∏ k ∈ s.erase j, c k) • c j • v j
          = ∑ j ∈ s, (∏ k ∈ s, c k) • g j • v j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [smul_smul, smul_smul, ← Finset.mul_prod_erase s c hj]
            ring_nf
      _ = 0 := by rw [← Finset.smul_sum, hg, smul_zero]

/-- The univariate numerators `∏_{i<n} (W − qⁱ)`. -/
private def numer (n : ℕ) : Polynomial S :=
  ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (Polynomial.X ^ i))

private theorem numer_degree (n : ℕ) : (numer n).degree = (n : WithBot ℕ) := by
  rw [numer, Polynomial.degree_prod]
  simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]

private def numerSeq : Polynomial.Sequence S := ⟨numer, numer_degree⟩

/-- The extra power of W coming from the Y-powers. -/
private def wexp : ℤ → ℕ
  | .ofNat _ => 0
  | .negSucc m => m + 1

private theorem numer_shift_indep (k : ℤ) :
    LinearIndependent S fun n : ℕ ↦ Polynomial.X ^ wexp k * numer n := by
  have hker : LinearMap.ker (LinearMap.mulLeft S (Polynomial.X ^ wexp k : Polynomial S)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (pow_ne_zero _ Polynomial.X_ne_zero))
  exact numerSeq.linearIndependent.map' _ hker

/-- Send X ↦ T and Y ↦ W T⁻¹, so that XY ↦ W. -/
private def toLaurent : A →ₐ[S] LaurentPolynomial (Polynomial S) :=
  MvPolynomial.aeval ![LaurentPolynomial.T 1,
    LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (-1)]

private theorem toLaurent_x : toLaurent x = LaurentPolynomial.T 1 := by
  simp only [toLaurent, MvPolynomial.aeval_X, Matrix.cons_val_zero]

private theorem toLaurent_y :
    toLaurent y = LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (-1) := by
  simp only [toLaurent, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem toLaurent_xy : toLaurent (x*y) = LaurentPolynomial.C Polynomial.X := by
  rw [map_mul, toLaurent_x, toLaurent_y, mul_left_comm, ← LaurentPolynomial.T_add,
    add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

private theorem toLaurent_scalar (s : S) :
    toLaurent (algebraMap S A s) = LaurentPolynomial.C (Polynomial.C s) := by
  rw [AlgHom.commutes, LaurentPolynomial.algebraMap_apply, Polynomial.algebraMap_eq]

private theorem toLaurent_prod (n : ℕ) :
    toLaurent (∏ i ∈ Finset.range n, (x*y - algebraMap S A Polynomial.X ^ i)) =
      LaurentPolynomial.C (numer n) := by
  simp only [map_prod, map_sub, map_pow, toLaurent_xy, toLaurent_scalar, numer]

private theorem toLaurent_beta (k : ℤ) :
    toLaurent (beta k) = LaurentPolynomial.C (Polynomial.X ^ wexp k) * LaurentPolynomial.T k := by
  rcases k with m | m
  · rw [show beta (Int.ofNat m) = x ^ m from rfl, map_pow, toLaurent_x, LaurentPolynomial.T_pow,
      mul_one, show wexp (Int.ofNat m) = 0 from rfl, pow_zero, map_one, one_mul]
    rfl
  · rw [beta_negSucc, map_pow, toLaurent_y, mul_pow, LaurentPolynomial.T_pow, ← map_pow,
      show wexp (Int.negSucc m) = m + 1 from rfl]
    congr 2
    rw [Int.negSucc_eq]
    push_cast
    ring

/-- The polynomial family βₖ ∏_{i<n} (XY − qⁱ). -/
private def numerFamily (i : ℤ × ℕ) : A :=
  beta i.1 * ∏ j ∈ Finset.range i.2, (x*y - algebraMap S A Polynomial.X ^ j)

private def coeffMap : A →ₗ[S] (ℤ →₀ Polynomial S) :=
  (AddMonoidAlgebra.coeffLinearEquiv S).toLinearMap ∘ₗ toLaurent.toLinearMap

private theorem coeffMap_numerFamily (i : ℤ × ℕ) :
    coeffMap (numerFamily i) = Finsupp.single i.1 (Polynomial.X ^ wexp i.1 * numer i.2) := by
  simp only [coeffMap, numerFamily, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_mul, toLaurent_beta, toLaurent_prod, LinearEquiv.coe_toLinearMap]
  rw [mul_comm, ← mul_assoc, ← map_mul, mul_comm (numer i.2), ← LaurentPolynomial.single_eq_C_mul_T]
  rfl

private theorem numerFamily_indep : LinearIndependent S numerFamily := by
  have h1 := Finsupp.linearIndependent_single
    (fun (k : ℤ) (n : ℕ) ↦ Polynomial.X ^ wexp k * numer n) numer_shift_indep
  have h2 := h1.comp (Equiv.sigmaEquivProd ℤ ℕ).symm (Equiv.injective _)
  refine LinearIndependent.of_comp coeffMap ?_
  convert h2 using 1
  funext i
  exact coeffMap_numerFamily i

private theorem d_ne_zero (n : ℕ) : d n ≠ 0 := by
  rw [Masullo.ADII.d_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ qInt_succ_ne_zero i

end

/-- Paper: Complete Lemma A.3.3.10, p. 474. The displayed monomials times the rank-one symbols
are independent over the base. -/
theorem basis_independent : LinearIndependent S (fun i : ℤ × ℕ ↦ loc (beta i.1) * symbol i.2) := by
  refine linIndep_of_smul _ (fun i ↦ d i.2) (fun i ↦ d_ne_zero i.2) ?_
  have hfam : (fun i : ℤ × ℕ ↦ d i.2 • (loc (beta i.1) * symbol i.2)) =
      (IsScalarTower.toAlgHom S A L).toLinearMap ∘ numerFamily := by
    funext i
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
      numerFamily, map_mul, map_prod]
    rw [← loc_algebraMap_mul, mul_left_comm, factorial_symbol]
  rw [hfam]
  refine numerFamily_indep.map' _ (LinearMap.ker_eq_bot.mpr ?_)
  exact loc_injective

/-- Paper: Complete Lemma A.3.3.10, p. 474. The S-span cut off at n=N is exactly the degree-N tail. -/
theorem tail_eq (N : ℕ) : ((presentation.data.tail N).map presentation.data.mixedSpan.subtype).restrictScalars S =
    Submodule.span S {z | ∃ (k : ℤ) (n : ℕ), N ≤ n ∧ z = loc (beta k) * symbol n} := by
  change ((U₀.tail N).map U₀.mixedSpan.subtype).restrictScalars S = Fspan N
  apply le_antisymm
  · rintro z hz
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp ((Submodule.restrictScalars_mem _ _ _).mp hz)
    clear hz
    show (c : L) ∈ Fspan N
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨ν, hν, rfl⟩ := hc
      have hν' : N ≤ ν idx := (sum_eq ν) ▸ hν
      have : (U₀.generator ν : L) = loc (beta 0) * symbol (ν idx) := by
        rw [show beta 0 = 1 from pow_zero x, map_one, one_mul]
        exact mixed_eq ν
      exact this ▸ gen_mem 0 hν'
    | zero => exact zero_mem _
    | add c d _ _ hc hd => exact add_mem hc hd
    | smul a c _ hc =>
      have : ((a • c : U₀.mixedSpan) : L) = loc a * (c : L) := Algebra.smul_def _ _
      exact this ▸ mul_mem_Fspan a _ hc
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, n, hn, rfl⟩
    let ν : Fin U₀.arity → ℕ := fun _ ↦ n
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, Submodule.mem_map]
    refine ⟨(beta k : A) • U₀.generator ν, ?_, ?_⟩
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, ?_, rfl⟩)
      change N ≤ ∑ i, ν i
      rw [sum_eq]
      exact hn
    · rw [Submodule.subtype_apply, Submodule.coe_smul, Algebra.smul_def]
      change loc (beta k) * U₀.mixed ν = _
      rw [mixed_eq]

section

private theorem d_mem (n : ℕ) : algebraMap S A (d n) ∈ scalarDenoms A := by
  rw [Masullo.ADII.d_eq_prod, map_prod]
  exact Submonoid.prod_mem _ fun i _ ↦ Submonoid.subset_closure ⟨i, rfl⟩

/-- The numerator `∏_{i<n} (W − qⁱ)` of `eₙ`, with `W = XY`. -/
private def numerA (n : ℕ) : A := ∏ i ∈ Finset.range n, (x*y - algebraMap S A Polynomial.X ^ i)

private theorem factorial_symbol' (n : ℕ) : loc (algebraMap S A (d n)) * symbol n = loc (numerA n) := by
  rw [factorial_symbol, numerA, map_prod]

private theorem symbol_eq_mk' (n : ℕ) :
    symbol n = IsLocalization.mk' L (numerA n) (⟨_, d_mem n⟩ : scalarDenoms A) := by
  rw [IsLocalization.eq_mk'_iff_mul_eq, mul_comm]
  exact factorial_symbol' n

private theorem shift_x_xy :
    Masullo.ADII.jacksonShift (0 : Fin 2) (x*y) = MvPolynomial.C Polynomial.X * (x*y) := by
  simp only [Masullo.ADII.jacksonShift, map_mul, MvPolynomial.aeval_X, ↓reduceIte, Fin.isValue,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  ring

private theorem shift_y_xy :
    Masullo.ADII.jacksonShift (1 : Fin 2) (x*y) = MvPolynomial.C Polynomial.X * (x*y) := by
  simp only [Masullo.ADII.jacksonShift, map_mul, MvPolynomial.aeval_X, ↓reduceIte, Fin.isValue,
    Fin.zero_eq_one_iff, OfNat.ofNat_ne_one]
  ring

/-- Substituting `qW` for `W` in the product: `∇ᵢ ∏_{k≤n} (W − qᵏ) = [n+1] v ∏_{k<n} (W − qᵏ)`,
where `Xᵢ v = W`. -/
private theorem jackson_numer (i : Fin 2) (v : A) (hW : MvPolynomial.X i * v = x*y)
    (hs : Masullo.ADII.jacksonShift i (x*y) = MvPolynomial.C Polynomial.X * (x*y)) (n : ℕ) :
    Masullo.ADII.jacksonPolynomial i (numerA (n+1)) =
      algebraMap S A (qInt (n+1)) * v * numerA n := by
  refine jackson_eq_of ?_
  have hshift : Masullo.ADII.jacksonShift i (numerA (n+1)) = ∏ k ∈ Finset.range (n+1),
      (MvPolynomial.C Polynomial.X * (x*y) - MvPolynomial.C Polynomial.X ^ k) := by
    simp only [numerA, map_prod, map_sub, map_pow, hs, AlgHom.commutes]
    simp only [MvPolynomial.algebraMap_eq]
  have hq : ∏ k ∈ Finset.range n,
      (MvPolynomial.C Polynomial.X * (x*y) - MvPolynomial.C Polynomial.X ^ (k+1) : A) =
      MvPolynomial.C Polynomial.X ^ n * numerA n := by
    rw [show (MvPolynomial.C Polynomial.X ^ n : A) =
        ∏ _k ∈ Finset.range n, MvPolynomial.C Polynomial.X by
      rw [Finset.prod_const, Finset.card_range], numerA, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [MvPolynomial.algebraMap_eq]
    ring
  have hh : MvPolynomial.C (qInt (n+1)) * MvPolynomial.C h =
      (MvPolynomial.C Polynomial.X ^ (n+1) - 1 : A) := by
    rw [← map_mul, Masullo.ADII.qInt_eq_sum, h, geom_sum_mul, map_sub, map_pow, map_one]
  rw [hshift, Finset.prod_range_succ', hq, show numerA (n+1) =
    numerA n * (x*y - algebraMap S A Polynomial.X ^ n) from Finset.prod_range_succ _ n,
    MvPolynomial.algebraMap_eq]
  linear_combination (numerA n * MvPolynomial.C (qInt (n+1)) * MvPolynomial.C h) * hW +
    (numerA n * (x*y)) * hh

/-- Paper's route for Lemma 3.3.9: differentiate the numerator of `eₙ₊₁`. -/
private theorem derivative_direct (i : Fin 2) (v : A) (hW : MvPolynomial.X i * v = x*y)
    (hs : Masullo.ADII.jacksonShift i (x*y) = MvPolynomial.C Polynomial.X * (x*y)) (n : ℕ) :
    localPartial i (symbol (n+1)) = loc v * symbol n := by
  rw [symbol_eq_mk' (n+1), localPartial_fraction, jackson_numer i v hW hs n,
    IsLocalization.mk'_eq_iff_eq_mul]
  have hf := factorial_symbol' n
  simp only [d_succ', map_mul]
  linear_combination (-(loc v * loc (algebraMap S A (qInt (n+1))))) * hf

end

/-- Paper: Complete Lemma A.3.3.10, p. 474. The two ambient derivatives of eₙ₊₁. -/
theorem derivatives (n : ℕ) :
    localPartial (0 : Fin 2) (symbol (n+1)) = loc y * symbol n ∧
    localPartial (1 : Fin 2) (symbol (n+1)) = loc x * symbol n := by
  constructor
  · exact derivative_direct 0 y rfl shift_x_xy n
  · exact derivative_direct 1 x (mul_comm _ _) shift_y_xy n

section

private theorem qInt_zero' : qInt 0 = 0 := by
  rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_zero]

private theorem qInt_add' (a b : ℕ) : qInt (a + b) = qInt a + Polynomial.X ^ a * qInt b := by
  simp only [Masullo.ADII.qInt_eq_sum, Finset.sum_range_add, Finset.mul_sum, pow_add]

private theorem qInt_mul_h (n : ℕ) : qInt n * h = Polynomial.X ^ n - 1 := by
  rw [Masullo.ADII.qInt_eq_sum, h, geom_sum_mul]

private theorem choose_two_succ (k : ℕ) : (k+1).choose 2 = k.choose 2 + k := by
  have := Nat.choose_succ_succ' k 1
  simp only [Nat.choose_one_right, Nat.reduceAdd] at this
  omega

/-- The q-multinomial `[i+j−k]!/([k]![i−k]![j−k]!)` of (3.3.21). -/
private def mult (i j k : ℕ) : S := gaussian (i+j-k) k * gaussian (i+j-2*k) (i-k)

private theorem mult_clear (k a b : ℕ) :
    mult (k+a) (k+b) k * (d k * d a * d b) = d (k+a+b) := by
  have h1 := gaussian_mul_factorials (n := k+a+b) (j := k) (by omega)
  have h2 := gaussian_mul_factorials (n := a+b) (j := a) (by omega)
  rw [show k+a+b-k = a+b by omega] at h1
  rw [show a+b-a = b by omega] at h2
  rw [mult, show k+a+(k+b)-k = k+a+b by omega, show k+a+(k+b)-2*k = a+b by omega,
    show k+a-k = a by omega]
  linear_combination gaussian (k+a+b) k * d k * h2 + h1

/-- The coefficients of (3.3.21), extended by zero outside `k ≤ min i j`. -/
private def coef (i j k : ℕ) : S :=
  if k ≤ i ∧ k ≤ j then Polynomial.X ^ k.choose 2 * mult i j k else 0

private theorem coef_main (k₀ a b : ℕ) :
    qInt (k₀+1+a+1) * coef (k₀+1+a+1) (k₀+1+b) (k₀+1) =
      coef (k₀+1+a) (k₀+1+b) (k₀+1) * qInt (k₀+1+a+b+1) +
        coef (k₀+1+a) (k₀+1+b) k₀ * Polynomial.X ^ (k₀+1+a) * qInt (b+1) := by
  have e1 := mult_clear (k₀+1) (a+1) b
  have e0 := mult_clear (k₀+1) a b
  have e2 := mult_clear k₀ (a+1) (b+1)
  rw [show k₀+1+(a+1) = k₀+1+a+1 by omega, show k₀+1+a+1+b = k₀+1+a+b+1 by omega] at e1
  rw [show k₀+(a+1) = k₀+1+a by omega, show k₀+(b+1) = k₀+1+b by omega,
    show k₀+1+a+(b+1) = k₀+1+a+b+1 by omega] at e2
  rw [coef, coef, coef, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    choose_two_succ, pow_add]
  have hD : d (k₀+1) * d (a+1) * d b ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact d_ne_zero _
  apply mul_right_cancel₀ hD
  rw [d_succ' k₀, d_succ' a] at e1 ⊢
  rw [d_succ' k₀] at e0
  rw [d_succ' a, d_succ' b] at e2
  rw [d_succ' (k₀+1+a+b)] at e1 e2
  have qa := qInt_add' (a+1) (k₀+1)
  rw [show a+1+(k₀+1) = k₀+1+a+1 by omega] at qa
  linear_combination (qInt (k₀+1+a+1) * (Polynomial.X ^ k₀.choose 2 * Polynomial.X ^ k₀)) * e1 -
    (Polynomial.X ^ k₀.choose 2 * Polynomial.X ^ k₀ * qInt (k₀+1+a+b+1) * qInt (a+1)) * e0 -
    (Polynomial.X ^ k₀.choose 2 * Polynomial.X ^ (k₀+1+a) * qInt (k₀+1)) * e2 +
    (Polynomial.X ^ k₀.choose 2 * Polynomial.X ^ k₀ * d (k₀+1+a+b) * qInt (k₀+1+a+b+1)) * qa

private theorem coef_eq_zero {i j k : ℕ} (h : ¬ (k ≤ i ∧ k ≤ j)) : coef i j k = 0 := ite_eq_right h

private theorem coef_zero_zero (j : ℕ) : coef 0 j 0 = 1 := by
  have e := mult_clear 0 0 j
  simp only [zero_add, Masullo.ADII.d_zero, one_mul] at e
  rw [coef, ite_eq_left ⟨le_rfl, Nat.zero_le j⟩, Nat.choose_zero_succ, pow_zero, one_mul]
  exact mul_right_cancel₀ (d_ne_zero j) (e.trans (one_mul _).symm)

private theorem coef_k0 (a b : ℕ) :
    qInt (a+1) * coef (a+1) b 0 = coef a b 0 * qInt (a+b+1) := by
  have e1 := mult_clear 0 (a+1) b
  have e0 := mult_clear 0 a b
  simp only [zero_add, Masullo.ADII.d_zero, one_mul] at e1 e0
  rw [show a+1+b = a+b+1 by omega] at e1
  rw [coef, coef, ite_eq_left ⟨Nat.zero_le _, Nat.zero_le _⟩, ite_eq_left ⟨Nat.zero_le _, Nat.zero_le _⟩,
    Nat.choose_zero_succ, pow_zero, one_mul, one_mul]
  have hD : d a * d b ≠ 0 := mul_ne_zero (d_ne_zero a) (d_ne_zero b)
  apply mul_right_cancel₀ hD
  rw [d_succ' a] at e1
  rw [d_succ' (a+b)] at e1
  linear_combination e1 - qInt (a+b+1) * e0

private theorem coef_edge (k₀ b : ℕ) :
    qInt (k₀+1) * coef (k₀+1) (k₀+1+b) (k₀+1) =
      coef k₀ (k₀+1+b) k₀ * Polynomial.X ^ k₀ * qInt (b+1) := by
  have e1 := mult_clear (k₀+1) 0 b
  have e2 := mult_clear k₀ 0 (b+1)
  simp only [add_zero, Masullo.ADII.d_zero, mul_one] at e1 e2
  rw [show k₀+(b+1) = k₀+1+b by omega] at e2
  rw [coef, coef, ite_eq_left ⟨le_rfl, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, choose_two_succ,
    pow_add]
  have hD : d k₀ * d b ≠ 0 := mul_ne_zero (d_ne_zero k₀) (d_ne_zero b)
  apply mul_right_cancel₀ hD
  rw [d_succ' k₀] at e1
  rw [d_succ' b] at e2
  linear_combination (Polynomial.X ^ k₀.choose 2 * Polynomial.X ^ k₀) * e1 -
    (Polynomial.X ^ k₀.choose 2 * Polynomial.X ^ k₀) * e2

/-- The recursion satisfied by the coefficients, one Gaussian step at a time. -/
private theorem coef_step (i j k : ℕ) (hk : k ≤ i+1) :
    qInt (i+1) * coef (i+1) j k = coef i j k * qInt (i+j+1-k) +
      (if k = 0 then 0 else coef i j (k-1) * Polynomial.X ^ i * qInt (j+1-k)) := by
  by_cases hj : k ≤ j
  · rcases Nat.lt_or_ge i k with hik | hik
    · obtain rfl : k = i + 1 := by omega
      obtain ⟨b, rfl⟩ : ∃ b, j = i + 1 + b := ⟨j - (i+1), by omega⟩
      rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, show i+1+b+1-(i+1) = b+1 by omega,
        coef_eq_zero (i := i) (j := i+1+b) (k := i+1) (by omega), zero_mul, zero_add]
      exact coef_edge i b
    · obtain ⟨a, rfl⟩ : ∃ a, i = k + a := ⟨i - k, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, j = k + b := ⟨j - k, by omega⟩
      cases k with
      | zero =>
        simp only [zero_add, Nat.sub_zero, ↓reduceIte, add_zero]
        exact coef_k0 a b
      | succ k₀ =>
        rw [ite_eq_right (Nat.succ_ne_zero k₀), Nat.add_sub_cancel,
          show k₀+1+a+(k₀+1+b)+1-(k₀+1) = k₀+1+a+b+1 by omega,
          show k₀+1+b+1-(k₀+1) = b+1 by omega]
        exact coef_main k₀ a b
  · rw [coef_eq_zero (by omega), coef_eq_zero (by omega), mul_zero, zero_mul, zero_add]
    split_ifs with h0
    · rfl
    · by_cases hk1 : k - 1 ≤ j
      · rw [show j + 1 - k = 0 by omega, qInt_zero', mul_zero]
      · rw [coef_eq_zero (by omega), zero_mul, zero_mul]

/-- One application of the recursion to a summand of the product. -/
private theorem shift_term {Lr : Type*} [CommRing Lr] (σ : S →+* Lr) (X Y : Lr) (E : ℕ → Lr)
    (hrec : ∀ n, σ (qInt (n+1)) * E (n+1) = (Y - σ Polynomial.X ^ n * X) * E n)
    (i j k : ℕ) (hk : k ≤ i) :
    (σ h * X) ^ k * σ (coef i j k) * ((Y - σ Polynomial.X ^ i * X) * E (i+j-k)) =
      (σ h * X) ^ k * σ (coef i j k * qInt (i+j+1-k)) * E (i+1+j-k) +
        (σ h * X) ^ (k+1) * σ (coef i j k * Polynomial.X ^ i * qInt (j-k)) * E (i+j-k) := by
  by_cases hkj : k ≤ j
  · obtain ⟨a, rfl⟩ : ∃ a, i = k + a := ⟨i - k, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = k + b := ⟨j - k, by omega⟩
    rw [show k+a+(k+b)-k = k+a+b by omega, show k+a+(k+b)+1-k = k+a+b+1 by omega,
      show k+a+1+(k+b)-k = k+a+b+1 by omega, show k+b-k = b by omega]
    have hr := hrec (k+a+b)
    have hh := congrArg σ (qInt_mul_h b)
    rw [map_mul, map_sub, map_pow, map_one] at hh
    simp only [map_mul, map_pow]
    linear_combination (-((σ h * X) ^ k * σ (coef (k+a) (k+b) k))) * hr -
      ((σ h * X) ^ k * σ (coef (k+a) (k+b) k) * X * σ Polynomial.X ^ (k+a) * E (k+a+b)) * hh
  · simp only [coef_eq_zero (show ¬ (k ≤ i ∧ k ≤ j) by omega), zero_mul, map_zero, mul_zero,
      zero_mul, add_zero]

/-- The product formula (3.3.21) for any sequence with the recursion of a corrected power
of `Y−X`, with coefficients extended by zero. -/
private theorem prod_formula {Lr : Type*} [CommRing Lr] (σ : S →+* Lr) (X Y : Lr) (E : ℕ → Lr)
    (h0 : E 0 = 1)
    (hrec : ∀ n, σ (qInt (n+1)) * E (n+1) = (Y - σ Polynomial.X ^ n * X) * E n)
    (hu : ∀ n, IsUnit (σ (qInt (n+1)))) (j i : ℕ) :
    E i * E j = ∑ k ∈ Finset.range (i+1), (σ h * X) ^ k * σ (coef i j k) * E (i+j-k) := by
  induction i with
  | zero =>
    rw [h0, one_mul, Finset.sum_range_one, pow_zero, one_mul, coef_zero_zero, map_one, one_mul,
      zero_add, Nat.sub_zero]
  | succ i ih =>
    apply (hu i).mul_left_cancel
    rw [← mul_assoc, hrec i, mul_assoc, ih, Finset.mul_sum]
    have hL : ∀ k ∈ Finset.range (i+1), (Y - σ Polynomial.X ^ i * X) *
        ((σ h * X) ^ k * σ (coef i j k) * E (i+j-k)) =
        (σ h * X) ^ k * σ (coef i j k * qInt (i+j+1-k)) * E (i+1+j-k) +
          (σ h * X) ^ (k+1) * σ (coef i j k * Polynomial.X ^ i * qInt (j-k)) * E (i+j-k) := by
      intro k hk
      rw [mul_left_comm]
      exact shift_term σ X Y E hrec i j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [Finset.sum_congr rfl hL, Finset.sum_add_distrib, Finset.mul_sum]
    have hsplit : ∀ k ∈ Finset.range (i+1+1), σ (qInt (i+1)) *
        ((σ h * X) ^ k * σ (coef (i+1) j k) * E (i+1+j-k)) =
        (σ h * X) ^ k * σ (coef i j k * qInt (i+j+1-k)) * E (i+1+j-k) +
        (σ h * X) ^ k * σ (if k = 0 then 0 else coef i j (k-1) * Polynomial.X ^ i * qInt (j+1-k)) *
          E (i+1+j-k) := by
      intro k hk
      have := coef_step i j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [← add_mul, ← mul_add, ← map_add, ← this, map_mul]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ _ (i+1),
      coef_eq_zero (i := i) (j := j) (k := i+1) (by omega), zero_mul, map_zero, mul_zero,
      zero_mul, add_zero, Finset.sum_range_succ' _ (i+1), ite_eq_left rfl, map_zero, mul_zero,
      zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, show j+1-(k+1) = j-k by omega,
      show i+1+j-(k+1) = i+j-k by omega]

/-- The product formula over the printed range `k ≤ min i j`. -/
private theorem prod_formula' {Lr : Type*} [CommRing Lr] (σ : S →+* Lr) (X Y : Lr) (E : ℕ → Lr)
    (h0 : E 0 = 1)
    (hrec : ∀ n, σ (qInt (n+1)) * E (n+1) = (Y - σ Polynomial.X ^ n * X) * E n)
    (hu : ∀ n, IsUnit (σ (qInt (n+1)))) (i j : ℕ) :
    E i * E j = ∑ k ∈ Finset.range (min i j + 1), (σ h * X) ^ k *
      σ (Polynomial.X ^ (k.choose 2) * gaussian (i+j-k) k * gaussian (i+j-2*k) (i-k)) *
        E (i+j-k) := by
  rw [prod_formula σ X Y E h0 hrec hu j i]
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : min i j + 1 ≤ i + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [coef, ite_eq_left ⟨by omega, by omega⟩, mult]
    simp only [mul_assoc]
  · intro k hk1 hk
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_range, not_lt] at hk
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [coef_eq_zero (by omega), map_zero, mul_zero, zero_mul]
    · omega

/-- For two line elements the corrected powers of `Y−X` satisfy the recursion
`[n+1] Pₙ₊₁ = (Y − qⁿX) Pₙ`. -/
private theorem power_rec_lines {A' R' : Type*} [CommRing A'] [Algebra S A'] [CommRing R']
    [Algebra S R'] (U : Presentation A' R') (X Y : A') (hX : U.lambda.IsLine X)
    (hY : U.lambda.IsLine Y) (n : ℕ) :
    let ι := algebraMap A' (Localization (scalarDenoms A'))
    ι (algebraMap S A' (qInt (n+1))) * U.power (n+1) (ι (Y - X)) =
      (ι Y - ι (algebraMap S A' Polynomial.X) ^ n * ι X) * U.power n (ι (Y - X)) := by
  intro ι
  have h1 := U.power_sub_lines X Y hX hY (n+1)
  have h0 := U.power_sub_lines X Y hX hY n
  rw [Finset.prod_range_succ, ← h0, d_succ', map_mul, map_mul] at h1
  apply (factorial_unit A' n).mul_left_cancel
  rw [← mul_assoc, h1]
  simp only [map_sub, map_mul, map_pow]
  ring

/-- The product formula (3.3.21) for the corrected powers of `Y−X` in any presentation where
`X` and `Y` are line elements. -/
private theorem power_prod {A' R' : Type*} [CommRing A'] [Algebra S A'] [CommRing R']
    [Algebra S R'] (U : Presentation A' R') (X Y : A') (hX : U.lambda.IsLine X)
    (hY : U.lambda.IsLine Y) (i j : ℕ) :
    let ι := algebraMap A' (Localization (scalarDenoms A'))
    U.power i (ι (Y - X)) * U.power j (ι (Y - X)) = ∑ k ∈ Finset.range (min i j + 1),
      ι (algebraMap S A' h * X) ^ k * ι (algebraMap S A'
        (Polynomial.X ^ (k.choose 2) * gaussian (i+j-k) k * gaussian (i+j-2*k) (i-k))) *
          U.power (i+j-k) (ι (Y - X)) := by
  intro ι
  have := prod_formula' ((algebraMap A' (Localization (scalarDenoms A'))).comp (algebraMap S A'))
    (ι X) (ι Y) (fun n ↦ U.power n (ι (Y - X))) (U.power_zero _)
    (fun n ↦ power_rec_lines U X Y hX hY n)
    (fun n ↦ IsLocalization.map_units _ (⟨_, Submonoid.subset_closure ⟨n, rfl⟩⟩ :
      scalarDenoms A')) i j
  simpa only [RingHom.comp_apply, map_mul] using this

end

/-- Paper: Complete Lemma A.3.3.11, p. 475. The rank-one difference product (A.3.3.21).
The two Gaussian factors equal the q-multinomial on k,i−k,j−k. -/
theorem difference_product (i j : ℕ) :
    let E := fun n ↦ (Graph.presentation (fun _ : Fin 1 ↦ t₀)).power n (loc (y-x))
    E i * E j = ∑ k ∈ Finset.range (min i j + 1),
      loc ((MvPolynomial.C h * x) ^ k * MvPolynomial.C
        (Polynomial.X ^ (k.choose 2) * gaussian (i+j-k) k * gaussian (i+j-2*k) (i-k))) *
        E (i+j-k) := by
  intro E
  have hl := (Graph.presentation_spec (fun _ : Fin 1 ↦ t₀)).2.2
  have := power_prod (Graph.presentation (fun _ : Fin 1 ↦ t₀)) x y (hl 0) (hl 1) i j
  simp only [map_mul, map_pow, MvPolynomial.algebraMap_eq] at this ⊢
  exact this

section

/-- The twisted Leibniz rule for a polynomial factor on the scalar localization. -/
private theorem localPartial_loc_mul (i : Fin 2) (a : A) (z : L) :
    localPartial i (loc a * z) = loc (Masullo.ADII.jacksonPolynomial i a) * z +
      loc (Masullo.ADII.jacksonShift i a) * localPartial i z := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms A) z
  simp only
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, localPartial_fraction, localPartial_fraction,
    Masullo.ADII.jacksonPolynomial_mul, IsLocalization.mk'_eq_mul_mk'_one _ s,
    IsLocalization.mk'_eq_mul_mk'_one p s,
    IsLocalization.mk'_eq_mul_mk'_one (Masullo.ADII.jacksonPolynomial i p) s,
    map_add, map_mul, map_mul]
  ring

private theorem derivative_symbol' (i : Fin 2) (n : ℕ) :
    ∃ v : A, localPartial i (symbol (n+1)) = loc v * symbol n := by
  fin_cases i
  · exact ⟨y, (derivatives n).1⟩
  · exact ⟨x, (derivatives n).2⟩

private theorem tail_mono (N : ℕ) : U₀.tail (N+1) ≤ U₀.tail N :=
  Submodule.span_mono (Set.image_mono fun _ hν ↦ le_trans (Nat.le_succ N) hν)

private theorem generator_val (ν : Fin U₀.arity → ℕ) : (U₀.generator ν : L) = symbol (ν idx) :=
  mixed_eq ν

private theorem smul_val (a : A) (c : U₀.mixedSpan) : ((a • c : U₀.mixedSpan) : L) = loc a * c :=
  Algebra.smul_def _ _

private theorem const_generator_mem {N n : ℕ} (hn : N ≤ n) :
    U₀.generator (fun _ ↦ n) ∈ U₀.tail N :=
  Submodule.subset_span ⟨fun _ ↦ n, show N ≤ ∑ i, (fun _ ↦ n) i by rw [sum_eq]; exact hn, rfl⟩

end

section

/-- The product formula on the hyperbola: `X = 1`, `Y = XY`. -/
private theorem symbol_mul (m n : ℕ) : symbol m * symbol n =
    ∑ k ∈ Finset.range (min m n + 1), loc ((algebraMap S A h * 1) ^ k * algebraMap S A
      (Polynomial.X ^ (k.choose 2) * gaussian (m+n-k) k * gaussian (m+n-2*k) (m-k))) *
        symbol (m+n-k) := by
  have := power_prod U₀ 1 (x*y) U₀.special.isLine_one isLine_xy m n
  simp only [map_mul, map_pow] at this ⊢
  exact this

private theorem symbol_mul_mem (N m : ℕ) (b : U₀.mixedSpan) (hb : b ∈ U₀.tail N) :
    ∃ c ∈ U₀.tail N, (c : L) = symbol m * b := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨ν, hν, rfl⟩ := hb
    have hn : N ≤ ν idx := (sum_eq ν) ▸ hν
    refine ⟨∑ k ∈ Finset.range (min m (ν idx) + 1), ((algebraMap S A h * 1) ^ k * algebraMap S A
      (Polynomial.X ^ (k.choose 2) * gaussian (m+ν idx-k) k * gaussian (m+ν idx-2*k) (m-k))) •
        U₀.generator (fun _ ↦ m + ν idx - k), Submodule.sum_mem _ fun k hk ↦
          Submodule.smul_mem _ _ (const_generator_mem ?_), ?_⟩
    · have := Finset.mem_range.mp hk
      omega
    · rw [Submodule.coe_sum, generator_val, symbol_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_val, generator_val]
  | zero => exact ⟨0, zero_mem _, by rw [ZeroMemClass.coe_zero, mul_zero]⟩
  | add b b' _ _ hb hb' =>
    obtain ⟨c, hc, hcv⟩ := hb
    obtain ⟨c', hc', hcv'⟩ := hb'
    exact ⟨c + c', add_mem hc hc', by rw [AddMemClass.coe_add, AddMemClass.coe_add, hcv, hcv',
      mul_add]⟩
  | smul a b _ hb =>
    obtain ⟨c, hc, hcv⟩ := hb
    exact ⟨a • c, Submodule.smul_mem _ _ hc, by rw [smul_val, smul_val, hcv, mul_left_comm]⟩

end

/-- Paper: Complete Lemma A.3.3.11, p. 475. Products in the ambient localization preserve the
hyperbola coefficient module and each of its degree tails. -/
theorem mul_tail (N : ℕ) (a : presentation.data.mixedSpan) (b : presentation.data.mixedSpan)
    (hb : b ∈ presentation.data.tail N) :
    ∃ c ∈ presentation.data.tail N, c.val = a.val * b.val := by
  revert a b
  change ∀ a b : U₀.mixedSpan, b ∈ U₀.tail N → ∃ c ∈ U₀.tail N, (c : L) = (a : L) * (b : L)
  rintro ⟨z, hz⟩ b hb
  change ∃ c ∈ U₀.tail N, (c : L) = z * (b : L)
  change z ∈ Submodule.span A (Set.range U₀.mixed) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ν, rfl⟩ := hz
    rw [mixed_eq]
    exact symbol_mul_mem N _ b hb
  | zero => exact ⟨0, zero_mem _, by rw [ZeroMemClass.coe_zero, zero_mul]⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨c, hc, hcv⟩ := hz
    obtain ⟨c', hc', hcv'⟩ := hz'
    exact ⟨c + c', add_mem hc hc', by rw [AddMemClass.coe_add, hcv, hcv', add_mul]⟩
  | smul a z _ hz =>
    obtain ⟨c, hc, hcv⟩ := hz
    exact ⟨a • c, Submodule.smul_mem _ _ hc, by rw [smul_val, hcv, Algebra.smul_def, mul_assoc]⟩

/-- Paper: Complete Lemma A.3.3.11, p. 475. Both derivatives lose at most one index in the degree tail. -/
theorem partial_tail (i : Fin 2) (N : ℕ) (b : presentation.data.mixedSpan)
    (hb : b ∈ presentation.data.tail (N+1)) :
    ∃ c ∈ presentation.data.tail N, c.val = localPartial i b.val := by
  revert b
  change ∀ b : U₀.mixedSpan, b ∈ U₀.tail (N+1) → ∃ c ∈ U₀.tail N, (c : L) = localPartial i (b : L)
  intro b hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨ν, hν, rfl⟩ := hb
    have hν' : N + 1 ≤ ν idx := (sum_eq ν) ▸ hν
    obtain ⟨n, hn⟩ : ∃ n, ν idx = n + 1 := ⟨ν idx - 1, by omega⟩
    obtain ⟨v, hv⟩ := derivative_symbol' i n
    refine ⟨v • U₀.generator (fun _ ↦ n), Submodule.smul_mem _ _ (const_generator_mem (by omega)), ?_⟩
    rw [smul_val, generator_val, generator_val, hn, hv]
  | zero => exact ⟨0, zero_mem _, by rw [ZeroMemClass.coe_zero, map_zero]⟩
  | add b b' _ _ hb hb' =>
    obtain ⟨c, hc, hcv⟩ := hb
    obtain ⟨c', hc', hcv'⟩ := hb'
    exact ⟨c + c', add_mem hc hc', by rw [AddMemClass.coe_add, AddMemClass.coe_add, map_add, hcv, hcv']⟩
  | smul a b hb ih =>
    obtain ⟨c, hc, hcv⟩ := ih
    refine ⟨Masullo.ADII.jacksonPolynomial i a • b + Masullo.ADII.jacksonShift i a • c,
      add_mem (Submodule.smul_mem _ _ (tail_mono N hb)) (Submodule.smul_mem _ _ hc), ?_⟩
    rw [AddMemClass.coe_add, smul_val, smul_val, smul_val, hcv, localPartial_loc_mul]

private def scaleCoeff {P Q : Type*} [CommRing P] [Algebra S P] [CommRing Q] [Algebra S Q]
    (T : Presentation P Q) (c : P) (z : T.completedModule) : T.completedModule := c • z

/-- Paper: Complete Lemma A.3.3.12, p. 475. Multiplication by the ambient variable X on
the completed coefficient module, using its polynomial module structure. -/
def mulX (m : ℕ) (z : presentation.data.completedModule) : presentation.data.completedModule :=
  scaleCoeff presentation.data (x^m) z

/-- Paper: Complete Lemma A.3.3.12, p. 475. The comparison sends t to X and dt to dX.
Clearing a power of X specifies its value on Laurent coefficients in every degree. -/
theorem comparison (g : Chart S R 1) (_hg : ∀ p, g.map p = algebraMap B R p) :
    ∃ j : g.complex ⟶ presentation.complex, QuasiIso j ∧
      ∀ r (J : Fin r ↪o Fin 1) (b : R) (p : B) (m : ℕ),
        (algebraMap B R t₀)^m * b = algebraMap B R p →
        ∀ I : Fin r ↪o Fin 2, mulX m
          (j.f r (fun K ↦ if K = J then algebraMap R (AdicCompletion (hIdeal R) R) b else 0) I :
            presentation.data.completedModule) =
          if I = J.trans (Fin.castAddOrderEmb 1) then presentation.coeff (Graph.left 1 1 p) else 0 := by sorry

section

private theorem sw340_r21_numerator_annihilates (N : ℕ) :
    numerA N ∈ (U₀.level N N).colon Set.univ := by
  rw [Submodule.mem_colon]
  intro a _
  obtain ⟨b, hb, hab⟩ := mul_tail N a (U₀.generator fun _ ↦ N) (const_generator_mem le_rfl)
  have hb' : b ∈ U₀.tail N := hb
  have hab' : (b.val : L) = a.val * (U₀.generator fun _ ↦ N).val := hab
  let b' : U₀.mixedSpan := b
  have he : numerA N • a = algebraMap S A (d N) • b' := by
    apply Subtype.ext
    rw [smul_val, smul_val, show b'.val = b.val from rfl, hab', generator_val, mul_left_comm,
      factorial_symbol', mul_comm]
  rw [he, Presentation.level]
  exact Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ hb')

/-- The image of `XY - 1` is nilpotent modulo the annihilator of each finite quotient. -/
private theorem sw340_r21_level_unit (N : ℕ) :
    IsUnit (Ideal.Quotient.mk ((U₀.level N N).colon Set.univ) x) := by
  let C : Ideal A := (U₀.level N N).colon Set.univ
  let ρ : A →+* A ⧸ C.radical := Ideal.Quotient.mk C.radical
  let u : A := x*y-1
  have hh : ρ (algebraMap S A h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <| by
    refine ⟨N, Submodule.mem_colon.mpr fun a _ ↦ ?_⟩
    rw [Presentation.level]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  have hfactor (i : ℕ) : ρ (x*y - algebraMap S A Polynomial.X ^ i) = ρ u := by
    have hq := congrArg (ρ.comp (algebraMap S A)) (qInt_mul_h i)
    simp only [RingHom.comp_apply, map_mul, map_sub, map_pow, map_one, hh, mul_zero] at hq
    simp only [u, map_sub, map_pow, map_one, sub_eq_zero.mp hq.symm]
  have hprod : ρ (numerA N) = ρ u ^ N := by
    simp only [numerA, map_prod, hfactor, Finset.prod_const, Finset.card_range]
  have hu : u ∈ C.radical := Ideal.mem_radical_of_pow_mem
    (Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [map_pow, ← hprod]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.le_radical (sw340_r21_numerator_annihilates N)))
  let π : A →+* A ⧸ C := Ideal.Quotient.mk C
  have hn : IsNilpotent (π u) := by
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hu
    exact ⟨k, (map_pow π u k).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hk)⟩
  have hxy : IsUnit (π (x*y)) := by
    rw [show (x*y : A) = 1 + u by dsimp only [u]; ring, map_add, map_one]
    exact hn.isUnit_one_add
  obtain ⟨b, hb⟩ := hxy.exists_right_inv
  rw [map_mul, mul_assoc] at hb
  exact IsUnit.of_mul_eq_one _ hb

private theorem sw340_r21_quotient_smul_bijective {P M : Type*} [CommRing P]
    [AddCommGroup M] [Module P M] (K : Submodule P M) (a : P)
    (ha : IsUnit (Ideal.Quotient.mk (K.colon Set.univ) a)) :
    Function.Bijective (fun z : M ⧸ K ↦ a • z) := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hc : a*c - 1 ∈ K.colon Set.univ := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, hb, map_one, sub_self]
  have h (z : M ⧸ K) : (a*c) • z = z := by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective K z
    change (a*c) • (Submodule.Quotient.mk m : M ⧸ K) = Submodule.Quotient.mk m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    convert Submodule.mem_colon.mp hc m (Set.mem_univ _) using 1
    rw [sub_smul, one_smul]
  refine ⟨Function.LeftInverse.injective (g := fun z ↦ c • z) (fun z ↦ ?_),
    Function.RightInverse.surjective (g := fun z ↦ c • z) (fun z ↦ ?_)⟩
  · change c • (a • z) = z
    rw [smul_smul, mul_comm, h]
  · change a • (c • z) = z
    rw [smul_smul, h]

end

/-- Paper: Complete Example A.3.3.12, p. 475. The coefficient `X` becomes a unit in the completed
envelope: multiplication by `X` on the doubly completed coefficient module is bijective. -/
theorem mulX_bijective : Function.Bijective (mulX 1) := by
  change Function.Bijective (fun z : U₀.completedModule ↦ (x^1 : A) • z)
  rw [pow_one]
  have h n := sw340_r21_quotient_smul_bijective (U₀.level (n+1) (n+1)) x
    (sw340_r21_level_unit (n+1))
  refine ⟨fun z w hzw ↦ Subtype.ext (funext fun n ↦ (h n).1
    (congrArg (fun v : U₀.completedModule ↦ v.val n) hzw)), fun z ↦ ?_⟩
  choose w hw using fun n ↦ (h n).2 (z.val n)
  refine ⟨⟨w, fun n ↦ (h n).1 ?_⟩, Subtype.ext (funext hw)⟩
  let f := Submodule.factor (U₀.level_anti (Nat.le_succ (n+1)) (Nat.le_succ (n+1)))
  change x • f (w (n+1)) = x • w n
  rw [← map_smul, show x • w (n+1) = z.val (n+1) from hw (n+1),
    show x • w n = z.val n from hw n]
  exact z.property n

/-- Paper: Complete Definition A.3.3.9, p. 474. The Laurent chart, XY−1 and its first two corrected
powers jointly realize the regular presentation and a nonzero derivative. -/
theorem witness :
    presentation.data.ε x = algebraMap B R t₀ ∧ presentation.data.ε x * presentation.data.ε y = 1 ∧
    List.ofFn presentation.data.equation = [x*y-1] ∧ presentation.data.RegularEquations ∧
    beta 1 = x ∧ beta (-1) = y ∧ symbol 0 = 1 ∧ symbol 1 = loc (x*y-1) ∧
    mulX 1 (presentation.coeff 1) = presentation.coeff x ∧ symbol 2 ≠ 0 ∧ localPartial (0 : Fin 2) (symbol 1) ≠ 0 ∧
    ∃ g : Chart S R 1, ∀ p, g.map p = algebraMap B R p := by
  obtain ⟨h1, h2, h3, h4, -⟩ := presentation_spec
  refine ⟨h1, h2, h3, h4, pow_one x, pow_one y, presentation.data.power_zero _,
    presentation.data.power_one _, ?_, ?_, ?_, exists_laurentChart⟩
  · simp only [mulX, scaleCoeff, PolynomialPresentation.coeff, pow_one, one_smul]
    exact (map_smul presentation.data.toCompleted _ _).symm
  · intro h0
    have := factorial_symbol 2
    rw [h0, mul_zero, Finset.prod_range_succ, Finset.prod_range_one] at this
    exact mul_ne_zero (loc_ne_zero (factor_ne_zero 0)) (loc_ne_zero (factor_ne_zero 1)) this.symm
  · have hs : symbol 1 = IsLocalization.mk' L (x*y-1) (1 : scalarDenoms A) := by
      rw [IsLocalization.mk'_one]
      exact presentation.data.power_one _
    rw [hs, localPartial_fraction, jackson_x_equation, IsLocalization.mk'_one]
    exact loc_ne_zero (MvPolynomial.X_ne_zero _)

end Masullo.ADI.Hyperbola
