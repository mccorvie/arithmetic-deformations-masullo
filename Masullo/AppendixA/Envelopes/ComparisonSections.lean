module

public import Masullo.AppendixA.Envelopes.ExactLayers
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Masullo.AppendixA.Envelopes.ComparisonSections_Imports

/-! Complete, Appendix A.

ADI v1, §§3.3.3–3.3.6 and 3.4.1. The section takes values in an
ordinary complete ring before passing to the completed coefficient module. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory
open Masullo.ADII (h jacksonPolynomial jacksonComplex jacksonShift qInt)
open scoped Classical
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section

private theorem sec3g_exists_approx {R : Type*} [CommRing R] (I : Ideal R)
    (x : AdicCompletion I R) (s : ℕ) :
    ∃ p : R, (x - algebraMap R (AdicCompletion I R) p).val s = 0 := by
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ (x.val s)
  refine ⟨p, ?_⟩
  rw [AdicCompletion.val_sub_apply, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.of_apply, hp, sub_self]

/-- A map out of the completion that is continuous at one target precision and
vanishes on the image of the ring vanishes at that precision. -/
private theorem sec3g_dense_zero {R N Q : Type*} [CommRing R] [AddCommGroup N] [AddCommGroup Q]
    (I : Ideal R) (F : AdicCompletion I R →+ N) (φ : N →+ Q) (s : ℕ)
    (hs : ∀ x : AdicCompletion I R, x.val s = 0 → φ (F x) = 0)
    (h0 : ∀ p : R, φ (F (algebraMap R _ p)) = 0) (x : AdicCompletion I R) : φ (F x) = 0 := by
  obtain ⟨p, hp⟩ := sec3g_exists_approx I x s
  have := hs _ hp
  rw [map_sub, map_sub, h0, sub_zero] at this
  exact this

private theorem sec3g_val_zero_of_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (x : AdicCompletion I M) {m n : ℕ} (hmn : m ≤ n) (hx : x.val n = 0) :
    x.val m = 0 := by
  rw [← x.property hmn, hx, map_zero]

end

section

private theorem sec3g_jacksonPolynomial_monomial {e : ℕ} (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    jacksonPolynomial i (MvPolynomial.monomial m a) =
      Masullo.ADII.qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a := by
  exact Finsupp.lsum_single S (fun d : Fin e →₀ ℕ =>
    Masullo.ADII.qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem sec3g_jacksonPolynomial_commute {e : ℕ} (i j : Fin e) :
    Function.Commute (jacksonPolynomial i) (jacksonPolynomial j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  intro a
  induction a using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [sec3g_jacksonPolynomial_monomial, LinearMap.map_smul, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), tsub_zero, smul_smul]
    rw [tsub_right_comm, mul_comm]
  | add a b ha hb =>
    simp only [map_add, ha, hb]

end

section

private theorem sec3g_shift_mem {e : ℕ} (I : Ideal P[e]) (hh : MvPolynomial.C h ∈ I) (i : Fin e)
    {a : P[e]} (ha : a ∈ I) : jacksonShift i a ∈ I := by
  have hd := Masullo.ADII.jacksonPolynomial_difference i a
  rw [eq_sub_iff_add_eq] at hd
  rw [← hd]
  exact I.add_mem (I.mul_mem_right _ (I.mul_mem_right _ hh)) ha

private theorem sec3g_jackson_pow_mem {e : ℕ} (I : Ideal P[e]) (hh : MvPolynomial.C h ∈ I)
    (i : Fin e) (n : ℕ) {x : P[e]} (hx : x ∈ I ^ (n+1)) : jacksonPolynomial i x ∈ I ^ n := by
  induction n generalizing x with
  | zero => simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | succ n ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [Masullo.ADII.jacksonPolynomial_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul (sec3g_shift_mem I hh i ha) (ih hb)
    · rw [map_add]
      exact Ideal.add_mem _ hu hv

private theorem sec3g_smul_top {R : Type*} [CommRing R] (J : Ideal R) :
    (J • ⊤ : Submodule R R) = J := by
  rw [smul_eq_mul, Ideal.mul_top]

end

section

private theorem sec3g_level_le {R : Type} [CommRing R] [Algebra S R] (I : Ideal R) (f : R →ₗ[S] R)
    (hf : ∀ n x, x ∈ I ^ (n+1) → f x ∈ I ^ n) (n : ℕ) :
    ((I ^ (n+1) • ⊤ : Submodule R R).restrictScalars S) ≤
      ((I ^ n • ⊤ : Submodule R R).restrictScalars S).comap f := by
  intro x hx
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, sec3g_smul_top] at hx ⊢
  exact hf n x hx

private def sec3g_levelMap {R : Type} [CommRing R] [Algebra S R] (I : Ideal R) (f : R →ₗ[S] R)
    (hf : ∀ n x, x ∈ I ^ (n+1) → f x ∈ I ^ n) (n : ℕ) :
    R ⧸ (I ^ (n+1) • ⊤ : Submodule R R) →ₗ[S] R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  (Submodule.Quotient.restrictScalarsEquiv S _).toLinearMap ∘ₗ
    Submodule.mapQ _ _ f (sec3g_level_le I f hf n) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv S _).symm.toLinearMap

private theorem sec3g_levelMap_mk {R : Type} [CommRing R] [Algebra S R] (I : Ideal R) (f : R →ₗ[S] R)
    (hf : ∀ n x, x ∈ I ^ (n+1) → f x ∈ I ^ n) (n : ℕ) (x : R) :
    sec3g_levelMap I f hf n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := by
  simp only [sec3g_levelMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.mapQ_apply,
    Submodule.Quotient.restrictScalarsEquiv_mk]

private def sec3g_extend {R : Type} [CommRing R] [Algebra S R] (I : Ideal R) (f : R →ₗ[S] R)
    (hf : ∀ n x, x ∈ I ^ (n+1) → f x ∈ I ^ n) : AdicCompletion I R →ₗ[S] AdicCompletion I R where
  toFun x := ⟨fun n ↦ sec3g_levelMap I f hf n (x.val (n+1)), fun {m n} hmn ↦ by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (x.val (n+1))
    have hy' : x.val (m+1) = Submodule.mkQ _ y := by
      rw [← x.property (Nat.succ_le_succ hmn), ← hy]
      exact Submodule.factor_mk _ y
    change AdicCompletion.transitionMap I R hmn (sec3g_levelMap I f hf n (x.val (n+1))) =
      sec3g_levelMap I f hf m (x.val (m+1))
    rw [← hy, hy', Submodule.mkQ_apply, Submodule.mkQ_apply, sec3g_levelMap_mk,
      sec3g_levelMap_mk]
    exact Submodule.factor_mk _ _⟩
  map_add' x y := AdicCompletion.ext fun n ↦ by
    change sec3g_levelMap I f hf n ((x + y).val (n+1)) =
      sec3g_levelMap I f hf n (x.val (n+1)) + sec3g_levelMap I f hf n (y.val (n+1))
    rw [AdicCompletion.val_add_apply, map_add]
  map_smul' c x := AdicCompletion.ext fun n ↦ by
    change sec3g_levelMap I f hf n ((c • x).val (n+1)) =
      c • sec3g_levelMap I f hf n (x.val (n+1))
    rw [AdicCompletion.val_smul_apply, map_smul]

private theorem sec3g_extend_val {R : Type} [CommRing R] [Algebra S R] (I : Ideal R) (f : R →ₗ[S] R)
    (hf : ∀ n x, x ∈ I ^ (n+1) → f x ∈ I ^ n) (x : AdicCompletion I R) (n : ℕ) :
    (sec3g_extend I f hf x).val n = sec3g_levelMap I f hf n (x.val (n+1)) := rfl

private theorem sec3g_extend_alg {R : Type} [CommRing R] [Algebra S R] (I : Ideal R) (f : R →ₗ[S] R)
    (hf : ∀ n x, x ∈ I ^ (n+1) → f x ∈ I ^ n) (p : R) :
    sec3g_extend I f hf (algebraMap R _ p) = algebraMap R _ (f p) := by
  refine AdicCompletion.ext fun n ↦ ?_
  rw [sec3g_extend_val]
  simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.of_apply, Submodule.mkQ_apply, sec3g_levelMap_mk]

end


section

private theorem sec3g_ext_cont {R : Type*} [CommRing R] (I : Ideal R)
    (D E : AdicCompletion I R →+ AdicCompletion I R)
    (cD : ∀ r, ∃ s, ∀ x : AdicCompletion I R, x.val s = 0 → (D x).val r = 0)
    (cE : ∀ r, ∃ s, ∀ x : AdicCompletion I R, x.val s = 0 → (E x).val r = 0)
    (h0 : ∀ p : R, D (algebraMap R _ p) = E (algebraMap R _ p)) : D = E := by
  refine AddMonoidHom.ext fun x ↦ ?_
  refine AdicCompletion.ext fun r ↦ ?_
  rw [← sub_eq_zero]
  obtain ⟨s, hs⟩ := cD r
  obtain ⟨t, ht⟩ := cE r
  refine sec3g_dense_zero I (D - E) (AdicCompletion.eval I R r).toAddMonoidHom (max s t)
    (fun y hy ↦ ?_) (fun p ↦ ?_) x
  · change (D y - E y).val r = 0
    rw [AdicCompletion.val_sub_apply, hs _ (sec3g_val_zero_of_le _ y (le_max_left _ _) hy),
      ht _ (sec3g_val_zero_of_le _ y (le_max_right _ _) hy), sub_zero]
  · change (D _ - E _).val r = 0
    rw [h0, sub_self, AdicCompletion.val_zero_apply]

end

section

private theorem sec3g_h_dvd_qInt (k : ℕ) : h ∣ qInt k - (k : S) := by
  rw [Masullo.ADII.qInt_eq_sum]
  have : ((k : ℕ) : S) = ∑ i ∈ Finset.range k, (1 : S) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

private theorem sec3g_h_dvd_d (N : ℕ) : h ∣ Masullo.ADII.d N - (N.factorial : S) := by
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
    exact (ih.mul_right _).add ((sec3g_h_dvd_qInt (N+1)).mul_left _)

end

namespace Presentation
open scoped Pointwise
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R] (U : Presentation A R)
local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L
local notation "hA" => algebraMap S A h

section

private theorem sec3g_mixed_update (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
    U.mixed (Function.update ν j t) = U.power t (ι (U.equation j)) *
      ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i)) := by
  rw [mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem sec3g_one_step (ν : Fin U.arity → ℕ) (j : Fin U.arity) :
    ∃ y : U.mixedSpan, U.equation j • U.generator ν -
      ((ν j + 1 : ℕ) : A) • U.generator (Function.update ν j (ν j + 1)) = hA • y := by
  set f := U.equation j
  set k := ν j + 1
  have hf : f ∈ RingHom.ker U.ε.toRingHom := U.generates ▸ Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨e, he⟩ := sec3g_h_dvd_qInt k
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
    exact sec3g_mixed_update U ν j (ν j)
  have hq : ι (algebraMap S A (qInt k)) - ι ((k : ℕ) : A) = ι hA * ι (algebraMap S A e) := by
    rw [← map_mul, ← map_mul, ← map_natCast (algebraMap S A), ← map_sub, ← map_sub, he]
  simp only [sec3g_mixed_update, hmν]
  simp only [← mul_assoc, ← Finset.sum_mul]
  set Rr := ∏ i ∈ Finset.univ.erase j, U.power (ν i) (ι (U.equation i))
  linear_combination (-Rr) * hrec + (U.power k (ι f) * Rr) * hq

private theorem sec3g_iter (ν : Fin U.arity → ℕ) (j : Fin U.arity) (t : ℕ) :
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
    obtain ⟨z, hz⟩ := sec3g_one_step U (Function.update ν j (ν j + t)) j
    rw [Function.update_self, Function.update_idem] at hz
    refine ⟨(((ν j + t).descFactorial t : ℕ) : A) • z + U.equation j • y, ?_⟩
    rw [← add_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul]
    linear_combination (norm := module) U.equation j • hy +
      (((ν j + t).descFactorial t : ℕ) : A) • hz

private theorem sec3g_pow_generator_mem (ν : Fin U.arity → ℕ) (j : Fin U.arity) (N : ℕ) :
    U.equation j ^ N • U.generator ν ∈ U.level 1 N := by
  obtain ⟨y, hy⟩ := sec3g_iter U ν j N
  set γ := U.generator (Function.update ν j (ν j + N))
  have hγ : γ ∈ U.tail N := by
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have := Finset.single_le_sum (f := Function.update ν j (ν j + N)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
    rw [Function.update_self] at this
    exact le_trans (Nat.le_add_left _ _) this
  obtain ⟨e, he⟩ := sec3g_h_dvd_d N
  have he' : algebraMap S A (Masullo.ADII.d N) - ((N.factorial : ℕ) : A) =
      hA * algebraMap S A e := by
    rw [← map_mul, ← he, map_sub, map_natCast]
  set c : A := (((ν j + N).choose N : ℕ) : A)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hy
  have key : U.equation j ^ N • U.generator ν =
      hA • (y - (c * algebraMap S A e) • γ) + algebraMap S A (Masullo.ADII.d N) • (c • γ) := by
    linear_combination (norm := module) hy - c • he' • γ
  rw [key, level, pow_one]
  exact Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
    (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ hγ))

private theorem sec3g_pow_mem (j : Fin U.arity) (N : ℕ) (a : U.mixedSpan) :
    U.equation j ^ N • a ∈ U.level 1 N := by
  obtain ⟨z, hz⟩ := a
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    exact sec3g_pow_generator_mem U ν j N
  | zero => rw [show (⟨0, _⟩ : U.mixedSpan) = 0 from rfl, smul_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, Submodule.add_mem _ hx hy⟩ : U.mixedSpan) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      smul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    rw [show (⟨c • x, Submodule.smul_mem _ c hx⟩ : U.mixedSpan) = c • ⟨x, hx⟩ from rfl,
      smul_comm]
    exact Submodule.smul_mem _ _ ihx

private theorem sec3g_pow_colon (j : Fin U.arity) (N m : ℕ) :
    U.equation j ^ (N * m) ∈ (U.level m N).colon Set.univ := by
  rw [Submodule.mem_colon]
  intro a _
  induction m generalizing a with
  | zero =>
    rw [mul_zero, pow_zero, one_smul, level]
    refine Submodule.mem_sup_left ?_
    rw [← one_smul A a, ← pow_zero hA]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, mul_comm, mul_smul]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (ih a (Set.mem_univ _))
    obtain ⟨u', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨v', hv', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    obtain ⟨w, hw, w', hw', hww⟩ := Submodule.mem_sup.mp (sec3g_pow_mem U j N u')
    obtain ⟨w₀, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    obtain ⟨w₁, hw₁, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw'
    have key : U.equation j ^ N • (U.equation j ^ (N * m) • a) =
        hA ^ (m+1) • w₀ + algebraMap S A (Masullo.ADII.d N) •
          (hA ^ m • w₁ + U.equation j ^ N • v') := by
      rw [← huv, smul_add, smul_comm _ (hA ^ m), ← hww, smul_comm _ (algebraMap S A _),
        smul_add, pow_one, smul_smul, ← pow_succ, smul_add, smul_comm (hA ^ m), add_assoc]
    rw [key, level]
    exact Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
      (Submodule.smul_mem_pointwise_smul _ _ _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hw₁) (Submodule.smul_mem _ _ hv')))

private theorem sec3g_exists_pow_colon (m N : ℕ) :
    ∃ r, (hIdeal A ⊔ RingHom.ker U.ε.toRingHom) ^ r ≤ (U.level m N).colon Set.univ := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (sup_le ?_ ?_) ?_
  · refine (Ideal.span_le).mpr ?_
    rintro _ rfl
    refine ⟨m, ?_⟩
    rw [Submodule.mem_colon]
    intro a _
    rw [level]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · rw [← U.generates]
    refine (Ideal.span_le).mpr ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨N * m, sec3g_pow_colon U j N m⟩
  · rw [← U.generates]
    exact Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton _))
      (Submodule.fg_span (Set.finite_range _))

end
end Presentation

namespace PolynomialPresentation
variable {R : Type*} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "P" => P[T.vars]
local notation "M" => T.data.completedModule

/-- Paper: Complete Proposition A.3.3.15, p. 477. The ordinary ideal of completion is the sum
of the augmentation ideal and the parameter ideal. -/
@[expose] def ordinaryIdeal : Ideal P := hIdeal P ⊔ RingHom.ker T.data.ε.toRingHom

local notation "H" => AdicCompletion T.ordinaryIdeal P

section

private theorem sec3g_coeff_cont (n : ℕ) : ∃ r, ∀ p ∈ T.ordinaryIdeal ^ r,
    p • T.data.generator (fun _ ↦ 0) ∈ T.data.level (n+1) (n+1) := by
  obtain ⟨r, hr⟩ := T.data.sec3g_exists_pow_colon (n+1) (n+1)
  exact ⟨r, fun p hp ↦ (Submodule.mem_colon.mp (hr hp)) _ (Set.mem_univ _)⟩

private theorem sec3g_val_mk {M₀ : Type*} [AddCommGroup M₀] [Module P M₀] (I : Ideal P)
    (x : AdicCompletion I M₀) {a b : ℕ} (hab : a ≤ b) {p : M₀}
    (hp : x.val b = Submodule.Quotient.mk p) : x.val a = Submodule.Quotient.mk p := by
  rw [← x.property hab, hp]
  exact Submodule.factor_mk _ p

/-- The level map at envelope precision n through the chosen ordinary precision. -/
private def sec3g_coeffLevel (n : ℕ) :
    P ⧸ (T.ordinaryIdeal ^ (T.sec3g_coeff_cont n).choose • ⊤ : Submodule P P) →ₗ[P]
      T.data.mixedSpan ⧸ T.data.level (n+1) (n+1) :=
  Submodule.liftQ _ ((T.data.level (n+1) (n+1)).mkQ ∘ₗ
    LinearMap.toSpanSingleton P _ (T.data.generator (fun _ ↦ 0))) (by
      intro x hx
      rw [sec3g_smul_top] at hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (T.sec3g_coeff_cont n).choose_spec x hx)

private theorem sec3g_coeffLevel_mk (n : ℕ) (p : P) :
    T.sec3g_coeffLevel n (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (p • T.data.generator (fun _ ↦ 0)) := rfl

private theorem sec3g_coeffLevel_val (x : H) (n : ℕ) :
    ∃ p : P, x.val (T.sec3g_coeff_cont n).choose = Submodule.Quotient.mk p ∧
      x.val (T.sec3g_coeff_cont (n+1)).choose = Submodule.Quotient.mk p := by
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _
    (x.val (max (T.sec3g_coeff_cont n).choose (T.sec3g_coeff_cont (n+1)).choose))
  exact ⟨p, sec3g_val_mk T T.ordinaryIdeal x (le_max_left _ _) hp.symm,
    sec3g_val_mk T T.ordinaryIdeal x (le_max_right _ _) hp.symm⟩

private def sec3g_coeffExt : H →ₗ[P] M where
  toFun x := ⟨fun n ↦ T.sec3g_coeffLevel n (x.val (T.sec3g_coeff_cont n).choose), fun n ↦ by
    obtain ⟨p, h1, h2⟩ := T.sec3g_coeffLevel_val x n
    beta_reduce
    rw [h1, h2, sec3g_coeffLevel_mk, sec3g_coeffLevel_mk]
    exact Submodule.factor_mk _ _⟩
  map_add' x y := Subtype.ext <| funext fun n ↦ by
    change T.sec3g_coeffLevel n ((x + y).val _) =
      T.sec3g_coeffLevel n (x.val _) + T.sec3g_coeffLevel n (y.val _)
    rw [AdicCompletion.val_add_apply, map_add]
  map_smul' c x := Subtype.ext <| funext fun n ↦ by
    change T.sec3g_coeffLevel n ((c • x).val _) = c • T.sec3g_coeffLevel n (x.val _)
    rw [AdicCompletion.val_smul_apply, map_smul]

private theorem sec3g_coeffExt_val (x : H) (n : ℕ) :
    (T.sec3g_coeffExt x).val n = T.sec3g_coeffLevel n (x.val (T.sec3g_coeff_cont n).choose) := rfl

private theorem sec3g_coeffExt_alg (p : P) : T.sec3g_coeffExt (algebraMap P H p) = T.coeff p := by
  refine Subtype.ext <| funext fun n ↦ ?_
  rw [sec3g_coeffExt_val, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.of_apply, Submodule.mkQ_apply, sec3g_coeffLevel_mk]
  rfl

end

/-- Paper: Complete Proposition A.3.3.15, p. 477. The continuous coefficient map out of the ordinary
completion is determined at each finite envelope precision by a finite ordinary precision. -/
theorem exists_coeffMap : ∃! k : H →ₗ[P] M,
    (∀ p : P, k (algebraMap P H p) = T.coeff p) ∧
    ∀ n, ∃ r, ∀ x : H, x.val r = 0 → (k x).val n = 0 := by
  have cE : ∀ n, ∃ r, ∀ x : H, x.val r = 0 → (T.sec3g_coeffExt x).val n = 0 :=
    fun n ↦ ⟨_, fun x hx ↦ by rw [sec3g_coeffExt_val, hx, map_zero]⟩
  refine ⟨T.sec3g_coeffExt, ⟨T.sec3g_coeffExt_alg, cE⟩, ?_⟩
  rintro k ⟨hk, ck⟩
  refine LinearMap.ext fun x ↦ Subtype.ext <| funext fun n ↦ ?_
  rw [← sub_eq_zero]
  obtain ⟨s, hs⟩ := ck n
  obtain ⟨t, ht⟩ := cE n
  let F : H →+ M := (k - T.sec3g_coeffExt).toAddMonoidHom
  let φ : M →+ _ :=
    { toFun := fun y : M ↦ y.val n
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine sec3g_dense_zero T.ordinaryIdeal F φ (max s t) (fun y hy ↦ ?_) (fun p ↦ ?_) x
  · change (k y - T.sec3g_coeffExt y).val n = 0
    rw [Submodule.coe_sub, Pi.sub_apply, hs _ (sec3g_val_zero_of_le _ y (le_max_left _ _) hy),
      ht _ (sec3g_val_zero_of_le _ y (le_max_right _ _) hy), sub_zero]
  · change (k _ - T.sec3g_coeffExt _).val n = 0
    rw [hk, sec3g_coeffExt_alg, sub_self]
    rfl

/-- Paper: Complete Proposition A.3.3.15, p. 477. Continuous linear extension of polynomial coefficients. -/
def coeffMap : H →ₗ[P] M := T.exists_coeffMap.exists.choose

/-- Paper: Complete Proposition A.3.3.15, p. 477. The ordinary completion carries the continuous
Jackson derivative extending the polynomial operator. -/
theorem exists_ordinaryPartial (i : Fin T.vars) : ∃! D : H →ₗ[S] H,
    (∀ p : P, D (algebraMap P H p) = algebraMap P H (jacksonPolynomial i p)) ∧
    ∀ r, ∃ s, ∀ x : H, x.val s = 0 → (D x).val r = 0 := by
  have hh : MvPolynomial.C h ∈ T.ordinaryIdeal := by
    refine Ideal.mem_sup_left ?_
    rw [← MvPolynomial.algebraMap_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hf : ∀ n x, x ∈ T.ordinaryIdeal ^ (n+1) → jacksonPolynomial i x ∈ T.ordinaryIdeal ^ n :=
    fun n _ hx ↦ sec3g_jackson_pow_mem T.ordinaryIdeal hh i n hx
  have cE : ∀ r, ∃ s, ∀ x : H, x.val s = 0 →
      (sec3g_extend T.ordinaryIdeal (jacksonPolynomial i) hf x).val r = 0 :=
    fun r ↦ ⟨r+1, fun x hx ↦ by rw [sec3g_extend_val, hx, map_zero]⟩
  refine ⟨sec3g_extend T.ordinaryIdeal (jacksonPolynomial i) hf,
    ⟨sec3g_extend_alg T.ordinaryIdeal (jacksonPolynomial i) hf, cE⟩, ?_⟩
  rintro D ⟨hD, cD⟩
  have := sec3g_ext_cont T.ordinaryIdeal D.toAddMonoidHom
    (sec3g_extend T.ordinaryIdeal (jacksonPolynomial i) hf).toAddMonoidHom cD cE
    (fun p ↦ (hD p).trans (sec3g_extend_alg T.ordinaryIdeal (jacksonPolynomial i) hf p).symm)
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun this x

/-- Paper: Complete Proposition A.3.3.15, p. 477. Coordinate operator on the ordinary completion. -/
def ordinaryPartial (i : Fin T.vars) : H →ₗ[S] H := (T.exists_ordinaryPartial i).exists.choose

/-- Paper: Complete Proposition A.3.3.15, p. 477. The chosen coordinate operator extends the polynomial
Jackson derivative (the first clause of `exists_ordinaryPartial`). -/
theorem ordinaryPartial_algebraMap (i : Fin T.vars) (p : P) :
    T.ordinaryPartial i (algebraMap P H p) = algebraMap P H (jacksonPolynomial i p) :=
  (T.exists_ordinaryPartial i).exists.choose_spec.1 p

/-- Paper: Complete Proposition A.3.3.15, p. 477. The chosen coordinate operator is continuous: each
output precision is controlled by a finite input precision (the second clause of
`exists_ordinaryPartial`). -/
theorem ordinaryPartial_cont (i : Fin T.vars) (r : ℕ) :
    ∃ s, ∀ x : H, x.val s = 0 → (T.ordinaryPartial i x).val r = 0 :=
  (T.exists_ordinaryPartial i).exists.choose_spec.2 r

/-- Paper: Complete Proposition A.3.3.15, p. 477. Ordinary completed coordinate operators commute. -/
theorem ordinaryPartial_commute (i j : Fin T.vars) :
    Function.Commute (T.ordinaryPartial i) (T.ordinaryPartial j) := by
  obtain ⟨hi, ci⟩ := (T.exists_ordinaryPartial i).exists.choose_spec
  obtain ⟨hj, cj⟩ := (T.exists_ordinaryPartial j).exists.choose_spec
  replace hi : ∀ p : P, T.ordinaryPartial i (algebraMap P H p) =
      algebraMap P H (jacksonPolynomial i p) := hi
  replace hj : ∀ p : P, T.ordinaryPartial j (algebraMap P H p) =
      algebraMap P H (jacksonPolynomial j p) := hj
  replace ci : ∀ r, ∃ s, ∀ x : H, x.val s = 0 → (T.ordinaryPartial i x).val r = 0 := ci
  replace cj : ∀ r, ∃ s, ∀ x : H, x.val s = 0 → (T.ordinaryPartial j x).val r = 0 := cj
  intro x
  refine AdicCompletion.ext fun r ↦ ?_
  rw [← sub_eq_zero]
  obtain ⟨si, hsi⟩ := ci r
  obtain ⟨sj, hsj⟩ := cj r
  obtain ⟨ti, hti⟩ := cj si
  obtain ⟨tj, htj⟩ := ci sj
  let F : H →+ H := ((T.ordinaryPartial i).comp (T.ordinaryPartial j) -
    (T.ordinaryPartial j).comp (T.ordinaryPartial i)).toAddMonoidHom
  let φ : H →+ P ⧸ (T.ordinaryIdeal ^ r • ⊤ : Submodule P P) :=
    (AdicCompletion.eval T.ordinaryIdeal P r).toAddMonoidHom
  refine sec3g_dense_zero T.ordinaryIdeal F φ (max ti tj) (fun y hy ↦ ?_) (fun p ↦ ?_) x
  · change (T.ordinaryPartial i (T.ordinaryPartial j y) -
      T.ordinaryPartial j (T.ordinaryPartial i y)).val r = 0
    rw [AdicCompletion.val_sub_apply,
      hsi _ (hti _ (sec3g_val_zero_of_le _ y (le_max_left _ _) hy)),
      hsj _ (htj _ (sec3g_val_zero_of_le _ y (le_max_right _ _) hy)), sub_zero]
  · change (T.ordinaryPartial i (T.ordinaryPartial j _) -
      T.ordinaryPartial j (T.ordinaryPartial i _)).val r = 0
    rw [hj, hi, hi, hj, sec3g_jacksonPolynomial_commute i j p, sub_self,
      AdicCompletion.val_zero_apply]

/-- Paper: Complete (A.3.4.12), p. 488. The ambient Jackson complex before changing coefficient module. -/
@[expose] def ordinaryComplex := jacksonComplex T.ordinaryPartial T.ordinaryPartial_commute

section

private theorem sec3g_coeff_partial (i : Fin T.vars) (hP : (∀ x : T.data.mixedSpan, T.partialOp i (T.data.toCompleted x) =
        T.data.toCompleted ⟨localPartial i x.val, T.partial_mem i x⟩) ∧
      ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (T.partialOp i x).val n = 0) (p : P) :
    T.partialOp i (T.coeff p) = T.coeff (jacksonPolynomial i p) := by
  obtain ⟨hD, -⟩ := hP
  have hv : ∀ q : P, ((q • T.data.generator (fun _ ↦ 0) : T.data.mixedSpan) :
      Localization (scalarDenoms P)) = algebraMap P (Localization (scalarDenoms P)) q := by
    intro q
    rw [Submodule.coe_smul, show ((T.data.generator (fun _ ↦ 0) : T.data.mixedSpan) :
      Localization (scalarDenoms P)) = T.data.mixed (fun _ ↦ 0) from rfl, T.data.mixed_zero,
      Algebra.smul_def, mul_one]
  rw [coeff, hD, coeff]
  congr 1
  apply Subtype.ext
  change localPartial i _ = _
  have hf := localPartial_fraction i p 1
  simp only [IsLocalization.mk'_one] at hf
  rw [hv, hf, hv]

private theorem sec3g_coeffMap_partial (i : Fin T.vars) (hP : (∀ x : T.data.mixedSpan, T.partialOp i (T.data.toCompleted x) =
        T.data.toCompleted ⟨localPartial i x.val, T.partial_mem i x⟩) ∧
      ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (T.partialOp i x).val n = 0) (x : H) :
    T.coeffMap (T.ordinaryPartial i x) = T.partialOp i (T.coeffMap x) := by
  obtain ⟨hk, ck⟩ := T.exists_coeffMap.exists.choose_spec
  obtain ⟨hD, cD⟩ := (T.exists_ordinaryPartial i).exists.choose_spec
  obtain ⟨hP1, cP⟩ := hP
  replace hk : ∀ p : P, T.coeffMap (algebraMap P H p) = T.coeff p := hk
  replace ck : ∀ n, ∃ r, ∀ x : H, x.val r = 0 → (T.coeffMap x).val n = 0 := ck
  replace hD : ∀ p : P, T.ordinaryPartial i (algebraMap P H p) =
      algebraMap P H (jacksonPolynomial i p) := hD
  replace cD : ∀ r, ∃ s, ∀ x : H, x.val s = 0 → (T.ordinaryPartial i x).val r = 0 := cD
  replace cP : ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (T.partialOp i x).val n = 0 := cP
  apply Subtype.ext
  funext n
  rw [← sub_eq_zero]
  obtain ⟨r, hr⟩ := ck n
  obtain ⟨s, hs⟩ := cD r
  obtain ⟨k, hk'⟩ := cP n
  obtain ⟨t, ht⟩ := ck k
  let F : H →+ M :=
    { toFun := fun y ↦ T.coeffMap (T.ordinaryPartial i y) - T.partialOp i (T.coeffMap y)
      map_zero' := by simp only [map_zero, sub_self]
      map_add' := fun y z ↦ by simp only [map_add]; abel }
  let φ : M →+ _ :=
    { toFun := fun y : M ↦ y.val n
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine sec3g_dense_zero T.ordinaryIdeal F φ (max s t) (fun y hy ↦ ?_) (fun p ↦ ?_) x
  · change (T.coeffMap (T.ordinaryPartial i y) - T.partialOp i (T.coeffMap y)).val n = 0
    rw [Submodule.coe_sub, Pi.sub_apply,
      hr _ (hs _ (sec3g_val_zero_of_le _ y (le_max_left _ _) hy)),
      hk' _ (ht _ (sec3g_val_zero_of_le _ y (le_max_right _ _) hy)), sub_zero]
  · change (T.coeffMap (T.ordinaryPartial i _) - T.partialOp i (T.coeffMap _)).val n = 0
    rw [hD, hk, hk, sec3g_coeff_partial T i ⟨hP1, cP⟩, sub_self]
    rfl

end

section
variable {d : ℕ} {M₁ N₁ : Type} [AddCommGroup M₁] [AddCommGroup N₁] [Module S M₁] [Module S N₁]
    {u : Fin d → M₁ →ₗ[S] M₁} {v : Fin d → N₁ →ₗ[S] N₁}

private def sec3g_coeffWedge (g : M₁ →ₗ[S] N₁) (n : ℕ) :
    ((Fin n ↪o Fin d) → M₁) →ₗ[S] ((Fin n ↪o Fin d) → N₁) :=
  LinearMap.pi fun I => g.comp (LinearMap.proj I)

private def sec3g_jacksonMap (hu : ∀ i j, Function.Commute (u i) (u j))
    (hv : ∀ i j, Function.Commute (v i) (v j)) (g : M₁ →ₗ[S] N₁)
    (hg : ∀ i x, g (u i x) = v i (g x)) : jacksonComplex u hu ⟶ jacksonComplex v hv :=
  CochainComplex.ofHom
  (fun n => ModuleCat.ofHom (sec3g_coeffWedge (d := d) g n)) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    have hd (n : ℕ) : (jacksonComplex u hu).d n (n+1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential u n) := by
      simp only [jacksonComplex, CochainComplex.of_d]
    have he (n : ℕ) : (jacksonComplex v hv).d n (n+1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential v n) := by
      simp only [jacksonComplex, CochainComplex.of_d]
    rw [hd, he]
    let z : (Fin n ↪o Fin d) → M₁ := x
    change g (Masullo.ADII.jacksonDifferential u n z I) =
      Masullo.ADII.jacksonDifferential v n (sec3g_coeffWedge g n z) I
    simp only [LinearMap.comp_apply, sec3g_coeffWedge, Masullo.ADII.jacksonDifferential,
      LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      map_sum, map_zsmul, hg])

end

/-- Paper: Complete (A.3.4.12), p. 488. The map k keeps every wedge and applies the coefficient map. -/
theorem exists_k : ∃ k : T.ordinaryComplex ⟶ T.complex,
    ∀ r x J, k.f r x J = T.coeffMap (x J) := by
  refine ⟨sec3g_jacksonMap T.ordinaryPartial_commute T.partial_commute
    (T.coeffMap.restrictScalars S) (fun i x ↦ ?_), fun r x J ↦ ?_⟩
  · exact sec3g_coeffMap_partial T i (T.partialOp_spec i) x
  · rfl

/-- Paper: Complete (A.3.4.12), p. 488. The cochain map from ordinary coefficients to the envelope. -/
def k : T.ordinaryComplex ⟶ T.complex := T.exists_k.choose

/-- Paper: Complete Definition A.3.4.11, p. 491. The coefficient map and ordinary derivative
extend their polynomial counterparts and k acts coefficientwise on all forms. -/
theorem ordinary_maps_spec :
    (∀ p : P, T.coeffMap (algebraMap P H p) = T.coeff p) ∧
    (∀ i (p : P), T.ordinaryPartial i (algebraMap P H p) = algebraMap P H (jacksonPolynomial i p)) ∧
    ∀ r x J, T.k.f r x J = T.coeffMap (x J) :=
  ⟨T.exists_coeffMap.exists.choose_spec.1,
    fun i ↦ (T.exists_ordinaryPartial i).exists.choose_spec.1, T.exists_k.choose_spec⟩

end PolynomialPresentation

/-- Paper: Complete Lemma A.3.4.2, p. 484. An augmented presentation at a chart retains its coordinate
variables and pairs its remaining variables with the regular equations. The matrix of
ordinary relative partial derivatives has invertible determinant on the quotient. -/
structure FramedPresentation {R : Type*} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) extends PolynomialPresentation R where
  coord : Fin d ↪ Fin vars
  auxiliary : Fin data.arity ≃ {j : Fin vars // j ∉ Set.range coord}
  extendsChart : data.ε.comp (MvPolynomial.rename coord) = g.map
  regular : data.RegularEquations
  jacobian : IsUnit (Matrix.of (fun i j : Fin data.arity ↦
    data.ε (MvPolynomial.pderiv (auxiliary j).val (data.equation i)))).det

section

private theorem sec3g_eval_ker_map {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  rw [← Ideal.map_pow]
  ext x
  have he : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
  have he' : AdicCompletion.evalₐ I n x = 0 ↔ AdicCompletion.eval I R n x = 0 := by
    constructor
    · intro hx
      rw [← AdicCompletion.factor_evalₐ_eq_eval I x (le_of_eq he.symm), hx, map_zero]
    · intro hx
      rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq he), hx, map_zero]
  rw [RingHom.mem_ker]
  change AdicCompletion.evalₐ I n x = 0 ↔ _
  rw [he', ← LinearMap.mem_ker,
    ← AdicCompletion.pow_smul_top_eq_ker_eval hI, Ideal.smul_top_eq_map]
  rfl

private theorem sec3g_factor_eval {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hmn : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  apply Ideal.Quotient.eq.mpr
  have ha : a.val m - a.val n ∈ (I ^ m • ⊤ : Ideal R) := SModEq.sub_mem.mp (a.property hmn)
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top, neg_sub] using
    (I ^ m • (⊤ : Ideal R)).neg_mem ha

private theorem sec3g_etale_lift {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    {D E : Type*} [CommRing D] [CommRing E] [Algebra S D] [Algebra S E]
    (p : D →ₐ[S] E) (hp : Function.Surjective p) (hn : IsNilpotent (RingHom.ker p.toRingHom))
    (f : MvPolynomial (Fin d) S →ₐ[S] D) (v : R →ₐ[S] E) (hv : p.comp f = v.comp g.map) :
    ∃! u : R →ₐ[S] D, p.comp u = v ∧ u.comp g.map = f := by
  let : Algebra (MvPolynomial (Fin d) S) R := g.map.toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin d) S) D := f.toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin d) S) E := (p.comp f).toRingHom.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin d) S) R := g.etale.toAlgebra
  let : IsScalarTower S (MvPolynomial (Fin d) S) R := IsScalarTower.of_algHom g.map
  let : IsScalarTower S (MvPolynomial (Fin d) S) D := IsScalarTower.of_algHom f
  let p' : D →ₐ[MvPolynomial (Fin d) S] E := { p.toRingHom with commutes' := fun _ ↦ rfl }
  let v' : R →ₐ[MvPolynomial (Fin d) S] E :=
    { v.toRingHom with commutes' := fun x ↦ (AlgHom.congr_fun hv x).symm }
  let u' := Algebra.FormallySmooth.liftOfSurjective v' p' hp hn
  let u := u'.restrictScalars S
  have hu (x : R) : p (u x) = v x :=
    Algebra.FormallySmooth.liftOfSurjective_apply v' p' hp hn x
  refine ⟨u, ⟨AlgHom.ext hu, AlgHom.ext u'.commutes⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  let w' : R →ₐ[MvPolynomial (Fin d) S] D := { w.toRingHom with commutes' := AlgHom.congr_fun hw' }
  have e : w' = u' := Algebra.FormallyUnramified.ext' p.toRingHom hn w' u'
    (fun x ↦ (AlgHom.congr_fun hw x).trans (hu x).symm)
  exact AlgHom.ext fun x ↦ AlgHom.congr_fun e x

private theorem sec3g_factor_nilpotent {A : Type*} [CommRing A] [Algebra S A] (I : Ideal A)
    (n : ℕ) (hn : n ≠ 0) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factorₐ S (Ideal.pow_le_self hn : I ^ n ≤ I)).toRingHom) := by
  use n
  change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn : I ^ n ≤ I)) ^ n = ⊥
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  exact Ideal.map_mk_eq_bot_of_le le_rfl

end

section

private theorem sec3g_range_succAbove {r d : ℕ} (J : Fin (r+1) ↪o Fin d) (a : Fin (r+1)) :
    Set.range J = insert (J a) (Set.range (a.succAboveOrderEmb.trans J)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x = a
    · exact Or.inl (congrArg J hx)
    · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hx
      exact Or.inr ⟨z, congrArg J hz⟩
  · rintro (rfl | ⟨z, rfl⟩)
    · exact ⟨a, rfl⟩
    · exact ⟨a.succAbove z, rfl⟩

private theorem sec3g_insert_cancel {α : Type*} {c : α} {A B : Set α} (hA : c ∉ A) (hB : c ∉ B)
    (h : insert c A = insert c B) : A = B := by
  ext y
  constructor
  · intro hy
    rcases (h ▸ Set.mem_insert_of_mem c hy : y ∈ insert c B) with rfl | h'
    · exact absurd hy hA
    · exact h'
  · intro hy
    rcases (h ▸ Set.mem_insert_of_mem c hy : y ∈ insert c A) with rfl | h'
    · exact absurd hy hB
    · exact h'

private theorem sec3g_notMem_succAbove {r d : ℕ} (J : Fin (r+1) ↪o Fin d) (a : Fin (r+1)) :
    J a ∉ Set.range (a.succAboveOrderEmb.trans J) := by
  rintro ⟨x, hx⟩
  exact Fin.succAbove_ne a x (J.injective hx)

/-- Deleting the position of a fixed value identifies the pointed larger tuples with the
tuples avoiding that value. -/
private theorem sec3g_sum_delete {r d : ℕ} {B : Type*} [AddCommMonoid B] (c : Fin d)
    (F : (Fin r ↪o Fin d) → B) (hF : ∀ J : Fin r ↪o Fin d, c ∈ Set.range J → F J = 0) :
    ∑ J' : Fin (r+1) ↪o Fin d, ∑ a : Fin (r+1),
      (if J' a = c then F (a.succAboveOrderEmb.trans J') else 0) =
        ∑ J : Fin r ↪o Fin d, F J := by
  have hR : ∑ J : Fin r ↪o Fin d, F J =
      ∑ J ∈ Finset.univ.filter (fun J : Fin r ↪o Fin d ↦ c ∉ Set.range J), F J := by
    refine (Finset.sum_filter_of_ne fun J _ hJ ↦ ?_).symm
    exact fun hc ↦ hJ (hF J hc)
  rw [hR, ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ ?_
  · rintro ⟨J', a⟩ hp
    replace hp := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp]
    exact sec3g_notMem_succAbove J' a
  · rintro ⟨J1, a1⟩ h1 ⟨J2, a2⟩ h2 heq
    replace h1 : J1 a1 = c := (Finset.mem_filter.mp h1).2
    replace h2 : J2 a2 = c := (Finset.mem_filter.mp h2).2
    have e : J1 = J2 := OrderEmbedding.range_inj_of_wellFoundedGT.mp (by
      rw [sec3g_range_succAbove J1 a1, sec3g_range_succAbove J2 a2, h1, h2]
      exact congrArg (fun K : Fin r ↪o Fin d ↦ insert c (Set.range K)) heq)
    subst e
    have e' : a1 = a2 := J1.injective (h1.trans h2.symm)
    rw [e']
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    have hc : c ∉ Finset.univ.image J := by
      intro hc
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hc
      exact hJ ⟨x, hx⟩
    have hcard : (insert c (Finset.univ.image J)).card = r + 1 := by
      rw [Finset.card_insert_of_notMem hc, Finset.card_image_of_injective _ J.injective,
        Finset.card_univ, Fintype.card_fin]
    have hrange : Set.range ((insert c (Finset.univ.image J)).orderEmbOfFin hcard) =
        insert c (Set.range J) := by
      rw [Finset.range_orderEmbOfFin, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
    obtain ⟨a, ha⟩ : c ∈ Set.range ((insert c (Finset.univ.image J)).orderEmbOfFin hcard) := by
      rw [hrange]
      exact Set.mem_insert _ _
    refine ⟨((insert c (Finset.univ.image J)).orderEmbOfFin hcard, a), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · apply OrderEmbedding.range_inj_of_wellFoundedGT.mp
      refine sec3g_insert_cancel (c := c) ?_ hJ ?_
      · have hn := sec3g_notMem_succAbove
          ((insert c (Finset.univ.image J)).orderEmbOfFin hcard) a
        rwa [ha] at hn
      · rw [← hrange, sec3g_range_succAbove _ a, ha]
  · intros
    rfl


/-- Sign of the retained block between two increasing tuples. -/
private def sec3g_sgn {d v r : ℕ} (coord : Fin d ↪ Fin v) (I : Fin r ↪o Fin v)
    (J : Fin r ↪o Fin d) : S :=
  (Matrix.of fun s t : Fin r ↦ if I s = coord (J t) then (1 : S) else 0).det

private theorem sec3g_sgn_laplace {d v r : ℕ} (coord : Fin d ↪ Fin v) (I : Fin (r+1) ↪o Fin v)
    (J : Fin (r+1) ↪o Fin d) (a : Fin (r+1)) :
    sec3g_sgn coord I J = ∑ j : Fin (r+1), (-1 : S) ^ (j.val + a.val) *
      (if I j = coord (J a) then 1 else 0) *
        sec3g_sgn coord (j.succAboveOrderEmb.trans I) (a.succAboveOrderEmb.trans J) := by
  rw [sec3g_sgn, Matrix.det_succ_column _ a]
  rfl

private theorem sec3g_sgn_eq_zero {d v r : ℕ} (coord : Fin d ↪ Fin v) (I : Fin (r+1) ↪o Fin v)
    (j : Fin (r+1)) (J : Fin r ↪o Fin d) {c : Fin d} (hc : I j = coord c)
    (hJ : c ∈ Set.range J) : sec3g_sgn coord (j.succAboveOrderEmb.trans I) J = 0 := by
  obtain ⟨t, rfl⟩ := hJ
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  exact ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ Fin.succAbove_ne j s (I.injective (e.trans hc.symm)))

/-- The sign identity behind the cochain property of a pulled-back section. -/
private theorem sec3g_ell_core {d v : ℕ} (coord : Fin d ↪ Fin v) {A B : Type*}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (jac : Fin d → A →ₗ[S] A) (D : Fin v → B →ₗ[S] B) (s : A →ₗ[S] B)
    (H1 : ∀ c a, D (coord c) (s a) = s (jac c a))
    (H2 : ∀ i, i ∉ Set.range coord → ∀ a, D i (s a) = 0)
    (r : ℕ) (ω : (Fin r ↪o Fin d) → A) (I : Fin (r+1) ↪o Fin v) :
    ∑ J' : Fin (r+1) ↪o Fin d, sec3g_sgn coord I J' •
        s (∑ a : Fin (r+1), (-1 : S) ^ a.val • jac (J' a) (ω (a.succAboveOrderEmb.trans J'))) =
      ∑ j : Fin (r+1), (-1 : S) ^ j.val • D (I j)
        (∑ J : Fin r ↪o Fin d, sec3g_sgn coord (j.succAboveOrderEmb.trans I) J • s (ω J)) := by
  have hsq (a : ℕ) : (-1 : S) ^ a * (-1) ^ a = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have step (J' : Fin (r+1) ↪o Fin d) (a : Fin (r+1)) :
      (sec3g_sgn coord I J' * (-1 : S) ^ a.val) •
          D (coord (J' a)) (s (ω (a.succAboveOrderEmb.trans J'))) =
        ∑ j : Fin (r+1), (-1 : S) ^ j.val • (if I j = coord (J' a) then
          sec3g_sgn coord (j.succAboveOrderEmb.trans I) (a.succAboveOrderEmb.trans J') •
            D (I j) (s (ω (a.succAboveOrderEmb.trans J'))) else 0) := by
    rw [sec3g_sgn_laplace coord I J' a, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [← hij, smul_smul]
      congr 1
      linear_combination ((-1 : S) ^ j.val *
        sec3g_sgn coord (j.succAboveOrderEmb.trans I) (a.succAboveOrderEmb.trans J')) * hsq a.val
    · rw [mul_zero, zero_mul, zero_mul, zero_smul, smul_zero]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← H1]
  simp only [step]
  rw [Finset.sum_congr rfl fun J' _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [← Finset.smul_sum, ← smul_smul]
  congr 1
  by_cases hj : I j ∈ Set.range coord
  · obtain ⟨c, hc⟩ := hj
    have key := sec3g_sum_delete c
      (fun J : Fin r ↪o Fin d ↦ sec3g_sgn coord (j.succAboveOrderEmb.trans I) J •
        D (I j) (s (ω J)))
      (fun J hJ ↦ by rw [sec3g_sgn_eq_zero coord I j J hc.symm hJ, zero_smul])
    rw [← key]
    refine Finset.sum_congr rfl fun J' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    refine if_congr ?_ rfl rfl
    rw [← hc, coord.injective.eq_iff, eq_comm]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro J _
      rw [H2 _ hj, smul_zero]
    · intro J' _
      exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hj ⟨_, e.symm⟩)

private def sec3g_ellWedge {d v : ℕ} (coord : Fin d ↪ Fin v) {A B : Type*}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] (s : A →ₗ[S] B) (r : ℕ) :
    ((Fin r ↪o Fin d) → A) →ₗ[S] ((Fin r ↪o Fin v) → B) :=
  LinearMap.pi fun I ↦ ∑ J : Fin r ↪o Fin d, sec3g_sgn coord I J • s.comp (LinearMap.proj J)

private theorem sec3g_ellWedge_apply {d v : ℕ} (coord : Fin d ↪ Fin v) {A B : Type*}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] (s : A →ₗ[S] B) (r : ℕ)
    (ω : (Fin r ↪o Fin d) → A) (I : Fin r ↪o Fin v) :
    sec3g_ellWedge coord s r ω I = ∑ J : Fin r ↪o Fin d, sec3g_sgn coord I J • s (ω J) := by
  simp only [sec3g_ellWedge, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

end

namespace FramedPresentation
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
    (T : FramedPresentation g)
local notation "P" => P[T.vars]
local notation "H" => AdicCompletion T.ordinaryIdeal P
local notation "Rhat" => AdicCompletion (hIdeal R) R

section

private theorem sec3g_ker_le : RingHom.ker T.data.ε ≤ T.ordinaryIdeal := fun _ hx ↦
  Ideal.mem_sup_right hx

private theorem sec3g_h_mem : algebraMap S P h ∈ T.ordinaryIdeal :=
  Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))

/-- Reduction from R to the common special quotient P/I = R/hR. -/
private def sec3g_special : R →ₐ[S] P ⧸ T.ordinaryIdeal :=
  (Ideal.Quotient.factorₐ S T.sec3g_ker_le).comp
    (Ideal.quotientKerAlgEquivOfSurjective T.data.onto).symm.toAlgHom

private theorem sec3g_special_apply (p : P) :
    T.sec3g_special (T.data.ε p) = Ideal.Quotient.mk _ p := by
  rw [sec3g_special, AlgHom.comp_apply]
  exact congrArg (Ideal.Quotient.factorₐ S T.sec3g_ker_le)
    (Ideal.quotientKerAlgEquivOfSurjective_symm_apply T.data.onto p)

private def sec3g_frame (n : ℕ) : MvPolynomial (Fin d) S →ₐ[S] P ⧸ T.ordinaryIdeal ^ n :=
  (Ideal.Quotient.mkₐ S _).comp (MvPolynomial.rename T.coord)

private def sec3g_proj (n : ℕ) : P ⧸ T.ordinaryIdeal ^ (n+1) →ₐ[S] P ⧸ T.ordinaryIdeal :=
  Ideal.Quotient.factorₐ S (Ideal.pow_le_self n.succ_ne_zero)

private theorem sec3g_lift_exists (n : ℕ) : ∃! u : R →ₐ[S] P ⧸ T.ordinaryIdeal ^ (n+1),
    (T.sec3g_proj n).comp u = T.sec3g_special ∧ u.comp g.map = T.sec3g_frame (n+1) := by
  refine sec3g_etale_lift g (T.sec3g_proj n)
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_self n.succ_ne_zero))
    (sec3g_factor_nilpotent _ _ n.succ_ne_zero) _ _ ?_
  refine AlgHom.ext fun x ↦ ?_
  rw [← T.extendsChart, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    sec3g_special_apply]
  rfl

private def sec3g_lift (n : ℕ) : R →ₐ[S] P ⧸ T.ordinaryIdeal ^ n :=
  (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right n.le_succ)).comp
    (T.sec3g_lift_exists n).exists.choose

private theorem sec3g_lift_eq (n : ℕ) (ψ : R →ₐ[S] P ⧸ T.ordinaryIdeal ^ (n+1))
    (h1 : (T.sec3g_proj n).comp ψ = T.sec3g_special) (h2 : ψ.comp g.map = T.sec3g_frame (n+1)) :
    (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right n.le_succ)).comp ψ = T.sec3g_lift n := by
  rw [sec3g_lift, (T.sec3g_lift_exists n).unique ⟨h1, h2⟩ (T.sec3g_lift_exists n).exists.choose_spec]

private theorem sec3g_lift_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right hle)).comp (T.sec3g_lift n) =
      T.sec3g_lift m := by
  obtain ⟨h1, h2⟩ := (T.sec3g_lift_exists n).exists.choose_spec
  rw [sec3g_lift, ← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp]
  have hle' : T.ordinaryIdeal ^ (n+1) ≤ T.ordinaryIdeal ^ (m+1) :=
    Ideal.pow_le_pow_right (Nat.succ_le_succ hle)
  rw [show (Ideal.Quotient.factorₐ S ((Ideal.pow_le_pow_right n.le_succ).trans
      (Ideal.pow_le_pow_right hle)) : P ⧸ T.ordinaryIdeal ^ (n+1) →ₐ[S] _) =
      (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right m.le_succ)).comp
        (Ideal.Quotient.factorₐ S hle') from by rw [Ideal.Quotient.factorₐ_comp], AlgHom.comp_assoc]
  refine T.sec3g_lift_eq m _ ?_ ?_
  · rw [← AlgHom.comp_assoc, sec3g_proj, Ideal.Quotient.factorₐ_comp]
    exact h1
  · rw [AlgHom.comp_assoc, h2, sec3g_frame, sec3g_frame, ← AlgHom.comp_assoc,
      Ideal.Quotient.factorₐ_comp_mk]

private theorem sec3g_lift_kill (n : ℕ) (a : R) (ha : a ∈ hIdeal R ^ n) : T.sec3g_lift n a = 0 := by
  rw [hIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [map_mul, map_pow, AlgHom.map_algebraMap, IsScalarTower.algebraMap_apply S P,
    Ideal.Quotient.algebraMap_eq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow T.sec3g_h_mem n), mul_zero]

private def sec3g_levelSec (n : ℕ) : Rhat →ₐ[S] P ⧸ T.ordinaryIdeal ^ n :=
  (Ideal.Quotient.liftₐ (hIdeal R ^ n) (T.sec3g_lift n) (T.sec3g_lift_kill n)).comp
    ((AdicCompletion.evalₐ (hIdeal R) n).restrictScalars S)

private theorem sec3g_levelSec_apply (n : ℕ) (x : Rhat) (y : R)
    (hy : AdicCompletion.evalₐ (hIdeal R) n x = Ideal.Quotient.mk _ y) :
    T.sec3g_levelSec n x = T.sec3g_lift n y := by
  rw [sec3g_levelSec, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hy]
  rfl

private theorem sec3g_levelSec_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right hle)).comp (T.sec3g_levelSec n) =
      T.sec3g_levelSec m := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal R) n x)
  have hm : AdicCompletion.evalₐ (hIdeal R) m x = Ideal.Quotient.mk _ y := by
    rw [← sec3g_factor_eval _ hle x, ← hy]
    rfl
  rw [AlgHom.comp_apply, T.sec3g_levelSec_apply n x y hy.symm, T.sec3g_levelSec_apply m x y hm,
    ← T.sec3g_lift_compat hle, AlgHom.comp_apply]

private def sec3g_sec : Rhat →ₐ[S] H :=
  AdicCompletion.liftAlgHom T.ordinaryIdeal T.sec3g_levelSec T.sec3g_levelSec_compat

end

section

private theorem sec3g_evalOne_eq (n : ℕ) (x : H) :
    T.sec3g_proj n (AdicCompletion.evalₐ T.ordinaryIdeal (n+1) x) =
      AdicCompletion.evalOneₐ T.ordinaryIdeal x := by
  rw [← AdicCompletion.factorₐ_evalₐ_one, ← sec3g_factor_eval _ (Nat.succ_pos n) x,
    Ideal.Quotient.factor_comp_apply]
  rfl

private theorem sec3g_eval_h_pow (n : ℕ) (c : H) :
    AdicCompletion.evalₐ T.ordinaryIdeal n (algebraMap S H h ^ n * c) = 0 := by
  have e : AdicCompletion.evalₐ T.ordinaryIdeal n (algebraMap S H h) =
      algebraMap S (P ⧸ T.ordinaryIdeal ^ n) h :=
    ((AdicCompletion.evalₐ T.ordinaryIdeal n).restrictScalars S).commutes h
  rw [map_mul, map_pow, e, IsScalarTower.algebraMap_apply S P (P ⧸ T.ordinaryIdeal ^ n),
    Ideal.Quotient.algebraMap_eq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow T.sec3g_h_mem n), zero_mul]

private theorem sec3g_sec_reduce (t : Rhat →ₐ[S] H) (n : ℕ) (x : Rhat) (y : R)
    (hy : AdicCompletion.evalₐ (hIdeal R) n x = Ideal.Quotient.mk _ y) :
    AdicCompletion.evalₐ T.ordinaryIdeal n (t x) =
      AdicCompletion.evalₐ T.ordinaryIdeal n (t (algebraMap R Rhat y)) := by
  have hmem : x - algebraMap R Rhat y ∈ RingHom.ker (AdicCompletion.evalₐ (hIdeal R) n).toRingHom := by
    rw [RingHom.mem_ker]
    change AdicCompletion.evalₐ (hIdeal R) n (x - algebraMap R Rhat y) = 0
    rw [map_sub, hy, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, sub_self]
  have e : (hIdeal R).map (algebraMap R Rhat) =
      Ideal.span {algebraMap R Rhat (algebraMap S R h)} :=
    (Ideal.map_span (algebraMap R Rhat) {algebraMap S R h}).trans (by rw [Set.image_singleton])
  rw [sec3g_eval_ker_map (hIdeal R) (Submodule.fg_span_singleton _), e,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hc, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply S R Rhat, AlgHom.commutes, mul_comm]
  exact T.sec3g_eval_h_pow n _

private theorem sec3g_sec_key (t : Rhat →ₐ[S] H)
    (ht1 : ∀ i, t (g.coord i) = algebraMap P H (MvPolynomial.X (T.coord i)))
    (ht2 : ∀ p : P, AdicCompletion.evalOneₐ T.ordinaryIdeal
      (t (algebraMap R Rhat (T.data.ε p))) = Ideal.Quotient.mk T.ordinaryIdeal p)
    (n : ℕ) (r : R) :
    AdicCompletion.evalₐ T.ordinaryIdeal n (t (algebraMap R Rhat r)) = T.sec3g_lift n r := by
  let ψ : R →ₐ[S] P ⧸ T.ordinaryIdeal ^ (n+1) :=
    ((AdicCompletion.evalₐ T.ordinaryIdeal (n+1)).restrictScalars S).comp
      (t.comp (IsScalarTower.toAlgHom S R Rhat))
  have h1 : (T.sec3g_proj n).comp ψ = T.sec3g_special := by
    refine AlgHom.ext fun r ↦ ?_
    obtain ⟨p, rfl⟩ := T.data.onto r
    rw [AlgHom.comp_apply, sec3g_special_apply, ← ht2 p]
    exact T.sec3g_evalOne_eq n _
  have h2 : ψ.comp g.map = T.sec3g_frame (n+1) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    have := ht1 i
    rw [Chart.coord] at this
    simp only [ψ, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, AlgHom.restrictScalars_apply]
    rw [this]
    simp only [sec3g_frame, AlgHom.comp_apply, MvPolynomial.rename_X, Ideal.Quotient.mkₐ_eq_mk,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of]
  rw [← T.sec3g_lift_eq n ψ h1 h2, ← sec3g_factor_eval _ n.le_succ]
  rfl

end

/-- Paper: Complete Proposition A.3.3.15, p. 477. The coefficient section fixes the chart parameters
and induces the identity on the common quotient R/h. -/
theorem exists_section : ∃! s : Rhat →ₐ[S] H,
    (∀ i, s (g.coord i) = algebraMap P H (MvPolynomial.X (T.coord i))) ∧
    ∀ p : P, AdicCompletion.evalOneₐ T.ordinaryIdeal
      (s (algebraMap R Rhat (T.data.ε p))) = Ideal.Quotient.mk T.ordinaryIdeal p := by
  have hEval (n : ℕ) (x : Rhat) :
      AdicCompletion.evalₐ T.ordinaryIdeal n (T.sec3g_sec x) = T.sec3g_levelSec n x :=
    AdicCompletion.evalₐ_liftAlgHom _ _ T.sec3g_levelSec_compat n x
  have hAlg (n : ℕ) (r : R) :
      AdicCompletion.evalₐ T.ordinaryIdeal n (T.sec3g_sec (algebraMap R Rhat r)) =
        T.sec3g_lift n r := by
    rw [hEval]
    refine T.sec3g_levelSec_apply n _ r ?_
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of]
  refine ⟨T.sec3g_sec, ⟨fun i ↦ ?_, fun p ↦ ?_⟩, ?_⟩
  · refine AdicCompletion.ext_evalₐ fun n ↦ ?_
    rw [Chart.coord, hAlg, sec3g_lift, AlgHom.comp_apply, ← AlgHom.comp_apply _ g.map,
      (T.sec3g_lift_exists n).exists.choose_spec.2, sec3g_frame]
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.factorₐ_apply_mk, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AdicCompletion.evalₐ_of]
  · have h1 := hAlg 1 (T.data.ε p)
    rw [← T.sec3g_evalOne_eq 0]
    change T.sec3g_proj 0 (AdicCompletion.evalₐ _ 1 _) = _
    rw [h1, sec3g_lift, ← AlgHom.comp_apply, sec3g_proj, ← AlgHom.comp_assoc,
      Ideal.Quotient.factorₐ_comp]
    exact (AlgHom.congr_fun (T.sec3g_lift_exists 1).exists.choose_spec.1 (T.data.ε p)).trans
      (T.sec3g_special_apply p)
  · rintro t ⟨ht1, ht2⟩
    refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal R) n x)
    rw [T.sec3g_sec_reduce t n x y hy.symm, T.sec3g_sec_reduce T.sec3g_sec n x y hy.symm,
      T.sec3g_sec_key t ht1 ht2 n y, hAlg]

/-- Paper: Complete Proposition A.3.3.15, p. 477. The lifted section into the ordinary complete ring. -/
def sectionMap : Rhat →ₐ[S] H := T.exists_section.exists.choose

section

private theorem sec3g_val_iff_eval {A : Type*} [CommRing A] (I : Ideal A) (n : ℕ)
    (x : AdicCompletion I A) : x.val n = 0 ↔ AdicCompletion.evalₐ I n x = 0 := by
  have he : (I ^ n • ⊤ : Ideal A) = I ^ n := by simp
  change AdicCompletion.eval I A n x = 0 ↔ _
  constructor
  · intro hx
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq he), hx, map_zero]
  · intro hx
    rw [← AdicCompletion.factor_evalₐ_eq_eval I x (le_of_eq he.symm), hx, map_zero]

private theorem sec3g_Ch_mem : (MvPolynomial.C h : P) ∈ T.ordinaryIdeal := by
  rw [← MvPolynomial.algebraMap_eq]
  exact T.sec3g_h_mem

private theorem sec3g_shift_pow_mem (i : Fin T.vars) (n : ℕ) {a : P}
    (ha : a ∈ T.ordinaryIdeal ^ n) : jacksonShift i a ∈ T.ordinaryIdeal ^ n := by
  have hle : T.ordinaryIdeal.map (jacksonShift i).toRingHom ≤ T.ordinaryIdeal :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      sec3g_shift_mem T.ordinaryIdeal T.sec3g_Ch_mem i hx
  have hm := Ideal.mem_map_of_mem (jacksonShift i).toRingHom ha
  rw [Ideal.map_pow] at hm
  exact Ideal.pow_right_mono hle n hm

private def sec3g_shiftLevel (i : Fin T.vars) (n : ℕ) : H →ₐ[S] P ⧸ T.ordinaryIdeal ^ n :=
  (Ideal.Quotient.liftₐ (T.ordinaryIdeal ^ n) ((Ideal.Quotient.mkₐ S _).comp (jacksonShift i))
    (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (T.sec3g_shift_pow_mem i n ha))).comp
    ((AdicCompletion.evalₐ T.ordinaryIdeal n).restrictScalars S)

private theorem sec3g_shiftLevel_apply (i : Fin T.vars) (n : ℕ) (x : H) (y : P)
    (hy : AdicCompletion.evalₐ T.ordinaryIdeal n x = Ideal.Quotient.mk _ y) :
    T.sec3g_shiftLevel i n x = Ideal.Quotient.mk _ (jacksonShift i y) := by
  rw [sec3g_shiftLevel, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hy]
  rfl

private theorem sec3g_shiftLevel_compat (i : Fin T.vars) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right hle)).comp (T.sec3g_shiftLevel i n) =
      T.sec3g_shiftLevel i m := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ T.ordinaryIdeal n x)
  have hm : AdicCompletion.evalₐ T.ordinaryIdeal m x = Ideal.Quotient.mk _ y := by
    rw [← sec3g_factor_eval _ hle x, ← hy]
    rfl
  rw [AlgHom.comp_apply, T.sec3g_shiftLevel_apply i n x y hy.symm,
    T.sec3g_shiftLevel_apply i m x y hm]
  rfl

/-- The scaling of one ambient variable by q on the ordinary completion. -/
private def sec3g_shift (i : Fin T.vars) : H →ₐ[S] H :=
  AdicCompletion.liftAlgHom T.ordinaryIdeal (T.sec3g_shiftLevel i) (T.sec3g_shiftLevel_compat i)

private theorem sec3g_shift_eval (i : Fin T.vars) (n : ℕ) (x : H) :
    AdicCompletion.evalₐ T.ordinaryIdeal n (T.sec3g_shift i x) = T.sec3g_shiftLevel i n x :=
  AdicCompletion.evalₐ_liftAlgHom _ _ (T.sec3g_shiftLevel_compat i) n x

private theorem sec3g_shift_alg (i : Fin T.vars) (p : P) :
    T.sec3g_shift i (algebraMap P H p) = algebraMap P H (jacksonShift i p) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [sec3g_shift_eval, T.sec3g_shiftLevel_apply i n _ p (by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of])]
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.evalₐ_of]

/-- Paper: Complete §A.3.3.5. Multiplication by hV recovers the scaling difference on H. -/
private theorem sec3g_shift_spec (i : Fin T.vars) (x : H) :
    algebraMap P H (MvPolynomial.C h * MvPolynomial.X i) * T.ordinaryPartial i x =
      T.sec3g_shift i x - x := by
  have cP : ∀ r, ∃ s, ∀ x : H, x.val s = 0 → (T.ordinaryPartial i x).val r = 0 :=
    (T.exists_ordinaryPartial i).exists.choose_spec.2
  have hD : ∀ p : P, T.ordinaryPartial i (algebraMap P H p) =
      algebraMap P H (jacksonPolynomial i p) :=
    (T.exists_ordinaryPartial i).exists.choose_spec.1
  let D : H →+ H := (AddMonoidHom.mulLeft (algebraMap P H (MvPolynomial.C h * MvPolynomial.X i))).comp
    (T.ordinaryPartial i).toAddMonoidHom
  let E : H →+ H := (T.sec3g_shift i).toRingHom.toAddMonoidHom - AddMonoidHom.id H
  have hDE : D = E := by
    refine sec3g_ext_cont T.ordinaryIdeal D E (fun r ↦ ?_) (fun r ↦ ⟨r, fun x hx ↦ ?_⟩)
      (fun p ↦ ?_)
    · obtain ⟨s, hs⟩ := cP r
      refine ⟨s, fun x hx ↦ ?_⟩
      change (algebraMap P H _ * T.ordinaryPartial i x).val r = 0
      rw [← Algebra.smul_def, AdicCompletion.val_smul_apply, hs x hx, smul_zero]
    · change (T.sec3g_shift i x - x).val r = 0
      rw [AdicCompletion.val_sub_apply, hx, sub_zero, sec3g_val_iff_eval, sec3g_shift_eval,
        T.sec3g_shiftLevel_apply i r x 0 (by
          rw [(sec3g_val_iff_eval _ r x).mp hx, map_zero]), map_zero, map_zero]
    · change algebraMap P H _ * T.ordinaryPartial i (algebraMap P H p) =
        T.sec3g_shift i (algebraMap P H p) - algebraMap P H p
      rw [hD p, ← map_mul, Masullo.ADII.jacksonPolynomial_difference,
        map_sub, sec3g_shift_alg]
  exact DFunLike.congr_fun hDE x

/-- Paper: Complete §A.3.3.5. Multiplication by hV is injective on the flat completion. -/
private theorem sec3g_factor_cancel (i : Fin T.vars) {y : H}
    (hy : algebraMap P H (MvPolynomial.C h * MvPolynomial.X i) * y = 0) : y = 0 := by
  have hne : (MvPolynomial.C h * MvPolynomial.X i : P) ≠ 0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr (Polynomial.X_ne_C (1 : ℤ))))
      (MvPolynomial.X_ne_zero i)
  have reg : IsSMulRegular P (MvPolynomial.C h * MvPolynomial.X i : P) :=
    fun a b hab ↦ mul_left_cancel₀ hne hab
  have reg' : IsSMulRegular H (algebraMap P H (MvPolynomial.C h * MvPolynomial.X i)) :=
    IsSMulRegular.of_flat reg
  refine reg' ?_
  change algebraMap P H _ • y = algebraMap P H _ • (0 : H)
  rw [smul_eq_mul, smul_zero, hy]

private theorem sec3g_evalOne_alg (p : P) (hp : p ∈ T.ordinaryIdeal) :
    AdicCompletion.evalOneₐ T.ordinaryIdeal (algebraMap P H p) = 0 := by
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hp]

private theorem sec3g_evalOne_shift (i : Fin T.vars) (x : H) :
    AdicCompletion.evalOneₐ T.ordinaryIdeal (T.sec3g_shift i x) =
      AdicCompletion.evalOneₐ T.ordinaryIdeal x := by
  have e : T.sec3g_shift i x =
      x + algebraMap P H (MvPolynomial.C h * MvPolynomial.X i) * T.ordinaryPartial i x := by
    rw [T.sec3g_shift_spec i x, add_sub_cancel]
  rw [e, map_add, map_mul, T.sec3g_evalOne_alg _ (Ideal.mul_mem_right _ _ T.sec3g_Ch_mem),
    zero_mul, add_zero]

/-- Paper: Complete (A.3.3.34), p. 478. Formal étale uniqueness of maps out of the completed chart ring. -/
private theorem sec3g_hom_unique (t₁ t₂ : Rhat →ₐ[S] H)
    (hc : ∀ c, t₁ (g.coord c) = t₂ (g.coord c))
    (h1 : ∀ r : R, AdicCompletion.evalOneₐ T.ordinaryIdeal (t₁ (algebraMap R Rhat r)) =
      AdicCompletion.evalOneₐ T.ordinaryIdeal (t₂ (algebraMap R Rhat r))) : t₁ = t₂ := by
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal R) n x)
  rw [T.sec3g_sec_reduce t₁ n x y hy.symm, T.sec3g_sec_reduce t₂ n x y hy.symm]
  let ψ (t : Rhat →ₐ[S] H) : R →ₐ[S] P ⧸ T.ordinaryIdeal ^ (n+1) :=
    ((AdicCompletion.evalₐ T.ordinaryIdeal (n+1)).restrictScalars S).comp
      (t.comp (IsScalarTower.toAlgHom S R Rhat))
  have key : ψ t₁ = ψ t₂ := by
    have hex := sec3g_etale_lift g (T.sec3g_proj n)
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_self n.succ_ne_zero))
      (sec3g_factor_nilpotent _ _ n.succ_ne_zero) ((ψ t₂).comp g.map)
      ((T.sec3g_proj n).comp (ψ t₂)) rfl
    refine hex.unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · refine AlgHom.ext fun r ↦ ?_
      exact (T.sec3g_evalOne_eq n _).trans ((h1 r).trans (T.sec3g_evalOne_eq n _).symm)
    · refine MvPolynomial.algHom_ext fun c ↦ ?_
      have hcc := hc c
      rw [Chart.coord] at hcc
      simp only [ψ, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, AlgHom.restrictScalars_apply]
      rw [hcc]
  have hk := AlgHom.congr_fun key y
  rw [← sec3g_factor_eval _ n.le_succ, ← sec3g_factor_eval _ n.le_succ (t₂ _)]
  exact congrArg _ hk

private theorem sec3g_section_coord (c : Fin d) :
    T.sectionMap (g.coord c) = algebraMap P H (MvPolynomial.X (T.coord c)) :=
  T.exists_section.exists.choose_spec.1 c

private theorem sec3g_factor_split (i : Fin T.vars) :
    algebraMap P H (MvPolynomial.C h * MvPolynomial.X i) =
      algebraMap S H h * algebraMap P H (MvPolynomial.X i) := by
  rw [map_mul, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply S P H]

/-- Paper: Complete (A.3.3.34), p. 478. The auxiliary operators kill the section. -/
private theorem sec3g_partial_section_aux (i : Fin T.vars) (hi : i ∉ Set.range T.coord)
    (b : Rhat) : T.ordinaryPartial i (T.sectionMap b) = 0 := by
  have hσ : (T.sec3g_shift i).comp T.sectionMap = T.sectionMap := by
    refine T.sec3g_hom_unique _ _ (fun c ↦ ?_) (fun r ↦ ?_)
    · rw [AlgHom.comp_apply, T.sec3g_section_coord c, sec3g_shift_alg, jacksonShift,
        MvPolynomial.aeval_X, ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hi ⟨c, e⟩)]
    · exact T.sec3g_evalOne_shift i _
  have e := T.sec3g_shift_spec i (T.sectionMap b)
  rw [show T.sec3g_shift i (T.sectionMap b) = T.sectionMap b from AlgHom.congr_fun hσ b,
    sub_self] at e
  exact T.sec3g_factor_cancel i e

/-- Paper: Complete (A.3.3.34), p. 478. The retained operators correspond under the section. -/
private theorem sec3g_partial_section_coord (c : Fin d) (b : Rhat) :
    T.ordinaryPartial (T.coord c) (T.sectionMap b) = T.sectionMap (g.jackson c b) := by
  obtain ⟨-, -, -, hαc⟩ := g.scaling_spec c
  have hEvH : AdicCompletion.evalOneₐ T.ordinaryIdeal (algebraMap S H h) = 0 := by
    rw [IsScalarTower.algebraMap_apply S P H]
    exact T.sec3g_evalOne_alg _ T.sec3g_h_mem
  have hσ : (T.sec3g_shift (T.coord c)).comp T.sectionMap =
      T.sectionMap.comp (g.scaling c).toAlgHom := by
    refine T.sec3g_hom_unique _ _ (fun c' ↦ ?_) (fun r ↦ ?_)
    · rw [AlgHom.comp_apply, T.sec3g_section_coord c', sec3g_shift_alg]
      change _ = T.sectionMap (g.scaling c (g.coord c'))
      rw [hαc c', jacksonShift, MvPolynomial.aeval_X]
      by_cases hcc : c' = c
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcc),
          ite_eq_left_of_eq_true _ _ (eq_true (congrArg T.coord hcc)), map_mul, map_mul,
          AlgHom.commutes,
          T.sec3g_section_coord c', ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply S P H]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcc),
          ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hcc (T.coord.injective e)),
          T.sec3g_section_coord c']
    · rw [AlgHom.comp_apply, T.sec3g_evalOne_shift]
      change _ = AdicCompletion.evalOneₐ T.ordinaryIdeal
        (T.sectionMap (g.scaling c (algebraMap R Rhat r)))
      have e : g.scaling c (algebraMap R Rhat r) = algebraMap R Rhat r +
          algebraMap S Rhat h * (g.coord c * g.jackson c (algebraMap R Rhat r)) := by
        rw [← mul_assoc, g.jackson_spec c, add_sub_cancel]
      rw [e, map_add, map_mul, AlgHom.commutes, map_add, map_mul, hEvH, zero_mul, add_zero]
  have e := T.sec3g_shift_spec (T.coord c) (T.sectionMap b)
  have e2 : T.sec3g_shift (T.coord c) (T.sectionMap b) = T.sectionMap (g.scaling c b) :=
    AlgHom.congr_fun hσ b
  have e3 := congrArg T.sectionMap (g.jackson_spec c b)
  rw [map_mul, map_mul, AlgHom.commutes, T.sec3g_section_coord c, map_sub] at e3
  have hz : algebraMap P H (MvPolynomial.C h * MvPolynomial.X (T.coord c)) *
      (T.ordinaryPartial (T.coord c) (T.sectionMap b) - T.sectionMap (g.jackson c b)) = 0 := by
    rw [mul_sub, e, e2, T.sec3g_factor_split, e3, sub_self]
  exact sub_eq_zero.mp (T.sec3g_factor_cancel _ hz)

end

section

/-- Reduction of (3.3.34): once the section intertwines the coordinate operators as in
(3.3.33), wedge-wise pullback with the block sign is a cochain map. -/
private theorem sec3g_ell_of_comm
    (H1 : ∀ c (b : Rhat), T.ordinaryPartial (T.coord c) (T.sectionMap b) =
      T.sectionMap (g.jackson c b))
    (H2 : ∀ i, i ∉ Set.range T.coord → ∀ b : Rhat, T.ordinaryPartial i (T.sectionMap b) = 0) :
    ∃ l : g.complex ⟶ T.ordinaryComplex,
      ∀ r (J : Fin r ↪o Fin d) (I : Fin r ↪o Fin T.vars) (b : Rhat),
        l.f r (fun K ↦ if K = J then b else 0) I =
          (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : S) else 0).det •
            T.sectionMap b := by
  have hz (n : ℕ) (y : H) : ((-1 : ℤ) ^ n) • y = ((-1 : S) ^ n) • y := by
    rw [← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine ⟨CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (sec3g_ellWedge T.coord T.sectionMap.toLinearMap r))
    (fun r ↦ ?_), fun r J I b ↦ ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ω
    funext I
    have hd : g.complex.d r (r+1) = ModuleCat.ofHom (g.differential r) := by
      simp only [Chart.complex, CochainComplex.of_d]
    have he : T.ordinaryComplex.d r (r+1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential T.ordinaryPartial r) := by
      simp only [PolynomialPresentation.ordinaryComplex, jacksonComplex, CochainComplex.of_d]
    rw [hd, he]
    let z : (Fin r ↪o Fin d) → Rhat := ω
    change sec3g_ellWedge T.coord T.sectionMap.toLinearMap (r+1) (g.differential r z) I =
      Masullo.ADII.jacksonDifferential T.ordinaryPartial r
        (sec3g_ellWedge T.coord T.sectionMap.toLinearMap r z) I
    have key := sec3g_ell_core T.coord g.jackson T.ordinaryPartial T.sectionMap.toLinearMap
      H1 H2 r z I
    rw [sec3g_ellWedge_apply]
    simp only [g.differential_apply]
    rw [key]
    simp only [Masullo.ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, sec3g_ellWedge_apply, hz]
  · change sec3g_ellWedge T.coord T.sectionMap.toLinearMap r (fun K ↦ if K = J then b else 0) I = _
    rw [sec3g_ellWedge_apply, Finset.sum_eq_single J]
    · simp only [↓reduceIte]
      rfl
    · intro K _ hK
      rw [ite_eq_right_of_eq_false _ _ (eq_false hK), map_zero, smul_zero]
    · intro hJ
      exact absurd (Finset.mem_univ _) hJ

end

/-- Paper: Complete (A.3.3.35), p. 478. Extend the coefficient section on the indicated wedges. The
determinant gives the sign if the retained variables occur out of order. -/
theorem exists_ell : ∃ l : g.complex ⟶ T.ordinaryComplex,
    ∀ r (J : Fin r ↪o Fin d) (I : Fin r ↪o Fin T.vars) (b : Rhat),
      l.f r (fun K ↦ if K = J then b else 0) I =
        (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : S) else 0).det •
          T.sectionMap b :=
  T.sec3g_ell_of_comm T.sec3g_partial_section_coord T.sec3g_partial_section_aux

/-- Paper: Complete (A.3.4.12), p. 488. The first map of the presentation comparison. -/
def ell : g.complex ⟶ T.ordinaryComplex := T.exists_ell.choose

/-- Paper: Complete Proposition A.3.3.15, p. 477. The chosen section fixes the specified
polynomial coordinate block and reduces to the ordinary augmentation section. -/
theorem sectionMap_spec :
    (∀ i, T.sectionMap (g.coord i) = algebraMap P H (MvPolynomial.X (T.coord i))) ∧
    ∀ p : P, AdicCompletion.evalOneₐ T.ordinaryIdeal
      (T.sectionMap (algebraMap R Rhat (T.data.ε p))) = Ideal.Quotient.mk T.ordinaryIdeal p :=
  T.exists_section.exists.choose_spec

/-- Paper: Complete (A.3.3.35), p. 478. Formula for the chosen map from chart forms on a basis wedge. -/
theorem ell_apply (r : ℕ) (J : Fin r ↪o Fin d) (I : Fin r ↪o Fin T.vars) (b : Rhat) :
    T.ell.f r (fun K ↦ if K = J then b else 0) I =
      (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : S) else 0).det • T.sectionMap b :=
  T.exists_ell.choose_spec r J I b

/-- Paper: Complete Definition A.3.4.1, p. 484. The comparison from chart to envelope complex. -/
@[expose] def j : g.complex ⟶ T.complex := T.ell ≫ T.k

section
open KaehlerDifferential MvPolynomial RingTheory.Sequence

/-- In the transitivity sequence the isomorphism on differentials kills both
relative cotangent groups. Smoothness then gives flatness. -/
private theorem exChart_flat {B V A : Type} [CommRing B] [CommRing V] [CommRing A]
    [Algebra B V] [Algebra B A] [Algebra V A] [IsScalarTower B V A]
    [Algebra.FiniteType B V] [Algebra.Smooth B A]
    (h : Function.Bijective (mapBaseChange B V A)) : Module.Flat V A := by
  have hh : Subsingleton (Algebra.H1Cotangent V A) := subsingleton_of_forall_eq 0 fun z => by
    obtain ⟨w, hw⟩ := (Algebra.H1Cotangent.exact_map_δ B V A z).mp <| h.1 <| by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange B V A).apply_apply_eq_zero z
    rw [← hw, Subsingleton.elim w 0, map_zero]
  have : Subsingleton Ω[A⁄V] := subsingleton_of_forall_eq 0 fun z => by
    obtain ⟨x, rfl⟩ := map_surjective B V A z
    obtain ⟨y, rfl⟩ := h.2 x
    exact (exact_mapBaseChange_map B V A).apply_apply_eq_zero y
  have : Algebra.Smooth V A := ⟨⟨inferInstance, hh⟩,
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation B V A⟩
  infer_instance

variable {B A : Type} [CommRing B] [CommRing A] {n : ℕ}
local notation "Z" => MvPolynomial (Fin n) B

private theorem exChart_weak [Algebra B A] [Algebra.Smooth B A]
    (b : Module.Basis (Fin n) A Ω[A⁄B]) (a : Fin n → A)
    (hu : IsUnit (Matrix.of fun i j ↦ b.repr (D B A (a j)) i).det) :
    IsWeaklyRegular A (List.ofFn a) := by
  let φ := (aeval (R := B) a).toRingHom
  let : Algebra Z A := φ.toAlgebra
  let : IsScalarTower B Z A := IsScalarTower.of_algebraMap_eq fun x ↦ (aeval_C a x).symm
  have he (j : Fin n) : algebraMap Z A (X j) = a j := aeval_X a j
  let c := (mvPolynomialBasis B (Fin n)).baseChange A
  have hd : IsUnit (LinearMap.toMatrix c b (mapBaseChange B Z A)).det := by
    suffices h : LinearMap.toMatrix c b (mapBaseChange B Z A) =
        Matrix.of (fun i j ↦ b.repr (D B A (a j)) i) by rwa [h]
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
      mapBaseChange_tmul, one_smul, map_D, he, Matrix.of_apply]
  have : Module.Flat Z A := exChart_flat (B := B) (LinearEquiv.ofIsUnitDet hd).bijective
  have hr := (isWeaklyRegular_map_X (R := B) _ (List.nodup_finRange n)).of_flat («S» := A)
  simpa only [List.map_map, Function.comp_def, he, List.ofFn_eq_map] using hr

private theorem exChart_local [Algebra B A] [Algebra Z A] [IsScalarTower B Z A]
    (f : Fin n → Z) (s : Z) [IsLocalization.Away s A]
    (hs : s = (Matrix.of fun i j ↦ pderiv i (f j)).det) :
    IsWeaklyRegular A (List.ofFn fun i ↦ algebraMap Z A (f i)) := by
  have : Algebra.Etale Z A := Algebra.Etale.of_isLocalizationAway s
  have : Algebra.Smooth B A := Algebra.Smooth.comp B Z A
  let b := ((mvPolynomialBasis B (Fin n)).baseChange A).map
    (tensorKaehlerEquivOfFormallyEtale B Z A)
  apply exChart_weak b
  have hu := IsLocalization.Away.algebraMap_isUnit («S» := A) s
  rw [hs, RingHom.map_det] at hu
  suffices h : Matrix.of (fun i j ↦ b.repr (D B A (algebraMap Z A (f j))) i) =
      (Matrix.of fun i j ↦ pderiv i (f j)).map (algebraMap Z A) by rwa [h]
  ext i j
  simp only [b, Matrix.of_apply, Matrix.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, Module.Basis.baseChange_repr_tmul,
    mvPolynomialBasis_repr_apply, Algebra.smul_def, mul_one]

end

section
open MvPolynomial RingTheory.Sequence
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R] {n : ℕ}
local notation "Z" => MvPolynomial (Fin n) B

/-- In relative dimension zero the relation map is bijective. Reindex the
variables along it to use the same indices for variables and equations. -/
private theorem exChart_square [Algebra.Etale B R] :
    ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin k) B)
      (ε : MvPolynomial (Fin k) B →ₐ[B] R), Function.Surjective ε ∧
      Ideal.span (Set.range f) = RingHom.ker ε.toRingHom ∧
      IsUnit (ε (Matrix.of fun i j ↦ pderiv i (f j)).det) := by
  obtain ⟨ι, σ, _, _, Q, hQ⟩ :=
    (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero (R := B) («S» := R)).mp
      inferInstance |>.out
  have he : Nat.card σ = Nat.card ι := by
    have hle := Q.card_relations_le_card_vars_of_isFinite
    have hdim : Nat.card ι - Nat.card σ = 0 := hQ
    omega
  let e := Equiv.ofBijective Q.map ((Nat.bijective_iff_injective_and_card _).2 ⟨Q.map_inj, he⟩)
  let d := (Finite.equivFin σ).symm
  let W := Q.reindex (d.trans e) d
  have hw (i) : W.map i = i := by
    change d.symm (e.symm (e (d i))) = i
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨_, W.relation, aeval W.val, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨p, hp⟩ := W.algebraMap_surjective r
    exact ⟨p, (W.algebraMap_apply p).symm.trans hp⟩
  · exact W.span_range_relation_eq_ker.trans W.ker_eq_ker_aeval_val
  · have hu := W.jacobian_isUnit
    have h : W.jacobiMatrix = Matrix.of fun i j ↦ pderiv i (W.relation j) := by
      ext i j
      rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hw, Matrix.of_apply]
    rwa [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, h,
      Algebra.Generators.algebraMap_apply] at hu

private theorem exChart_transport {A C : Type} [CommRing A] [CommRing C]
    (e : A ≃+* C) (φ : C →+* R) (v : Fin n → A)
    (hk : Ideal.span (Set.range (e ∘ v)) = RingHom.ker φ)
    (hr : IsWeaklyRegular C (List.ofFn (e ∘ v))) :
    Ideal.span (Set.range v) = RingHom.ker (φ.comp e.toRingHom) ∧
      IsWeaklyRegular A (List.ofFn v) := by
  constructor
  · rw [← (Ideal.span (Set.range v)).comap_map_of_bijective e e.bijective,
      Ideal.map_span, ← Set.range_comp, hk]
    rfl
  · rw [← List.map_ofFn] at hr
    exact (e.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ x ↦ map_mul e r x))).mpr hr

open Polynomial in
private theorem exChart_kernel {A : Type} [CommRing A] (ε : A →+* R)
    (f : Fin n → A) (hk : Ideal.span (Set.range f) = RingHom.ker ε)
    (s t : A) (ht : ε (s * t) = 1) :
    Ideal.span (Set.range (Fin.cons (Polynomial.C s * Polynomial.X - 1) (Polynomial.C ∘ f) :
      Fin (n+1) → Polynomial A)) = RingHom.ker (ε.comp (evalRingHom t)) := by
  let v : Fin (n+1) → Polynomial A := Fin.cons (Polynomial.C s * Polynomial.X - 1) (Polynomial.C ∘ f)
  let I := Ideal.span (Set.range v)
  have hv (i) : v i ∈ I := Ideal.subset_span (Set.mem_range_self i)
  have hc : RingHom.ker ε ≤ I.comap Polynomial.C := by
    rw [← hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change Polynomial.C (f i) ∈ I
    simpa only [v, Fin.cons_succ, Function.comp_apply] using hv i.succ
  have hx : Polynomial.X - Polynomial.C t ∈ I := by
    have h1 : Polynomial.C (s * t - 1) ∈ I :=
      hc (show s * t - 1 ∈ RingHom.ker ε by rw [RingHom.mem_ker, map_sub, ht, map_one, sub_self])
    have h0 : Polynomial.C s * Polynomial.X - 1 ∈ I := hv 0
    convert I.sub_mem (I.mul_mem_left (Polynomial.C t) h0) (I.mul_mem_left Polynomial.X h1) using 1
    rw [map_sub, map_one, map_mul]
    ring
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [RingHom.comp_apply, coe_evalRingHom]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, map_sub, ht, map_one, sub_self]
    | succ i =>
      rw [Fin.cons_succ, Function.comp_apply, Polynomial.eval_C]
      apply RingHom.mem_ker.mp
      rw [← hk]
      exact Ideal.subset_span (Set.mem_range_self i)
  · intro p hp
    have h : Polynomial.C (Polynomial.eval t p) ∈ I := hc hp
    exact (I.sub_mem_iff_left h).mp (I.mem_of_dvd X_sub_C_dvd_sub_C_eval hx)

open scoped Pointwise in
/-- Modulo the first equation the ambient polynomial ring is the localization
where the remaining equations form a system of smooth coordinates. -/
private theorem exChart_regular [IsDomain B] (f : Fin n → Z) (s : Z)
    (hs : s = (Matrix.of fun i j ↦ pderiv i (f j)).det) :
    IsWeaklyRegular (Polynomial Z) (List.ofFn (Fin.cons (Polynomial.C s * Polynomial.X - 1)
      (Polynomial.C ∘ f) : Fin (n+1) → Polynomial Z)) := by
  let p := Polynomial.C s * Polynomial.X - 1
  rw [List.ofFn_cons, isWeaklyRegular_cons_iff]
  constructor
  · have h : p ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        mul_zero, Polynomial.eval_one, zero_sub, Polynomial.eval_zero, neg_eq_zero,
        one_ne_zero] at this
    exact mul_right_injective₀ h
  · have : IsLocalization.Away s (AdjoinRoot p) := IsLocalization.adjoin_inv s
    have hr := exChart_local (A := AdjoinRoot p) f s hs
    have he : p • (⊤ : Submodule (Polynomial Z) (Polynomial Z)) = Ideal.span {p} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    let e := Submodule.quotEquivOfEq _ _ he
    apply (e.isWeaklyRegular_congr _).mpr
    apply (isWeaklyRegular_map_algebraMap_iff (Polynomial Z ⧸ Ideal.span {p}) _ _).mp
    rw [List.map_ofFn]
    exact hr

end

section
open MvPolynomial RingTheory.Sequence
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R] {n : ℕ}
local notation "Z" => MvPolynomial (Fin n) B
local notation "W" => MvPolynomial (Fin (n+1)) B

private theorem exChart_det (f : Fin n → Z) (s : Z)
    (hs : s = (Matrix.of fun i j ↦ pderiv i (f j)).det)
    (v : Fin (n+1) → W) (h0 : v 0 = rename Fin.succ s * X 0 - 1)
    (hv : ∀ i : Fin n, v i.succ = rename Fin.succ (f i)) :
    (Matrix.of fun i j ↦ pderiv i (v j)).det = rename Fin.succ s * rename Fin.succ s := by
  have hz (p : Z) : pderiv 0 (rename Fin.succ p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
    exact i.succ_ne_zero hi
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, h0, map_sub, pderiv_mul,
      hz, pderiv_X_self, mul_one, zero_mul, zero_add, Derivation.map_one_eq_zero,
      sub_zero, Fin.succAbove_zero]
    congr 1
    conv_rhs => rw [hs, AlgHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hv, pderiv_rename (Fin.succ_injective n)]
    rfl
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    rw [Matrix.of_apply, hv, hz, mul_zero, zero_mul]
  · exact fun hn ↦ (hn (Finset.mem_univ _)).elim

/-- Adjoin an inverse of the determinant. Its equation comes first, even when
the starting square presentation has no variables. -/
private theorem exChart_augment [IsDomain B] (f : Fin n → Z)
    (ε : Z →ₐ[B] R) (ho : Function.Surjective ε)
    (hk : Ideal.span (Set.range f) = RingHom.ker ε.toRingHom)
    (hu : IsUnit (ε (Matrix.of fun i j ↦ pderiv i (f j)).det)) :
    ∃ (v : Fin (n+1) → W) (ψ : W →ₐ[B] R), Function.Surjective ψ ∧
      Ideal.span (Set.range v) = RingHom.ker ψ.toRingHom ∧ IsWeaklyRegular W (List.ofFn v) ∧
      IsUnit (ψ (Matrix.of fun i j ↦ pderiv i (v j)).det) := by
  let s := (Matrix.of fun i j ↦ pderiv i (f j)).det
  obtain ⟨t, ht⟩ := ho (↑hu.unit⁻¹)
  let e := MvPolynomial.finSuccEquiv B n
  let φ := ε.comp ((Polynomial.aeval (R := Z) t).restrictScalars B)
  let v : Fin (n+1) → W := Fin.cons (rename Fin.succ s * X 0 - 1) (rename Fin.succ ∘ f)
  have hc (p : Z) : e (rename Fin.succ p) = Polynomial.C p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [e, rename_C, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, finSuccEquiv_X_succ, map_mul]
  have he : e.toRingEquiv ∘ v = (Fin.cons (Polynomial.C s * Polynomial.X - 1)
      (Polynomial.C ∘ f) : Fin (n+1) → Polynomial Z) := by
    funext i
    cases i using Fin.cases <;>
      simp only [Function.comp_apply, AlgEquiv.coe_toRingEquiv, v, Fin.cons_zero,
        Fin.cons_succ, map_sub, map_mul, map_one, hc,
        show e (X 0) = Polynomial.X from finSuccEquiv_X_zero]
  have hφ (p : Z) : φ (Polynomial.C p) = ε p := by
    simp only [φ, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hst : ε (s * t) = 1 := by
    rw [map_mul, ht]
    exact hu.mul_val_inv
  obtain ⟨hk', hr⟩ := exChart_transport e.toRingEquiv φ.toRingHom v
    (by rw [he]; exact exChart_kernel ε.toRingHom f hk s t hst)
    (by rw [he]; exact exChart_regular f s rfl)
  refine ⟨v, φ.comp e.toAlgHom, ?_, hk', hr, ?_⟩
  · intro r
    obtain ⟨x, rfl⟩ := ho r
    exact ⟨rename Fin.succ x, (congrArg φ (hc x)).trans (hφ x)⟩
  · rw [exChart_det f s rfl v (Fin.cons_zero _ _) (fun i ↦ Fin.cons_succ _ _ _), map_mul]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hc, hφ]
    exact hu.mul hu

end

section
open MvPolynomial RingTheory.Sequence
variable {n d : ℕ}
local notation "B" => P[d]
local notation "Z" => MvPolynomial (Fin n) B

private def exChart_aux (n d : ℕ) :
    Fin n ≃ {j : Fin (n+d) // j ∉ Set.range (Fin.natAdd n : Fin d → Fin (n+d))} :=
  Equiv.ofBijective (fun i ↦ ⟨Fin.castAdd d i, by
    rintro ⟨k, hk⟩
    have := congrArg Fin.val hk
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega⟩) (by
      refine ⟨fun i j h ↦ Fin.castAdd_injective n d (congrArg Subtype.val h), ?_⟩
      rintro ⟨j, hj⟩
      by_cases h : j.val < n
      · exact ⟨⟨j.val, h⟩, Subtype.ext (Fin.ext rfl)⟩
      · exact (hj ⟨⟨j.val - n, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩).elim)

private def exChart_split (n d : ℕ) : P[n+d] ≃ₐ[S] MvPolynomial (Fin n) P[d] :=
  (renameEquiv S finSumFinEquiv.symm).trans (sumAlgEquiv S (Fin n) (Fin d))

private theorem exChart_partial (i : Fin n) (p : P[n+d]) :
    exChart_split n d (pderiv (Fin.castAdd d i) p) = pderiv i (exChart_split n d p) := by
  simp only [exChart_split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv,
    ← pderiv_rename finSumFinEquiv.symm.injective, finSumFinEquiv_symm_apply_castAdd]

variable {R : Type} [CommRing R] [Algebra S R]

private theorem exChart_jacobian [Algebra B R] [IsScalarTower S B R]
    (v : Fin n → Z) (ψ : Z →ₐ[B] R)
    (hu : IsUnit (ψ (Matrix.of fun i j ↦ pderiv i (v j)).det)) :
    let e := exChart_split n d
    let w := e.symm ∘ v
    let ε := (ψ.restrictScalars S).comp e.toAlgHom
    IsUnit (Matrix.of fun i j ↦ ε (pderiv (Fin.castAdd d j) (w i))).det := by
  intro e w ε
  rw [AlgHom.map_det] at hu
  rw [← Matrix.det_transpose]
  convert hu using 2
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, ε, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, e, w, Function.comp_apply,
    exChart_partial, AlgEquiv.apply_symm_apply]
  rfl

/-- Flatten the tower with the auxiliary variables first and the retained chart
variables last. Nontriviality gives properness of the final ideal. -/
private theorem exChart_frame [Nontrivial R] (g : Chart S R d) [Algebra B R] [IsScalarTower S B R]
    (hg : ∀ x, algebraMap B R x = g.map x)
    (v : Fin n → Z) (ψ : Z →ₐ[B] R) (ho : Function.Surjective ψ)
    (hk : Ideal.span (Set.range v) = RingHom.ker ψ.toRingHom)
    (hr : IsWeaklyRegular Z (List.ofFn v))
    (hu : IsUnit (ψ (Matrix.of fun i j ↦ pderiv i (v j)).det)) :
    ∃ T : FramedPresentation g, T.data.arity = n ∧ T.vars = n+d := by
  let e := exChart_split n d
  let w := e.symm ∘ v
  have hw : e.toRingEquiv ∘ w = v := funext fun i ↦ e.apply_symm_apply (v i)
  obtain ⟨hk', hr'⟩ := exChart_transport e.toRingEquiv ψ.toRingHom w
    (by rwa [hw]) (by rwa [hw])
  let ε := (ψ.restrictScalars S).comp e.toAlgHom
  have he : ε.comp (rename (Fin.natAdd n : Fin d → Fin (n+d))) = g.map := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [ε, e, exChart_split, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, rename_X, renameEquiv_apply,
      finSumFinEquiv_symm_apply_natAdd, sumAlgEquiv_X_inr]
    exact (ψ.commutes _).trans (hg _)
  have hj := exChart_jacobian v ψ hu
  let V : Presentation P[n+d] R :=
    { lambda := (toric_polynomial (Fin (n+d))).choose
      special := (toric_polynomial (Fin (n+d))).choose_spec.1
      adams_q := fun _ hn ↦ (toric_polynomial (Fin (n+d))).choose_spec.2.1.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := g.smooth
      ε := ε
      onto := ho.comp e.surjective
      arity := n
      equation := w
      generates := hk' }
  have hreg : IsRegular P[n+d] (List.ofFn w) := by
    refine ⟨hr', ?_⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top, show Ideal.ofList (List.ofFn w) =
        Ideal.span (Set.range w) by simp only [Ideal.ofList, List.mem_ofFn, Set.range], hk']
    exact (RingHom.ker_ne_top _).symm
  exact ⟨{ toPolynomialPresentation := ⟨n+d, V, (toric_polynomial (Fin (n+d))).choose_spec.2.2⟩
           coord := ⟨Fin.natAdd n, Fin.natAdd_injective d n⟩
           auxiliary := exChart_aux n d
           extendsChart := he
           regular := hreg
           jacobian := hj }, rfl, rfl⟩

end

/-- Paper: Complete Lemma A.3.4.2, p. 484. Every nonzero smooth algebra with a chart admits such
a presentation. The auxiliary coordinates consist of Z₁,…,Zₙ and one inverse variable. -/
theorem exists_of_chart (g : Chart S R d) [Nontrivial R] :
    ∃ T : FramedPresentation g, 0 < T.data.arity := by
  let : Algebra P[d] R := g.map.toRingHom.toAlgebra
  let : IsScalarTower S P[d] R := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P[d] R := g.etale.toAlgebra
  obtain ⟨n, f, ε, ho, hk, hu⟩ := exChart_square (B := P[d]) (R := R)
  obtain ⟨v, ψ, ho', hk', hr, hu'⟩ := exChart_augment f ε ho hk hu
  obtain ⟨T, ht, -⟩ := exChart_frame g (fun _ ↦ rfl) v ψ ho' hk' hr hu'
  exact ⟨T, ht.symm ▸ Nat.succ_pos n⟩

section

local notation "M" => T.data.completedModule
local notation "L" => LinearMap.comp (T.coeffMap.restrictScalars S) T.sectionMap.toLinearMap

/-- Sum the basis-wedge formula over all source coordinates. The determinant
accounts for the order of the image even when the chart embedding is unsorted. -/
private theorem j_entry (r : ℕ) (x : (Fin r ↪o Fin d) → Rhat) (I : Fin r ↪o Fin T.vars) :
    T.j.f r x I = ∑ J : Fin r ↪o Fin d,
      (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : S) else 0).det • (L) (x J) := by
  let v (J : Fin r ↪o Fin d) : (Fin r ↪o Fin d) → Rhat := fun K ↦ if K = J then x J else 0
  have hv : x = ∑ J, v J := by
    funext K
    simp only [Finset.sum_apply, v, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let f : ((Fin r ↪o Fin d) → Rhat) →ₗ[S] M :=
    (LinearMap.proj I).comp (T.j.f r).hom
  refine (congrArg f hv).trans ((map_sum f v _).trans (Finset.sum_congr rfl fun J _ ↦ ?_))
  have hK := T.ordinary_maps_spec.2.2 r (T.ell.f r (v J)) I
  refine hK.trans ?_
  have he : T.ell.f r (v J) I =
      (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : S) else 0).det • T.sectionMap (x J) :=
    T.ell_apply r J I (x J)
  rw [he]
  exact map_smul (T.coeffMap.restrictScalars S) _ _

private theorem j_aux (x : Rhat) (i : Fin T.vars) (hi : i ∉ Set.range T.coord) :
    T.partialOp i ((L) x) = 0 := by
  refine (PolynomialPresentation.sec3g_coeffMap_partial T.toPolynomialPresentation i
    (T.partialOp_spec i) (T.sectionMap x)).symm.trans ?_
  rw [T.sec3g_partial_section_aux i hi, map_zero]

end

/-- Paper: Complete Lemma A.3.4.2, p. 484. The section is a quasi-isomorphism for the regular
presentation with invertible relative Jacobian. -/
theorem quasiIso_j : QuasiIso T.j := by
  let σ := T.sectionMap.comp (IsScalarTower.toAlgHom S R Rhat)
  obtain ⟨htf, ρ, f, hs, hk, hc, hcont, hf, hp⟩ :=
    Normal.exists_reduction T.toPolynomialPresentation g T.coord T.auxiliary
      T.extendsChart T.regular σ T.sectionMap_spec.1 T.sectionMap_spec.2
      T.coeffMap T.ordinary_maps_spec.1
  exact Normal.of_polynomials T.toPolynomialPresentation g T.coord T.auxiliary T.regular
    ((T.coeffMap.restrictScalars S).comp T.sectionMap.toLinearMap) T.j T.j_aux T.j_entry
    sec3g_h_dvd_qInt (fun i ↦ PolynomialPresentation.sec3g_coeff_partial
      T.toPolynomialPresentation i (T.partialOp_spec i)) ρ hs hk hc hcont f hf hp

section
open scoped TensorProduct Pointwise
variable {A : Type} [CommRing A] [Algebra S A]

/-- Evaluate the rational special fibre at the origin of the line. -/
private theorem exChart_point (U : Presentation A P[1]) :
    ∃ ρ : Localization (scalarDenoms A) →+* ℚ,
      ρ (algebraMap A _ (algebraMap S A h)) = 0 ∧
      ∀ ν, ν ≠ (fun _ ↦ 0) → ρ (U.mixed ν) = 0 := by
  let ev := (Int.castRingHom ℚ).comp ((Polynomial.evalRingHom (1 : ℤ)).comp
    ((MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : S))).comp U.ε.toRingHom))
  have hh : ev (algebraMap S A h) = 0 := by
    simp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      Polynomial.coe_evalRingHom, h, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, map_zero]
  have hk : hIdeal A ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact hh
  let g := Ideal.Quotient.lift (hIdeal A) ev (fun _ hb ↦ RingHom.mem_ker.mp (hk hb))
  let e := Algebra.TensorProduct.lift g.toIntAlgHom (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _)
  have he (a : A) : e (Ideal.Quotient.mk (hIdeal A) a ⊗ₜ[ℤ] (1 : ℚ)) = ev a := by
    exact (Algebra.TensorProduct.lift_tmul g.toIntAlgHom (AlgHom.id ℤ ℚ)
      (fun _ _ ↦ mul_comm _ _) _ _).trans (mul_one (ev a))
  let ρ : Localization (scalarDenoms A) →+* ℚ :=
    e.toRingHom.comp ((specialize A).comp (algebraMap _ _))
  refine ⟨ρ, ?_, fun ν hν ↦ ?_⟩
  · change e (specialize A (algebraMap _ _ (algebraMap A _ (algebraMap S A h)))) = 0
    rw [specialize_numerator, he, hh]
  · obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! hz
      exact hν (funext hz)
    have hf : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    have hz : ev (U.equation i) = 0 := by
      simp only [ev, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
    rw [Presentation.mixed, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change e (specialize A (algebraMap _ _ (U.power (ν i) (algebraMap A _ (U.equation i))))) = 0
    rw [U.specialize_power _ hf, rationalGamma, map_mul, map_pow, he, hz, zero_pow hi, zero_mul]

private theorem exChart_unit (U : Presentation A P[1]) :
    U.toCompleted (U.generator (fun _ ↦ 0)) ≠ 0 := by
  obtain ⟨ρ, hh, hg⟩ := exChart_point U
  have ht : ∀ t ∈ U.tail 1, ρ t.val = 0 := by
    intro t ht
    rw [Presentation.tail] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨ν, hν, rfl⟩ := ht
      refine hg ν ?_
      rintro rfl
      exact Nat.not_succ_le_zero 0
        (by simpa only [Set.mem_ofPred_eq, Finset.sum_const_zero] using hν)
    | zero => exact map_zero ρ
    | add x y _ _ hx hy => rw [Submodule.coe_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Submodule.coe_smul, Algebra.smul_def, map_mul, hx, mul_zero]
  intro hz
  have h0 := congrArg (fun x : U.completedModule ↦ x.val 0) hz
  have hm : U.generator (fun _ ↦ 0) ∈ U.level 1 1 := (Submodule.Quotient.mk_eq_zero _).mp h0
  rw [Presentation.level] at hm
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨x', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨t, ht', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  have he' := congrArg (fun z : U.mixedSpan ↦ ρ z.val) he
  have hu : (U.generator (fun _ ↦ 0)).val = 1 := U.mixed_zero
  simp only [Submodule.coe_add, Submodule.coe_smul, Algebra.smul_def, map_add, map_mul,
    ht t ht', pow_one, hh, zero_mul, mul_zero, add_zero, hu, map_one, zero_ne_one] at he'

end

section

/-- The empty presentation of the identity chart acquires just the inverse variable. -/
private theorem exChart_line :
    ∃ T : FramedPresentation (Graph.identityChart 1), T.data.arity = 1 ∧ T.vars = 2 := by
  let e := MvPolynomial.isEmptyAlgEquiv P[1] (Fin 0)
  let f : Fin 0 → MvPolynomial (Fin 0) P[1] := Fin.elim0
  have hk : Ideal.span (Set.range f) = RingHom.ker e.toAlgHom.toRingHom := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp e.injective).symm
  obtain ⟨v, ψ, ho, hk', hr, hu⟩ := exChart_augment f e.toAlgHom e.surjective hk
    (by rw [Matrix.det_isEmpty, map_one]; exact isUnit_one)
  exact exChart_frame (Graph.identityChart 1) (fun x ↦ by
    rw [Graph.identityChart_map, Algebra.algebraMap_self]; rfl) v ψ ho hk' hr hu

variable (T : FramedPresentation (Graph.identityChart 1))

private theorem exChart_coeff : T.coeffMap 1 ≠ 0 := by
  have hc := T.ordinary_maps_spec.1 1
  rw [map_one, PolynomialPresentation.coeff, one_smul] at hc
  rw [hc]
  exact exChart_unit T.data

private theorem exChart_composite : T.j ≠ 0 := by
  let J : Fin 0 ↪o Fin 1 := OrderEmbedding.ofIsEmpty
  let I : Fin 0 ↪o Fin T.vars := OrderEmbedding.ofIsEmpty
  let x : (Fin 0 ↪o Fin 1) → AdicCompletion (hIdeal P[1]) P[1] :=
    fun K ↦ if K = J then 1 else 0
  have he : T.ell.f 0 x I = 1 := by
    simpa only [Matrix.det_isEmpty, one_smul, map_one] using T.ell_apply 0 J I 1
  have hj : T.j.f 0 x I = T.coeffMap 1 :=
    (T.ordinary_maps_spec.2.2 0 (T.ell.f 0 x) I).trans (congrArg T.coeffMap he)
  intro hz
  rw [hz] at hj
  exact exChart_coeff T hj.symm

private theorem exChart_diff {V : Type} [AddCommGroup V] [Module S V] {m : ℕ}
    (D : Fin m → V →ₗ[S] V) (hc : ∀ i j, Function.Commute (D i) (D j))
    (i : Fin m) (hne : D i ≠ 0) : (jacksonComplex D hc).d 0 1 ≠ 0 := by
  intro hd
  have hd0 : (jacksonComplex D hc).d 0 1 = ModuleCat.ofHom (Masullo.ADII.jacksonDifferential D 0) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin m) → V))
      (fun b ↦ ModuleCat.ofHom (Masullo.ADII.jacksonDifferential D b)) 0
  rw [hd0] at hd
  have hz : Masullo.ADII.jacksonDifferential D 0 = 0 := congrArg ModuleCat.Hom.hom hd
  let I : Fin 1 ↪o Fin m := OrderEmbedding.ofStrictMono (fun _ ↦ i)
    (fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne)
  apply hne
  apply LinearMap.ext
  intro x
  have h' := congrFun (LinearMap.congr_fun hz (fun _ ↦ x)) I
  simp only [Masullo.ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.zero_apply, Pi.zero_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul] at h'
  exact h'

private theorem exChart_line_partial :
    T.ordinaryPartial (T.coord 0) (T.sectionMap ((Graph.identityChart 1).coord 0)) = 1 := by
  rw [T.sectionMap_spec.1, T.ordinary_maps_spec.2.1]
  have hx := Masullo.ADII.jacksonPolynomial_X_pow (T.coord 0) 1
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one, Masullo.ADII.qInt_eq_sum,
    Finset.sum_range_one, MvPolynomial.C_1] at hx
  rw [hx, map_one]

private theorem exChart_ideal : T.ordinaryIdeal ≠ ⊥ := by
  intro hi
  have hm : MvPolynomial.C h ∈ T.ordinaryIdeal :=
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  rw [hi, Ideal.mem_bot, MvPolynomial.C_eq_zero] at hm
  exact Polynomial.X_sub_C_ne_zero (1 : ℤ) (by rw [Polynomial.C_1]; exact hm)

end

/-- Paper: Complete Lemma A.3.4.2, p. 484. The polynomial line admits a presentation with a genuine
normal variable. Both steps of its comparison and both differentials act nontrivially. -/
theorem line_witness : ∃ T : FramedPresentation (Graph.identityChart 1),
    T.data.arity = 1 ∧ T.vars = 2 ∧ T.k ≠ 0 ∧ T.ell ≠ 0 ∧ T.j ≠ 0 ∧
      T.sectionMap ((Graph.identityChart 1).coord 0) ≠ 0 ∧ T.coeffMap 1 ≠ 0 ∧
      T.ordinaryPartial (T.coord 0) ≠ 0 ∧ T.ordinaryComplex.d 0 1 ≠ 0 ∧ T.ordinaryIdeal ≠ ⊥ := by
  obtain ⟨T, ha, hv⟩ := exChart_line
  have hj := exChart_composite T
  have hc := exChart_coeff T
  have h1 : (1 : AdicCompletion T.ordinaryIdeal P[T.vars]) ≠ 0 := by
    intro h0
    exact hc ((congrArg T.coeffMap h0).trans (map_zero _))
  have hp := exChart_line_partial T
  have hD : T.ordinaryPartial (T.coord 0) ≠ 0 := by
    intro h0
    rw [h0, LinearMap.zero_apply] at hp
    exact h1 hp.symm
  refine ⟨T, ha, hv, ?_, ?_, hj, ?_, hc, hD,
    exChart_diff T.ordinaryPartial T.ordinaryPartial_commute _ hD, exChart_ideal T⟩
  · intro h0
    exact hj (by rw [j, h0, Limits.comp_zero])
  · intro h0
    exact hj (by rw [j, h0, Limits.zero_comp])
  · intro h0
    rw [h0, map_zero] at hp
    exact h1 hp.symm

end FramedPresentation
end Masullo.ADI
