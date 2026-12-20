module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Bridge
public import Masullo.PartII.Chapter3.PrimeBase.UniversalEnvelope
import Masullo.PartII.Chapter3.PrimeBase.UniversalEnvelopeExact_Imports

/-! Naturality of restriction from the prime-power Adams envelope in its target. -/

public section

namespace Masullo.ADIV.AllOrders

open CategoryTheory TauCeti

section

/-- The adic completeness assumed in §II.3.6.5 gives the derived completeness used to
forget the composite-order divisors. -/
theorem Prism.derivedComplete_of_isAdicComplete {A : Type*} [CommRing A] (G : Prism A)
    (hA : IsAdicComplete G.I A) : IsDerivedCompleteModule G.I (ModuleCat.of A A) := by
  let := HasDerivedCategory.standard (C := ModuleCat A)
  let := Stacks.DerivedProducts.hasProductsOfShape_nat (A := ModuleCat A)
  exact (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A G.I A).1 hA

end

universe u v w b c

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type v} [CommRing P] [Algebra A P]
variable {R : Type w} [CommRing R] [Algebra A R]
variable {B : Type b} [CommRing B] [Algebra A B]
variable {C : Type c} [CommRing C] [Algebra A C]

local notation "primeBase(" G ", " hA ")" =>
  Prism.toGlobalPrism G (Prism.derivedComplete_of_isAdicComplete G hA)
local notation "primeNormalization(" G ", " N ", " hA ")" =>
  Normalized.toNormalization N (Prism.derivedComplete_of_isAdicComplete G hA) hA
    (Normalized.toGlobalPrism_bounded N (Prism.derivedComplete_of_isAdicComplete G hA))

/-- Paper: Complete Theorem II.3.6.5.1, p. 199. The restriction bijection is natural in
the target. For a λ-map of admissible targets over A, restricting the postcomposed map
along ι gives the same λ-map as postcomposing the restriction along ι. -/
theorem global_restriction_natural (N : Normalized G) (hA : IsAdicComplete G.I A)
    (L : LambdaAlgebra primeBase(G, hA) P) (U : AdamsPresentation L R) (hc : U.GlobalCompatible)
    (M : LambdaAlgebra primeBase(G, hA) B) (M' : LambdaAlgebra primeBase(G, hA) C)
    (hB : IsAdicComplete G.I B) (hC : IsAdicComplete G.I C)
    (hdB : ∀ p : Nat.Primes, IsLeftRegular (algebraMap A B (N.d p.val)))
    (hdC : ∀ p : Nat.Primes, IsLeftRegular (algebraMap A C (N.d p.val)))
    (k : PreLambdaHom M.lambda M'.lambda)
    (hk : k.toRingHom.comp (algebraMap A B) = algebraMap A C) :
    let Nₚ := primeNormalization(G, N, hA)
    let E := Nₚ.envelope L U.K
    let cE := (algebraMap P E).comp (algebraMap A P)
    let eB := (U.global_restriction Nₚ hc M hB hdB).choose
    let eC := (U.global_restriction Nₚ hc M' hC hdC).choose
    ∀ g, (eC ⟨k.comp g.val, by
      have hcomp : (k.comp g.val).toRingHom.comp cE = algebraMap A C := by
        have hpost : (k.comp g.val).toRingHom = RingHom.comp k.toRingHom g.val.toRingHom := by
          apply RingHom.ext
          intro x
          simp only [RingHom.comp_apply, PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]
        rw [hpost, RingHom.comp_assoc, g.property.1, hk]
      refine ⟨hcomp, fun n => ?_⟩
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hcomp]⟩).val = k.comp (eB g).val := by
  dsimp only
  intro g
  apply PreLambdaHom.ext
  intro x
  rw [← PreLambdaHom.coe_toRingHom, (U.global_restriction _ hc M' hC hdC).choose_spec,
    RingHom.comp_apply, PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply,
    PreLambdaHom.comp_apply]
  rw [← PreLambdaHom.coe_toRingHom ((U.global_restriction _ hc M hB hdB).choose g).val,
    (U.global_restriction _ hc M hB hdB).choose_spec, RingHom.comp_apply,
    PreLambdaHom.coe_toRingHom]

section IntegralEvaluation

private theorem uee337_eval_map_lambda {G₀ : GlobalPrism ℤ}
    (L : LambdaAlgebra G₀ (MvPolynomial (Fin 1) ℤ)) (M : LambdaAlgebra G₀ ℤ)
    (hadams : ∀ n : ℕ, n ≠ 0 → ∀ i : Fin 1,
      L.lambda.adams n (MvPolynomial.X i) = MvPolynomial.X i ^ n)
    (f : MvPolynomial (Fin 1) ℤ →+* ℤ) (hf : ∀ i, f (MvPolynomial.X i) = 0)
    (n : ℕ) (x : MvPolynomial (Fin 1) ℤ) :
    f (L.lambda.lambda n x) = M.lambda.lambda n (f x) := by
  have hψ (m : ℕ) (hm : m ≠ 0) (y : MvPolynomial (Fin 1) ℤ) :
      f (L.lambda.adams m y) = M.lambda.adams m (f y) := by
    rw [← L.special.coe_adamsRingHom hm, ← M.special.coe_adamsRingHom hm]
    have hcomp : f.comp (L.special.adamsRingHom hm) = (M.special.adamsRingHom hm).comp f := by
      apply MvPolynomial.ringHom_ext
      · intro a
        exact RingHom.congr_fun (Subsingleton.elim
          ((f.comp (L.special.adamsRingHom hm)).comp MvPolynomial.C)
          (((M.special.adamsRingHom hm).comp f).comp MvPolynomial.C)) a
      · intro i
        simp only [RingHom.comp_apply, L.special.coe_adamsRingHom, hadams m hm, map_pow,
          hf, zero_pow hm, map_zero]
    exact RingHom.congr_fun hcomp y
  -- Newton's recurrence and cancellation in ℤ recover each exterior power.
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [PreLambdaStructure.lambda_zero, map_one]
    · have hsum : f (∑ i ∈ Finset.Ico 1 n,
          (-1) ^ (i + 1) * L.lambda.lambda i x * L.lambda.adams (n - i) x) =
        ∑ i ∈ Finset.Ico 1 n,
          (-1) ^ (i + 1) * M.lambda.lambda i (f x) * M.lambda.adams (n - i) (f x) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [map_mul, map_pow, map_neg, map_one, ih i (Finset.mem_Ico.mp hi).2,
          hψ (n - i) (Nat.sub_ne_zero_of_lt (Finset.mem_Ico.mp hi).2)]
      have h := hψ n hn x
      rw [L.lambda.adams_eq_sum, M.lambda.adams_eq_sum, map_add, hsum, add_right_inj] at h
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at h
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Nat.cast_ne_zero.mpr hn)) h

end IntegralEvaluation

section IntegralLine

local notation "P₁" => MvPolynomial (Fin 1) ℤ
local notation "T" => (MvPolynomial.X 0 : P₁)

/-- The naturality hypotheses are realized on the integral line with relation T, target
evaluation at T = 0, and the inclusion of the constants as the map of targets. -/
theorem global_restriction_natural_witness :
    ∃ (hA : IsAdicComplete intPrism.I ℤ)
      (L : LambdaAlgebra primeBase(intPrism, hA) P₁)
      (U : AdamsPresentation L (ℤ ⧸ intPrism.I))
      (M : LambdaAlgebra primeBase(intPrism, hA) ℤ),
      U.GlobalCompatible ∧ U.equations = [T] ∧ U.K ≠ ⊥ ∧ U.K ≠ ⊤ ∧
      (∀ n : ℕ, n ≠ 0 → L.lambda.adams n T = T ^ n) ∧
      IsAdicComplete intPrism.I P₁ ∧
      (∀ p : Nat.Primes, IsLeftRegular (algebraMap ℤ ℤ (intNormalized.d p.val)) ∧
        IsLeftRegular (algebraMap ℤ P₁ (intNormalized.d p.val))) ∧
      ∃ (f : PreLambdaHom L.lambda M.lambda) (k : PreLambdaHom M.lambda L.lambda),
        f.toRingHom = MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ => 0) ∧
        f.toRingHom.comp (algebraMap ℤ P₁) = algebraMap ℤ ℤ ∧
        U.K ≤ M.divisibilityIdeal.comap f.toRingHom ∧
        k.toRingHom = algebraMap ℤ P₁ ∧
        k.toRingHom.comp (algebraMap ℤ ℤ) = algebraMap ℤ P₁ ∧ T ∉ Set.range k := by
  let hA := intPrism_complete.2
  let G₀ := primeBase(intPrism, hA)
  let N₀ : Normalization G₀ := primeNormalization(intPrism, intNormalized, hA)
  let L : LambdaAlgebra G₀ P₁ := Toric.lambdaAlgebra N₀ 1
  obtain ⟨U, _, heq⟩ : ∃ U : AdamsPresentation L (ℤ ⧸ G₀.I),
      U.ε.toRingHom = Toric.augmentation 1 G₀ ∧
      U.equations = List.ofFn (MvPolynomial.X : Fin 1 → P₁) :=
    Toric.presentation_exists N₀ 1
  have hEq : U.equations = [T] := heq.trans (by rw [List.ofFn_succ, List.ofFn_zero])
  have hI : G₀.I = ⊥ := intPrism_I
  have hIMap : G₀.I.map (algebraMap ℤ P₁) = ⊥ := by rw [hI, Ideal.map_bot]
  have hK : U.K = Ideal.span {T} := by
    rw [AdamsPresentation.K, U.kernel, hIMap, bot_sup_eq, hEq]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff]
  have hT : T ∈ U.K := hK ▸ Ideal.mem_span_singleton_self T
  have hadams : ∀ (n : ℕ) (_ : n ≠ 0) (i : Fin 1),
      L.lambda.adams n (MvPolynomial.X i) = MvPolynomial.X i ^ n :=
    (Toric.lambdaAlgebra_exists 1 N₀).exists.choose_spec
  have hCompat : U.GlobalCompatible := by
    refine ⟨fun p => ?_, fun ℓ p _ => ?_⟩
    · rw [Ideal.map_le_iff_le_comap, hK, Ideal.span_le]
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      have hpow : L.special.adamsRingHom p.property.ne_zero T ∈ Ideal.span {T} := by
        rw [L.special.coe_adamsRingHom, hadams _ p.property.ne_zero]
        exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self T) p.val p.property.pos
      exact hpow
    · rw [show G₀.phi ℓ = RingHom.id ℤ from Subsingleton.elim _ _, Ideal.map_id]
  let M : LambdaAlgebra G₀ ℤ :=
    ⟨G₀.lambda, G₀.special, fun _ _ => rfl⟩
  let f₀ : P₁ →+* ℤ := MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ => 0)
  have hf₀ (i : Fin 1) : f₀ (MvPolynomial.X i) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  let f : PreLambdaHom L.lambda M.lambda :=
    ⟨f₀, uee337_eval_map_lambda L M hadams f₀ hf₀⟩
  let k : PreLambdaHom M.lambda L.lambda :=
    ⟨algebraMap ℤ P₁, fun n a => (L.map_lambda n a).symm⟩
  have hComplete : IsAdicComplete intPrism.I P₁ := by
    rw [intPrism_I]
    infer_instance
  have hRegular (p : Nat.Primes) :
      IsLeftRegular (algebraMap ℤ ℤ (intNormalized.d p.val)) ∧
        IsLeftRegular (algebraMap ℤ P₁ (intNormalized.d p.val)) := by
    rw [Algebra.algebraMap_self_apply, intNormalized_d, MvPolynomial.algebraMap_eq]
    refine ⟨intDenom_regular _, fun _ _ => mul_left_cancel₀ ?_⟩
    exact fun hz => intDenom_ne_zero p.val
      (MvPolynomial.C_injective _ _ (hz.trans (map_zero MvPolynomial.C).symm))
  have : Nontrivial (ℤ ⧸ G₀.I) := by
    rw [hI]
    infer_instance
  have hDiv : U.K ≤ M.divisibilityIdeal.comap f.toRingHom := by
    rw [hK, Ideal.span_le]
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    have hzero : f₀ T ∈ M.divisibilityIdeal := (hf₀ 0).symm ▸ zero_mem _
    exact hzero
  refine ⟨hA, L, U, M, hCompat, hEq, ?_, RingHom.ker_ne_top U.ε.toRingHom,
    fun n hn => hadams n hn 0, hComplete, hRegular,
    f, k, rfl, Subsingleton.elim _ _, hDiv, rfl, Subsingleton.elim _ _, ?_⟩
  · exact fun h => MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp (h ▸ hT))
  · rintro ⟨a, ha⟩
    have hc := congrArg (fun z : P₁ => z.coeff (Finsupp.single 0 1)) ha
    change (MvPolynomial.C a : P₁).coeff (Finsupp.single 0 1) =
      (T).coeff (Finsupp.single 0 1) at hc
    rw [MvPolynomial.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
      MvPolynomial.coeff_X_same] at hc
    exact zero_ne_one hc

end IntegralLine

end Masullo.ADIV.AllOrders
