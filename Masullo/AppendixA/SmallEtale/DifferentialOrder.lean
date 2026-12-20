module

public import Masullo.AppendixA.CoordinateChange.ParameterLifts
public import StacksFrontier.RingTheory.DifferentialOperator.Defs
import Masullo.AppendixA.SmallEtale.DifferentialOrder_Imports

/-! Complete, Appendix A.

ADI v1, §§3.6–3.6.1. Finite coefficients and ordinary differential order. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory
open scoped Classical TensorProduct Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Definition A.3.6.1, p. 500. The sections of a finite quotient over an affine
étale lift D at the same ordinary precision are its scalar extension. The tensor product
uses the full ordinary quotient algebra. -/
@[expose] def finiteSections {A : Type*} [CommRing A] (D : CommAlgCat.{0} A) (M : ModuleCat.{0} A) :=
  ModuleCat.of D (D ⊗[A] M)

/-- Paper: Complete Definition A.3.6.5, p. 502. Principal parts at order s. The diagonal ideal is
the kernel of multiplication, and the tensor with M uses the second copy of A. -/
@[expose] def principalParts (A : Type*) [CommRing A] [Algebra S A] (s : ℕ)
    (M : Type*) [AddCommGroup M] [Module A M] :=
  let μ : (A ⊗[S] A) →ₐ[S] A := Algebra.TensorProduct.lmul' S
  let J := RingHom.ker μ.toRingHom
  let B := (A ⊗[S] A) ⧸ J^(s+1)
  let right : A →ₐ[S] A ⊗[S] A := Algebra.TensorProduct.includeRight
  letI : Algebra A B := ((Ideal.Quotient.mk (J^(s+1))).comp right.toRingHom).toAlgebra
  let JMod := B ⊗[A] M
  let left : A →ₐ[S] A ⊗[S] A := Algebra.TensorProduct.includeLeft
  letI : Module A JMod := Module.compHom JMod ((Ideal.Quotient.mk (J^(s+1))).comp left.toRingHom)
  ModuleCat.of A JMod

/-- Paper: Complete Lemma A.3.6.6, p. 502. Étale scalar extension uniquely prolongs every
finite-order operator at its specified bound. The formula on pure tensors fixes its
restriction to the old module. -/
theorem extend_operator {A D : Type} [CommRing A] [Algebra S A] [CommRing D] [Algebra S D]
    [Algebra A D] [IsScalarTower S A D] (_he : Algebra.Etale A D)
    (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    [Module A M] [Module A N] [IsScalarTower S A M] [IsScalarTower S A N] (s : ℕ) (F : M →ₗ[S] N) (_hF : F.IsDifferentialOperatorOfOrderLE A s) :
    ∃! G : (D ⊗[A] M) →ₗ[S] (D ⊗[A] N), G.IsDifferentialOperatorOfOrderLE D s ∧
      ∀ x, G ((1 : D) ⊗ₜ[A] x) = (1 : D) ⊗ₜ[A] F x := by
  obtain ⟨E, hE, hext, huniq⟩ :=
    LinearMap.IsUniversalDifferentialOperatorOfOrderLE.existsUnique_extension_of_formallyEtale
      (N := N) (TensorProduct.isBaseChange A M D) s _hF
  exact ⟨E, ⟨hE, hext⟩, fun G hG => huniq s G hG.1 hG.2⟩

section WeightedNilpotentHelpers

/-- The `q`-integer `[n]_q` is congruent to `n` modulo `h = q - 1`. -/
private theorem wn_qInt_sub (n : ℕ) : ∃ y : S, ADII.qInt n - (n : S) = ADII.h * y := by
  have h1 : (ADII.qInt n).eval 1 = n := by
    simp [ADII.qInt_eq_sum, Polynomial.eval_finsetSum]
  obtain ⟨y, hy⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := ADII.qInt n) (a := 1)
  refine ⟨y, ?_⟩
  rw [h1, map_natCast, Polynomial.C_1] at hy
  rw [hy, ADII.h]

variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]

/-- The image of `h` in `A`. -/
local notation "hA" => algebraMap S A ADII.h

/-- Modulo `h` and the relations, multiplication by an equation raises the index. -/
private theorem wn_step (U : Presentation A R) (W : Submodule A ((Fin U.arity → ℕ) →₀ A))
    (hW : U.relations ≤ W) (i : Fin U.arity) (ν : Fin U.arity → ℕ) :
    U.equation i • Finsupp.single ν (1 : A) -
        ((ν i + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + 1)) (1 : A) ∈
      hA • (⊤ : Submodule A _) ⊔ W := by
  have hrel : U.relation i (Finsupp.single ν 1) ∈ W :=
    hW (Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _))
  have hsum : (∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
      (hA ^ r * U.lambda.lambda (r+1) (U.equation i))) ∈ hA • (⊤ : Submodule A ((Fin U.arity → ℕ) →₀ A)) := by
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    have : Finsupp.single (Function.update ν i (ν i - (r+1)))
        (hA ^ (r+1) * U.lambda.lambda (r+1+1) (U.equation i)) =
        hA • Finsupp.single (Function.update ν i (ν i - (r+1)))
          (hA ^ r * U.lambda.lambda (r+1+1) (U.equation i)) := by
      rw [Finsupp.smul_single, smul_eq_mul, pow_succ, mul_assoc, mul_left_comm]
    rw [this]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  obtain ⟨y, hy⟩ := wn_qInt_sub (ν i + 1)
  have hq : (algebraMap S A (ADII.qInt (ν i + 1)) - ((ν i + 1 : ℕ) : A)) •
      Finsupp.single (Function.update ν i (ν i + 1)) (1 : A) ∈
      hA • (⊤ : Submodule A ((Fin U.arity → ℕ) →₀ A)) := by
    have : algebraMap S A (ADII.qInt (ν i + 1)) - ((ν i + 1 : ℕ) : A) = hA * algebraMap S A y := by
      rw [← map_natCast (algebraMap S A), ← map_sub, hy, map_mul]
    rw [this, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  have hcalc : U.equation i • Finsupp.single ν (1 : A) -
        ((ν i + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + 1)) (1 : A) =
      ((algebraMap S A (ADII.qInt (ν i + 1)) - ((ν i + 1 : ℕ) : A)) •
        Finsupp.single (Function.update ν i (ν i + 1)) (1 : A) -
      (∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
        (hA ^ r * U.lambda.lambda (r+1) (U.equation i)))) + U.relation i (Finsupp.single ν 1) := by
    simp only [Presentation.relation, Finsupp.linearCombination_single, one_smul,
      Finsupp.smul_single_one, sub_smul]
    abel
  rw [hcalc]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _ hq hsum))
    (Submodule.mem_sup_right hrel)

/-- Iterating `wn_step`: modulo `h` and the relations, `fᵢᶜ` raises the `i`th index by `c`
with coefficient the ascending factorial. -/
private theorem wn_iter (U : Presentation A R) (W : Submodule A ((Fin U.arity → ℕ) →₀ A))
    (hW : U.relations ≤ W) (i : Fin U.arity) : ∀ (c : ℕ) (ν : Fin U.arity → ℕ),
    U.equation i ^ c • Finsupp.single ν (1 : A) -
        (((ν i + 1).ascFactorial c : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + c)) 1 ∈
      hA • (⊤ : Submodule A _) ⊔ W
  | 0, ν => by
    simp only [pow_zero, one_smul, Nat.ascFactorial_zero, Nat.cast_one, add_zero,
      Function.update_eq_self, sub_self, zero_mem]
  | c + 1, ν => by
    set ν' := Function.update ν i (ν i + c) with hν'
    have hν'i : ν' i = ν i + c := by rw [hν', Function.update_self]
    have hupd : Function.update ν' i (ν' i + 1) = Function.update ν i (ν i + (c + 1)) := by
      rw [hν'i, hν', Function.update_idem, add_assoc]
    have h1 := wn_iter U W hW i c ν
    have h2 := wn_step U W hW i ν'
    rw [hupd, hν'i] at h2
    have key : U.equation i ^ (c + 1) • Finsupp.single ν (1 : A) -
        (((ν i + 1).ascFactorial (c + 1) : ℕ) : A) •
          Finsupp.single (Function.update ν i (ν i + (c + 1))) 1 =
        U.equation i • (U.equation i ^ c • Finsupp.single ν (1 : A) -
          (((ν i + 1).ascFactorial c : ℕ) : A) • Finsupp.single ν' 1) +
        (((ν i + 1).ascFactorial c : ℕ) : A) • (U.equation i • Finsupp.single ν' (1 : A) -
          ((ν i + c + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + (c + 1))) 1) := by
      rw [Nat.ascFactorial_succ, show ν i + 1 + c = ν i + c + 1 by omega, Nat.cast_mul, pow_succ]
      module
    rw [key]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- Some power of the ordinary ideal kills the weighted coefficient quotient. -/
private theorem wn_main (U : Presentation A R) (m : ℕ+) (ℓ N : ℕ) :
    ∃ b : ℕ+, (hIdeal A ⊔ RingHom.ker U.ε.toRingHom) ^ (b : ℕ) •
      (⊤ : Submodule A ((Fin U.arity → ℕ) →₀ A)) ≤ U.weightedLevel m ℓ N := by
  set W := U.weightedLevel m ℓ N with hWdef
  have hW : U.relations ≤ W := le_sup_right
  have hhm : ∀ v, hA ^ (m : ℕ) • v ∈ W := fun v =>
    Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem_pointwise_smul _ _ _ trivial))
  set c := max ℓ N with hc
  have hfc : ∀ i (v : (Fin U.arity → ℕ) →₀ A), U.equation i ^ c • v ∈ hA • ⊤ ⊔ W := by
    intro i v
    induction v using Finsupp.induction_linear with
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y hx hy => rw [smul_add]; exact add_mem hx hy
    | single ν a =>
      rw [← Finsupp.smul_single_one, smul_comm]
      refine Submodule.smul_mem _ _ ?_
      have h1 := wn_iter U W hW i c ν
      have h2 : (((ν i + 1).ascFactorial c : ℕ) : A) •
          Finsupp.single (Function.update ν i (ν i + c)) (1 : A) ∈ W := by
        obtain ⟨k, hk⟩ := (Nat.factorial_dvd_factorial (le_max_left ℓ N)).trans
          (Nat.factorial_dvd_ascFactorial (ν i + 1) c)
        rw [hk, Nat.cast_mul, mul_smul]
        refine Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ ?_)))
        have htail : Finsupp.single (Function.update ν i (ν i + c)) (1 : A) ∈ U.symbolTail N := by
          refine Finsupp.single_mem_supported A 1 ?_
          have := Finset.single_le_sum (f := Function.update ν i (ν i + c))
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [Function.update_self] at this
          show N ≤ _
          omega
        refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨0, m.pos⟩ ?_)
        show _ ∈ hA ^ 0 • U.symbolTail (N - 0)
        rw [pow_zero, one_smul, Nat.sub_zero]
        exact htail
      have := add_mem h1 (Submodule.mem_sup_right h2)
      rwa [sub_add_cancel] at this
  have hQ : ∀ i (q : _ ⧸ W), ∃ q', U.equation i ^ c • q = hA • q' := by
    intro i q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hfc i v)
    obtain ⟨v', _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    refine ⟨Submodule.Quotient.mk v', ?_⟩
    rw [← Submodule.Quotient.mk_smul, ← hyz, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero W).mpr hz, add_zero, Submodule.Quotient.mk_smul]
  have hpow : ∀ i (k : ℕ) (q : _ ⧸ W), ∃ q', U.equation i ^ (c * k) • q = hA ^ k • q' := by
    intro i k
    induction k with
    | zero => intro q; exact ⟨q, by rw [mul_zero, pow_zero, pow_zero]⟩
    | succ k ih =>
      intro q
      obtain ⟨q', hq'⟩ := ih q
      obtain ⟨q'', hq''⟩ := hQ i q'
      refine ⟨q'', ?_⟩
      rw [mul_add, mul_one, pow_add, mul_comm, mul_smul, hq', smul_comm, hq'', pow_succ, mul_smul]
  have hann : ∀ v, (Submodule.Quotient.mk (hA ^ (m : ℕ) • v) : _ ⧸ W) = 0 := fun v =>
    (Submodule.Quotient.mk_eq_zero W).mpr (hhm v)
  have hhA : hA ^ (m : ℕ) ∈ Module.annihilator A (_ ⧸ W) := by
    refine Module.mem_annihilator.mpr fun q => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
    rw [← Submodule.Quotient.mk_smul]; exact hann v
  have hf : ∀ i, U.equation i ^ (c * m) ∈ Module.annihilator A (_ ⧸ W) := by
    intro i
    refine Module.mem_annihilator.mpr fun q => ?_
    obtain ⟨q', hq'⟩ := hpow i m q
    rw [hq']
    exact Module.mem_annihilator.mp hhA q'
  have hI : hIdeal A ⊔ RingHom.ker U.ε.toRingHom ≤ (Module.annihilator A (_ ⧸ W)).radical := by
    refine sup_le ?_ ?_
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ⟨_, hhA⟩)
    · rw [← U.generates]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hf i⟩
  have hFG : (hIdeal A ⊔ RingHom.ker U.ε.toRingHom).FG := by
    rw [← U.generates]
    exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span (Set.finite_range _))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI hFG
  refine ⟨⟨n + 1, n.succ_pos⟩, ?_⟩
  refine Submodule.smul_le.mpr fun r hr v _ => ?_
  have hr' : r ∈ Module.annihilator A (_ ⧸ W) := hn (Ideal.pow_le_pow_right n.le_succ hr)
  refine (Submodule.Quotient.mk_eq_zero W).mp ?_
  rw [Submodule.Quotient.mk_smul]
  exact Module.mem_annihilator.mp hr' _

end WeightedNilpotentHelpers

section JacksonOrderHelpers

/-- An operator whose commutator with each scalar `a` is `δ a • π + (t * δ a) • F`, with `π`
linear and `t ^ N` killing the target, has order at most `N`. -/
private theorem jf_order_aux {R P X Y : Type*} [CommRing R] [CommRing P] [Algebra R P]
    [AddCommGroup X] [Module R X] [Module P X] [IsScalarTower R P X]
    [AddCommGroup Y] [Module R Y] [Module P Y] [IsScalarTower R P Y]
    (π : X →ₗ[P] Y) (F : X →ₗ[R] Y) (δ : P → P) (t : P) (N : ℕ)
    (hF : ∀ (a : P) (y : X), F (a • y) = a • F y + δ a • π y + (t * δ a) • F y)
    (hkill : ∀ y : Y, t ^ N • y = 0) :
    ∀ s : ℕ, s ≤ N → ∀ (G : X →ₗ[R] Y) (α γ : P),
      (∀ y, G y = α • π y + (t ^ (N - s) * γ) • F y) →
      G.IsDifferentialOperatorOfOrderLE P s := by
  intro s
  induction s with
  | zero =>
    intro _ G α γ hG
    refine LinearMap.isDifferentialOperatorOfOrderLE_zero_iff.mpr fun g y => ?_
    have h0 : ∀ y, G y = α • π y := fun y => by
      rw [hG, Nat.sub_zero, mul_comm, mul_smul, hkill, smul_zero, add_zero]
    rw [h0, h0, map_smul, smul_comm]
  | succ s ih =>
    intro hs G α γ hG
    refine LinearMap.isDifferentialOperatorOfOrderLE_succ_iff.mpr fun g => ?_
    refine ih (by omega) _ (t ^ (N - (s + 1)) * γ * δ g) (γ * δ g) fun y => ?_
    rw [LinearMap.commSMul_apply, hG, hG, hF, map_smul]
    have ht : t ^ (N - s) = t ^ (N - (s + 1)) * t := by
      rw [← pow_succ]; congr 1; omega
    rw [ht]
    module

end JacksonOrderHelpers

section WeightedProjectionHelpers
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R] (U : Presentation A R)
local notation "V" => (Fin U.arity → ℕ) →₀ A

/-- Every mixed symbol sum is a realized free symbol sum in each finite quotient. -/
private theorem rf2A_exists_rep (hr : U.RegularEquations) (k : ℕ) (y : U.mixedSpan) :
    ∃ v : V, (U.level (k + 1) (k + 1)).mkQ (U.realize v) = (U.level (k + 1) (k + 1)).mkQ y := by
  obtain ⟨e, he⟩ := U.relations_mod hr k.succPNat
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (e.symm (Submodule.mkQ _ y))
  refine ⟨v, ?_⟩
  have h0 := (he v).symm.trans ((congrArg e hv).trans (e.apply_symm_apply _))
  exact (Submodule.Quotient.eq _).mpr (Submodule.mem_sup_left ((Submodule.Quotient.eq _).mp h0))

/-- Realization carries the weighted denominator at a suitable precision into a given level. -/
private theorem rf2A_weighted_le_level (hr : U.RegularEquations) (k : ℕ) :
    ∃ ℓ N : ℕ+, U.weightedLevel (k + 1) ℓ N ≤ (U.level (k + 1) (k + 1)).comap U.realize := by
  obtain ⟨ℓ, N, h⟩ := (U.weighted_cofinal k.succPNat).2 k.succPNat
  refine ⟨ℓ, N, ?_⟩
  have hm : (algebraMap S A ADII.h ^ (k + 1)) • (⊤ : Submodule A V) ≤
      (U.level (k + 1) (k + 1)).comap U.realize := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ trivial)
  refine sup_le (h.trans (sup_le hm ?_)) ?_
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    rw [Submodule.mem_comap, map_smul]
    refine Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ ?_)
    exact (Finsupp.mem_span_image_iff_linearCombination A).mpr ⟨w, hw, rfl⟩
  · intro v hv
    obtain ⟨e, he⟩ := U.relations_mod hr k.succPNat
    have h1 : (Submodule.mkQ ((algebraMap S A ADII.h ^ (k.succPNat : ℕ)) • (⊤ : Submodule A V) ⊔
        U.relations)) v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right hv)
    have h0 := (he v).symm.trans ((congrArg e h1).trans (map_zero e))
    exact Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero _).mp h0)

/-- The weighted quotient is a quotient of a finite level of the completed module. -/
private theorem rf2A_exists_descend (hr : U.RegularEquations) (m ℓ N : ℕ+) :
    ∃ k : ℕ, ∃ L : (U.mixedSpan ⧸ U.level (k + 1) (k + 1)) →ₗ[A] V ⧸ U.weightedLevel m ℓ N,
      ∀ v, L ((U.level (k + 1) (k + 1)).mkQ (U.realize v)) = (U.weightedLevel m ℓ N).mkQ v := by
  obtain ⟨e, he⟩ := U.relations_mod hr m
  obtain ⟨k0, hk0⟩ := (U.weighted_cofinal m).1 ℓ N
  have hle : (algebraMap S A ADII.h ^ (m : ℕ)) • (⊤ : Submodule A V) ⊔ U.relations ≤
      U.weightedLevel m ℓ N := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  let ψ : U.mixedSpan →ₗ[A] V ⧸ U.weightedLevel m ℓ N :=
    (Submodule.factor hle).comp (e.symm.toLinearMap.comp (Submodule.mkQ _))
  have hψ (v : V) : ψ (U.realize v) = (U.weightedLevel m ℓ N).mkQ v := by
    refine Eq.trans (congrArg (Submodule.factor hle) ?_) (Submodule.factor_mk hle v)
    exact (congrArg e.symm (he v).symm).trans (e.symm_apply_apply _)
  have hker : U.level m k0 ≤ LinearMap.ker ψ := by
    refine sup_le ?_ ?_
    · intro y hy
      obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (ψ w)
      rw [LinearMap.mem_ker, map_smul, ← hz, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.smul_mem_pointwise_smul _ _ _ trivial)))
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination A).mp hw
      rw [LinearMap.mem_ker, ← map_smul]
      change ψ (U.realize _) = 0
      rw [hψ]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (hk0
        (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ hc))))
  let k := max (m : ℕ) k0
  have hk : U.level (k + 1) (k + 1) ≤ LinearMap.ker ψ :=
    (U.level_anti ((le_max_left _ _).trans k.le_succ) ((le_max_right _ _).trans k.le_succ)).trans hker
  exact ⟨k, Submodule.liftQ _ ψ hk, fun v ↦ (Submodule.liftQ_apply _ ψ _).trans (hψ v)⟩

/-- Compatible families vanish at all coarser levels. -/
private theorem rf2A_val_mono (x : U.completedModule) {k n : ℕ} (hkn : k ≤ n) (hx : x.val n = 0) :
    x.val k = 0 := by
  induction n, hkn using Nat.le_induction with
  | base => exact hx
  | succ n _ ih => exact ih ((x.2 n).symm.trans ((congrArg _ hx).trans (map_zero _)))
end WeightedProjectionHelpers

section WeightedProjection
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R] (U : Presentation A R)
local notation "V" => (Fin U.arity → ℕ) →₀ A

/-- Paper: Complete Definition A.3.3.4, p. 471, and (A.3.6.5), p. 502. There is exactly one continuous
linear projection from the doubly completed module to the weighted coefficient quotient
`H_{m,ℓ,N} = V/(hᵐV + ℓ!·G_N + relations)` which sends the symbol realized by `v` to the class of `v`. -/
theorem existsUnique_weightedProjection (hr : U.RegularEquations) (m ℓ N : ℕ+) :
    ∃! π : U.completedModule →ₗ[A] V ⧸ U.weightedLevel m ℓ N,
      (∀ v : V, π (U.toCompleted (U.realize v)) = (U.weightedLevel m ℓ N).mkQ v) ∧
      ∃ k, ∀ x : U.completedModule, x.val k = 0 → π x = 0 := by
  obtain ⟨k, L, hL⟩ := rf2A_exists_descend U hr m ℓ N
  let p : U.completedModule →ₗ[A] U.mixedSpan ⧸ U.level (k + 1) (k + 1) :=
    (LinearMap.proj (φ := fun n ↦ U.mixedSpan ⧸ U.level (n + 1) (n + 1)) k).comp (Submodule.subtype _)
  refine ⟨L.comp p, ⟨hL, k, fun x hx ↦ (congrArg L hx).trans (map_zero L)⟩, ?_⟩
  rintro π ⟨h1, k', h2⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (x.val (max k k'))
  obtain ⟨v, hv⟩ := rf2A_exists_rep U hr (max k k') y
  have h0 : (x - U.toCompleted (U.realize v)).val (max k k') = 0 :=
    sub_eq_zero.mpr (hy.symm.trans hv.symm)
  have h3 := h2 _ (rf2A_val_mono U _ (le_max_right _ _) h0)
  have h4 : L.comp p (x - U.toCompleted (U.realize v)) = 0 :=
    (congrArg L (rf2A_val_mono U _ (le_max_left _ _) h0)).trans (map_zero L)
  rw [map_sub, sub_eq_zero] at h3 h4
  exact h3.trans ((h1 v).trans ((hL v).symm.trans h4.symm))

/-- Paper: Complete (A.3.6.5), p. 502. The canonical projection of the completed module to
`Q = H_{m,ℓ,N}`. -/
def weightedProjection (hr : U.RegularEquations) (m ℓ N : ℕ+) :
    U.completedModule →ₗ[A] V ⧸ U.weightedLevel m ℓ N :=
  (existsUnique_weightedProjection U hr m ℓ N).exists.choose

/-- Paper: Complete (A.3.6.5), p. 502. Values of the projection on realized symbols, and its
continuity. -/
theorem weightedProjection_spec (hr : U.RegularEquations) (m ℓ N : ℕ+) :
    (∀ v : V, weightedProjection U hr m ℓ N (U.toCompleted (U.realize v)) =
      (U.weightedLevel m ℓ N).mkQ v) ∧
      ∃ k, ∀ x : U.completedModule, x.val k = 0 → weightedProjection U hr m ℓ N x = 0 :=
  (existsUnique_weightedProjection U hr m ℓ N).exists.choose_spec

/-- Paper: Complete (A.3.6.5), p. 502. The projection to `H_{m,ℓ,N}` is surjective. -/
theorem weightedProjection_surjective (hr : U.RegularEquations) (m ℓ N : ℕ+) :
    Function.Surjective (weightedProjection U hr m ℓ N) := fun y ↦ by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨_, (weightedProjection_spec U hr m ℓ N).1 v⟩

/-- Any map on one finite level with the right values on free symbols computes the projection. -/
private theorem rf2A_projection_eq (hr : U.RegularEquations) (m ℓ N : ℕ+) (k : ℕ)
    (L : (U.mixedSpan ⧸ U.level (k + 1) (k + 1)) →ₗ[A] V ⧸ U.weightedLevel m ℓ N)
    (hL : ∀ v, L ((U.level (k + 1) (k + 1)).mkQ (U.realize v)) = (U.weightedLevel m ℓ N).mkQ v)
    (x : U.completedModule) : weightedProjection U hr m ℓ N x = L (x.val k) := by
  let p : U.completedModule →ₗ[A] U.mixedSpan ⧸ U.level (k + 1) (k + 1) :=
    (LinearMap.proj (φ := fun n ↦ U.mixedSpan ⧸ U.level (n + 1) (n + 1)) k).comp (Submodule.subtype _)
  exact LinearMap.congr_fun ((existsUnique_weightedProjection U hr m ℓ N).unique
    (weightedProjection_spec U hr m ℓ N)
    (y₂ := L.comp p) ⟨hL, k, fun x hx ↦ (congrArg L hx).trans (map_zero L)⟩) x

/-- The weighted quotients dominate the finite levels. -/
private theorem rf2A_level_of_projection (hr : U.RegularEquations) (m ℓ N : ℕ+) (k : ℕ)
    (hle : U.weightedLevel m ℓ N ≤ (U.level (k + 1) (k + 1)).comap U.realize)
    (x : U.completedModule) :
    Submodule.mapQ _ _ U.realize hle (weightedProjection U hr m ℓ N x) = x.val k := by
  obtain ⟨k', hk'⟩ := (weightedProjection_spec U hr m ℓ N).2
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (x.val (max k k'))
  obtain ⟨v, hv⟩ := rf2A_exists_rep U hr (max k k') y
  have h0 : (x - U.toCompleted (U.realize v)).val (max k k') = 0 :=
    sub_eq_zero.mpr (hy.symm.trans hv.symm)
  have h3 := hk' _ (rf2A_val_mono U _ (le_max_right _ _) h0)
  have h4 := sub_eq_zero.mp (rf2A_val_mono U _ (le_max_left _ _) h0)
  rw [map_sub, sub_eq_zero, (weightedProjection_spec U hr m ℓ N).1] at h3
  rw [h3]
  exact (Submodule.mapQ_apply _ _ _ _).trans h4.symm
end WeightedProjection

section OrderTransferHelpers

/-- Precomposition with a linear map preserves the order of a differential operator. -/
private theorem rf2A_order_precomp {R P X Y Z : Type*} [CommRing R] [CommRing P] [Algebra R P]
    [AddCommGroup X] [Module R X] [Module P X] [IsScalarTower R P X]
    [AddCommGroup Y] [Module R Y] [Module P Y] [IsScalarTower R P Y]
    [AddCommGroup Z] [Module R Z] [Module P Z] [IsScalarTower R P Z] (L : Z →ₗ[P] X) (s : ℕ) :
    ∀ F : X →ₗ[R] Y, F.IsDifferentialOperatorOfOrderLE P s →
      (F ∘ₗ L.restrictScalars R).IsDifferentialOperatorOfOrderLE P s := by
  induction s with
  | zero =>
    intro F hF
    refine LinearMap.isDifferentialOperatorOfOrderLE_zero_iff.mpr fun g y ↦ ?_
    exact (congrArg F (map_smul L g y)).trans (hF g (L y))
  | succ s ih =>
    intro F hF
    refine LinearMap.isDifferentialOperatorOfOrderLE_succ_iff.mpr fun g ↦ ?_
    have h := ih _ (LinearMap.isDifferentialOperatorOfOrderLE_succ_iff.mp hF g)
    convert h using 1
    ext y
    exact congrArg (fun z ↦ F z - g • F (L y)) (map_smul L g y)

/-- Transfer of a finite-order description from the finite levels to the weighted quotients. -/
private theorem rf2A_order_transfer {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : Presentation A R) (hr : U.RegularEquations) (D : U.completedModule → U.completedModule)
    (hD : ∀ n, ∃ k s : ℕ, ∃ F : (U.mixedSpan ⧸ U.level (k+1) (k+1)) →ₗ[S]
        (U.mixedSpan ⧸ U.level (n+1) (n+1)),
      F.IsDifferentialOperatorOfOrderLE A s ∧ ∀ x : U.completedModule, F (x.val k) = (D x).val n)
    (m ℓ N : ℕ+) :
    ∃ (m' ℓ' N' : ℕ+) (s : ℕ)
      (F : (((Fin U.arity → ℕ) →₀ A) ⧸ U.weightedLevel m' ℓ' N') →ₗ[S]
        (((Fin U.arity → ℕ) →₀ A) ⧸ U.weightedLevel m ℓ N)),
      F.IsDifferentialOperatorOfOrderLE A s ∧
      ∀ x : U.completedModule, F (weightedProjection U hr m' ℓ' N' x) =
        weightedProjection U hr m ℓ N (D x) := by
  obtain ⟨n, L, hL⟩ := rf2A_exists_descend U hr m ℓ N
  obtain ⟨k, s, F, hF, hFx⟩ := hD n
  obtain ⟨ℓ', N', hle⟩ := rf2A_weighted_le_level U hr k
  refine ⟨k.succPNat, ℓ', N', s, (L.restrictScalars S) ∘ₗ F ∘ₗ
    (Submodule.mapQ _ _ U.realize hle).restrictScalars S, ?_, fun x ↦ ?_⟩
  · exact LinearMap.isDifferentialOperatorOfOrderLE_postcomp L (rf2A_order_precomp _ s F hF)
  · have h1 := rf2A_level_of_projection U hr k.succPNat ℓ' N' k hle x
    have h2 := rf2A_projection_eq U hr m ℓ N n L hL (D x)
    rw [h2, ← hFx x, ← h1]
    rfl
end OrderTransferHelpers

variable {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "P" => P[T.vars]

/-- Paper: Complete Definition A.3.6.3, p. 502. At every positive finite output precision a power
of the ordinary ideal kills the entire weighted coefficient quotient. -/
theorem weighted_nilpotent (_hr : T.data.RegularEquations) (m ℓ N : ℕ+) (_hN : m ≤ N) :
    ∃ b : ℕ+, T.ordinaryIdeal^(b : ℕ) • (⊤ : Submodule P ((Fin T.data.arity → ℕ) →₀ P)) ≤
      T.data.weightedLevel m ℓ N :=
  wn_main T.data m ℓ N

section JacksonSpecHelpers

/-- The twisted Leibniz rule for the localized Jackson operator, in the form
`∂ (a w) = a ∂ w + (∂ a) w + (h Xᵢ ∂ a) ∂ w`. -/
private theorem jf_localPartial_smul (i : Fin T.vars) (a : MvPolynomial (Fin T.vars) S)
    (w : Localization (scalarDenoms (MvPolynomial (Fin T.vars) S))) :
    localPartial i (a • w) = a • localPartial i w + ADII.jacksonPolynomial i a • w +
      (MvPolynomial.C ADII.h * MvPolynomial.X i * ADII.jacksonPolynomial i a) •
        localPartial i w := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms (MvPolynomial (Fin T.vars) S)) w
  have hσ := ADII.jacksonPolynomial_difference i a
  have hmul : ADII.jacksonPolynomial i (a * p) = a * ADII.jacksonPolynomial i p +
      ADII.jacksonPolynomial i a * p +
      MvPolynomial.C ADII.h * MvPolynomial.X i * ADII.jacksonPolynomial i a *
        ADII.jacksonPolynomial i p := by
    rw [ADII.jacksonPolynomial_mul, hσ]; ring
  rw [IsLocalization.smul_mk', localPartial_fraction, localPartial_fraction, hmul]
  obtain ⟨u, hu⟩ : ∃ u, ∀ x, IsLocalization.mk'
      (Localization (scalarDenoms (MvPolynomial (Fin T.vars) S))) x s =
      algebraMap _ (Localization (scalarDenoms (MvPolynomial (Fin T.vars) S))) x * u :=
    ⟨_, fun x => IsLocalization.mk'_eq_mul_mk'_one x s⟩
  simp only [hu, Algebra.smul_def, map_add, map_mul]
  ring

/-- Reduction of `jackson_finite_order` to the defining properties of the Jackson operator
on the completed module (those of `PolynomialPresentation.exists_partial`). -/
private theorem jf_of_spec (i : Fin T.vars) (n : ℕ)
    (D : T.data.completedModule →ₗ[S] T.data.completedModule)
    (hD : (∀ x : T.data.mixedSpan, D (T.data.toCompleted x) =
        T.data.toCompleted ⟨localPartial i x.val, T.partial_mem i x⟩) ∧
      ∀ n, ∃ k, ∀ x : T.data.completedModule, x.val k = 0 → (D x).val n = 0) :
    ∃ k s : ℕ, ∃ F : (T.data.mixedSpan ⧸ T.data.level (k+1) (k+1)) →ₗ[S]
        (T.data.mixedSpan ⧸ T.data.level (n+1) (n+1)),
      F.IsDifferentialOperatorOfOrderLE (MvPolynomial (Fin T.vars) S) s ∧
      ∀ x : T.data.completedModule, F (x.val k) = (D x).val n := by
  obtain ⟨k0, hk0⟩ := hD.2 n
  set k := max k0 n with hk
  set Lk := T.data.level (k+1) (k+1)
  set Ln := T.data.level (n+1) (n+1)
  -- the Jackson operator on the algebraic span
  let δ : T.data.mixedSpan →ₗ[S] T.data.mixedSpan :=
    { toFun := fun x => ⟨localPartial i x.val, T.partial_mem i x⟩
      map_add' := fun x y => Subtype.ext (map_add (localPartial i) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (localPartial i) c x.val) }
  have hδ : ∀ x, (δ x).val = localPartial i x.val := fun _ => rfl
  have hval : ∀ (j : ℕ) (x : T.data.mixedSpan),
      (T.data.toCompleted x).val j = (T.data.level (j+1) (j+1)).mkQ x := fun _ _ => rfl
  have hlev : Lk.restrictScalars S ≤ (Ln.restrictScalars S).comap δ := by
    intro z hz
    have h0 : (T.data.toCompleted z).val k0 = 0 := by
      rw [hval]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Presentation.level_anti T.data (Nat.succ_le_succ (le_max_left k0 n))
          (Nat.succ_le_succ (le_max_left k0 n)) hz)
    have h1 := hk0 _ h0
    rw [hD.1, hval] at h1
    show δ z ∈ Ln
    exact (Submodule.Quotient.mk_eq_zero Ln).mp h1
  let F : (T.data.mixedSpan ⧸ Lk) →ₗ[S] (T.data.mixedSpan ⧸ Ln) :=
    (Submodule.Quotient.restrictScalarsEquiv S Ln).toLinearMap ∘ₗ
      (Submodule.mapQ (Lk.restrictScalars S) (Ln.restrictScalars S) δ hlev) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv S Lk).symm.toLinearMap
  have hF : ∀ z, F (Lk.mkQ z) = Ln.mkQ (δ z) := fun _ => rfl
  have hLkn : Lk ≤ Ln := Presentation.level_anti T.data
    (Nat.succ_le_succ (le_max_right k0 n)) (Nat.succ_le_succ (le_max_right k0 n))
  let π := Submodule.factor hLkn
  have hπ : ∀ z, π (Lk.mkQ z) = Ln.mkQ z := fun z => Submodule.factor_mk hLkn z
  refine ⟨k, n + 1, F, ?_, ?_⟩
  · refine jf_order_aux π F (ADII.jacksonPolynomial i)
      (MvPolynomial.C ADII.h * MvPolynomial.X i) (n + 1) ?_ ?_ (n + 1) le_rfl F 0 1
      fun y => by rw [Nat.sub_self, pow_zero, mul_one, one_smul, zero_smul, zero_add]
    · intro a y
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← LinearMap.map_smul Lk.mkQ, hF, hF, hπ, ← LinearMap.map_smul Ln.mkQ,
        ← LinearMap.map_smul Ln.mkQ, ← LinearMap.map_smul Ln.mkQ, ← map_add, ← map_add]
      congr 1
      exact Subtype.ext (by
        simp only [hδ, Submodule.coe_smul, Submodule.coe_add]
        exact jf_localPartial_smul T i a z.val)
    · intro y
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← LinearMap.map_smul Ln.mkQ]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have : (MvPolynomial.C ADII.h * MvPolynomial.X i) ^ (n + 1) • z =
          (MvPolynomial.X i : MvPolynomial (Fin T.vars) S) ^ (n + 1) •
            ((algebraMap S (MvPolynomial (Fin T.vars) S) ADII.h) ^ (n + 1) • z) := by
        rw [smul_smul, MvPolynomial.algebraMap_eq, mul_pow, mul_comm ((MvPolynomial.X i : MvPolynomial (Fin T.vars) S) ^ (n + 1))]
      rw [this]
      exact Ln.smul_mem _ (Submodule.mem_sup_left
        (Submodule.smul_mem_pointwise_smul _ _ _ trivial))
  · intro x
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (x.val k)
    have hcompat : ∀ (y : T.data.completedModule) (j : ℕ), y.val (k0 + j) = 0 → y.val k0 = 0 := by
      intro y j
      induction j with
      | zero => exact id
      | succ j ih =>
        intro hy
        refine ih ?_
        have := y.2 (k0 + j)
        have hy' : y.val (k0 + j + 1) = 0 := hy
        rw [← this, hy', map_zero]
    have hx0 : (x - T.data.toCompleted z).val k0 = 0 := by
      refine hcompat _ (k - k0) ?_
      rw [Nat.add_sub_cancel' (le_max_left k0 n)]
      show x.val k - (T.data.toCompleted z).val k = 0
      rw [hval, ← hz, sub_self]
    have h1 := hk0 _ hx0
    rw [map_sub] at h1
    have h2 : (D x).val n = (D (T.data.toCompleted z)).val n := sub_eq_zero.mp h1
    rw [h2, hD.1, hval, ← hz]
    rfl

end JacksonSpecHelpers

/-- Paper: Complete Lemma A.3.6.4, p. 502 (last sentence). Each Jackson derivative has finite ordinary
differential order as a map to `H_{m,ℓ,N}` from a sufficiently fine weighted quotient
`H_{m',ℓ',N'}`. The projections are the canonical ones (`weightedProjection`).
Deviation: the condition `m ≤ N` of Definition A.3.3.4 on the target is not needed. -/
theorem jackson_finite_order (hr : T.data.RegularEquations) (i : Fin T.vars) (m ℓ N : ℕ+) :
    ∃ (m' ℓ' N' : ℕ+) (s : ℕ)
      (F : (((Fin T.data.arity → ℕ) →₀ P) ⧸ T.data.weightedLevel m' ℓ' N') →ₗ[S]
        (((Fin T.data.arity → ℕ) →₀ P) ⧸ T.data.weightedLevel m ℓ N)),
      F.IsDifferentialOperatorOfOrderLE P s ∧
      ∀ x : T.data.completedModule, F (weightedProjection T.data hr m' ℓ' N' x) =
        weightedProjection T.data hr m ℓ N (T.partialOp i x) :=
  rf2A_order_transfer T.data hr (T.partialOp i)
    (fun n ↦ jf_of_spec T i n (T.partialOp i) (T.partialOp_spec i)) m ℓ N

section HomotopyOrderHelpers

section

/-- Surjective linear precomposition reflects ordinary differential order. -/
private theorem w354_15_order_descend {B M N Q : Type*} [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module B M] [Module S M] [IsScalarTower S B M]
    [AddCommGroup N] [Module B N] [Module S N] [IsScalarTower S B N]
    [AddCommGroup Q] [Module B Q] [Module S Q] [IsScalarTower S B Q]
    (L : M →ₗ[B] N) (hL : Function.Surjective L) (F : N →ₗ[S] Q) (s : ℕ)
    (hF : (F ∘ₗ L.restrictScalars S).IsDifferentialOperatorOfOrderLE B s) :
    F.IsDifferentialOperatorOfOrderLE B s := by
  induction s generalizing F with
  | zero =>
    refine LinearMap.isDifferentialOperatorOfOrderLE_zero_iff.mpr fun g y ↦ ?_
    obtain ⟨x, rfl⟩ := hL y
    rw [← map_smul]
    exact LinearMap.isDifferentialOperatorOfOrderLE_zero_iff.mp hF g x
  | succ s ih =>
    refine LinearMap.isDifferentialOperatorOfOrderLE_succ_iff.mpr fun g ↦ ih _ ?_
    have he : (F.commSMul g) ∘ₗ L.restrictScalars S =
        (F ∘ₗ L.restrictScalars S).commSMul g := by
      ext x
      simp only [LinearMap.commSMul_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        map_smul]
    rw [he]
    exact LinearMap.isDifferentialOperatorOfOrderLE_succ_iff.mp hF g

private def w354_15_twist {B Q : Type*} [CommRing B] [Algebra S B]
    [AddCommGroup Q] [Module B Q] [Module S Q] [IsScalarTower S B Q]
    (D : B →ₗ[S] Q) (p q : B) : B →ₗ[S] Q :=
  q • (D ∘ₗ (LinearMap.mulLeft B p).restrictScalars S)

private theorem w354_15_twist_apply {B Q : Type*} [CommRing B] [Algebra S B]
    [AddCommGroup Q] [Module B Q] [Module S Q] [IsScalarTower S B Q]
    (D : B →ₗ[S] Q) (p q x : B) : w354_15_twist D p q x = q • D (p * x) := by rfl

/-- Each commutator gains one power of the ideal on the input or the output. -/
private theorem w354_15_order_of_substitutions {B Q : Type*} [CommRing B] [Algebra S B]
    [AddCommGroup Q] [Module B Q] [Module S Q] [IsScalarTower S B Q]
    (𝔟 : Ideal B) (ρ α : B →ₐ[S] B)
    (hρ : ∀ a, a - ρ a ∈ 𝔟) (hα : ∀ a, α a - a ∈ 𝔟) (D : B →ₗ[S] Q)
    (hD : ∀ a x, D (ρ a * x) = α a • D x)
    (k b : ℕ) (hk : ∀ x ∈ 𝔟 ^ k, D x = 0) (hb : ∀ a ∈ 𝔟 ^ b, ∀ z : Q, a • z = 0) :
    D.IsDifferentialOperatorOfOrderLE B (k + b) := by
  have hcomm (p q g : B) : (w354_15_twist D p q).commSMul g =
      w354_15_twist D ((g - ρ g) * p) q + w354_15_twist D p ((α g - g) * q) := by
    ext x
    simp only [LinearMap.commSMul_apply, LinearMap.add_apply, w354_15_twist_apply,
      smul_eq_mul, sub_mul, mul_assoc, map_sub, smul_sub, ← mul_smul, hD]
    rw [mul_left_comm p g, mul_comm q (α g), sub_smul]
    abel
  have hz (n r t : ℕ) (p q : B) (hp : p ∈ 𝔟 ^ r) (hq : q ∈ 𝔟 ^ t)
      (hn : k + b ≤ n + r + t) :
      (w354_15_twist D p q).IsDifferentialOperatorOfOrderLE B n := by
    induction n generalizing r t p q with
    | zero =>
      have he : w354_15_twist D p q = 0 := by
        ext x
        rw [w354_15_twist_apply, LinearMap.zero_apply]
        by_cases hr : k ≤ r
        · rw [hk _ ((𝔟 ^ k).mul_mem_right x (Ideal.pow_le_pow_right hr hp)), smul_zero]
        · exact hb q (Ideal.pow_le_pow_right (by omega) hq) _
      rw [he]
      exact LinearMap.zero_isDifferentialOperatorOfOrderLE 0
    | succ n ih =>
      refine LinearMap.isDifferentialOperatorOfOrderLE_succ_iff.mpr fun g ↦ ?_
      rw [hcomm]
      have hp' : (g - ρ g) * p ∈ 𝔟 ^ (r + 1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul (hρ g) hp
      have hq' : (α g - g) * q ∈ 𝔟 ^ (t + 1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul (hα g) hq
      exact LinearMap.isDifferentialOperatorOfOrderLE_add
        (ih (r+1) t _ _ hp' hq (by omega)) (ih r (t+1) _ _ hp hq' (by omega))
  have he : w354_15_twist D 1 1 = D := by
    ext x
    rw [w354_15_twist_apply, one_mul, one_smul]
  rw [← he]
  exact hz (k+b) 0 0 1 1 (by rw [pow_zero, Ideal.one_eq_top]; trivial) (by rw [pow_zero, Ideal.one_eq_top]; trivial) (by omega)

private theorem w354_15_factor {B Q : Type*} [CommRing B] [Algebra S B]
    [AddCommGroup Q] [Module S Q] {𝔟 : Ideal B} {k : ℕ}
    (D : AdicCompletion 𝔟 B →ₗ[S] Q) (hD : ∀ z, z.val k = 0 → D z = 0) :
    ∃ F : (B ⧸ 𝔟 ^ k) →ₗ[S] Q, ∀ z, F (AdicCompletion.evalₐ 𝔟 k z) = D z := by
  let e := (AdicCompletion.evalₐ 𝔟 k).toLinearMap.restrictScalars S
  have he : LinearMap.ker e ≤ LinearMap.ker D := by
    intro z hz
    refine LinearMap.mem_ker.mpr (hD z ?_)
    rw [← AdicCompletion.eval_apply, ← AdicCompletion.factor_evalₐ_eq_eval 𝔟 z (le_of_eq (Ideal.mul_top _).symm)]
    exact (congrArg (Ideal.Quotient.factor _) hz).trans (map_zero _)
  let F := e.liftOfSurjective (AdicCompletion.surjective_evalₐ 𝔟 k) ⟨D, he⟩
  exact ⟨F, fun z ↦ e.equivOfSurjective_apply _ he⟩

/-- Cancellation of the first integral in the two-differential formula. -/
private theorem w354_15_pair_scalar {B Q : Type*} [CommRing B] [Algebra S B]
    [AddCommGroup Q] [Module S Q] [Module B Q] [IsScalarTower S B Q]
    (c : S) (p x y : B) (u v : Q) :
    c • p • (x • u + y • v) - c • (p * x) • u = (p * y) • c • v := by
  rw [smul_add, smul_add, mul_smul, add_sub_cancel_left, mul_smul,
    smul_comm c p, smul_comm c y]

end

section
variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module P[n] Q] [Module S Q]
    [IsScalarTower S P[n] Q]

private theorem w354_15_erase_add (μ : Fin n →₀ ℕ) (t k : Fin n) (h : k ≠ t) :
    (μ + Finsupp.single k 1).erase t = μ.erase t + Finsupp.single k 1 := by
  ext u
  by_cases hu : u = t
  · subst u
    simp only [Finsupp.erase_same, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h),
      add_zero]
  · simp only [Finsupp.erase_ne hu, Finsupp.add_apply]

private theorem w354_15_erase_comm (μ : Fin n →₀ ℕ) (t u : Fin n) :
    (μ.erase t).erase u = (μ.erase u).erase t := by
  ext k
  by_cases ht : k = t
  · subst k
    by_cases hu : t = u
    · subst u; rfl
    · rw [Finsupp.erase_ne hu, Finsupp.erase_same, Finsupp.erase_same]
  · by_cases hu : k = u
    · subst k
      rw [Finsupp.erase_same, Finsupp.erase_ne ht, Finsupp.erase_same]
    · rw [Finsupp.erase_ne hu, Finsupp.erase_ne ht, Finsupp.erase_ne ht, Finsupp.erase_ne hu]

/-- The spectator variables act semilinearly in a monomial integral. -/
private theorem w354_15_semilinear (D : P[n] →ₗ[S] Q) (t u x : Fin n) (htu : t ≠ u)
    (w : ℕ → Q)
    (hD : ∀ μ : Fin n →₀ ℕ, D (MvPolynomial.monomial μ 1) =
      ((MvPolynomial.monomial ((μ.erase t).erase u) 1 : P[n]) * MvPolynomial.X x ^ μ u) • w (μ t)) :
    ∀ a p, D (MvPolynomial.rename (fun k ↦ if k = t then u else k) a * p) =
      MvPolynomial.rename (fun k ↦ if k = t ∨ k = u then x else k) a • D p := by
  have hX (k : Fin n) (hkt : k ≠ t) (p : P[n]) :
      D (MvPolynomial.X k * p) = (MvPolynomial.X (if k = u then x else k) : P[n]) • D p := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, map_add, smul_add, hp, hq]
    | monomial μ c =>
      have hc : MvPolynomial.monomial μ c = c • MvPolynomial.monomial μ 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hc, mul_smul_comm, map_smul, map_smul, ← smul_comm c]
      rw [mul_comm, ← pow_one (MvPolynomial.X k), ← MvPolynomial.monomial_add_single]
      have ht' : ((μ + Finsupp.single k 1 : Fin n →₀ ℕ) t) = μ t := by
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hkt.symm, add_zero]
      rw [hD, hD, ht', w354_15_erase_add μ t k hkt]
      have hfactor :
          (MvPolynomial.monomial ((μ.erase t + Finsupp.single k 1).erase u) 1 : P[n]) *
                MvPolynomial.X x ^ ((μ + Finsupp.single k 1 : Fin n →₀ ℕ) u) =
            MvPolynomial.X (if k = u then x else k) *
              (MvPolynomial.monomial ((μ.erase t).erase u) 1 * MvPolynomial.X x ^ μ u) := by
        by_cases hku : k = u
        · subst k
          have he (v : Fin n →₀ ℕ) : (v + Finsupp.single u 1).erase u = v.erase u := by
            ext j
            by_cases hj : j = u
            · subst j
              simp only [Finsupp.erase_same]
            · simp only [Finsupp.erase_ne hj, Finsupp.add_apply, Finsupp.single_eq_of_ne hj,
                add_zero]
          rw [ite_eq_left rfl, he, Finsupp.add_apply, Finsupp.single_eq_same, pow_succ]
          ac_rfl
        · rw [ite_eq_right hku, w354_15_erase_add _ _ _ hku, Finsupp.add_apply,
            Finsupp.single_eq_of_ne (Ne.symm hku), add_zero, MvPolynomial.monomial_add_single, pow_one]
          ac_rfl
      rw [← mul_smul, hfactor]
  intro a
  induction a using MvPolynomial.induction_on with
  | C c =>
    intro p
    simp only [MvPolynomial.rename_C]
    rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, algebraMap_smul]
  | add a b ha hb =>
    intro p
    rw [map_add, add_mul, map_add, ha, hb, map_add, add_smul]
  | mul_X a k ha =>
    intro p
    simp only [map_mul, mul_assoc, ha, MvPolynomial.rename_X, mul_smul]
    by_cases hk : k = t
    · subst k
      simp only [true_or, ite_true, hX u htu.symm]
    · by_cases hu : k = u
      · subst k
        simp only [ite_eq_right htu.symm, or_true, hX u htu.symm]
      · simp only [ite_eq_right hk, ite_eq_right hu, ite_eq_right (not_or.mpr ⟨hk, hu⟩), hX k hk]

end

section
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
    (U : FramedPresentation g)
    (l : ParameterLift U.toPolynomialPresentation U.toPolynomialPresentation (AlgHom.id S R))
    (i j : Fin U.vars) (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) (m ℓ N : ℕ+)
local notation "A" => P[U.vars]
local notation "H" => AdicCompletion U.ordinaryIdeal A
local notation "Q" => ((Fin U.data.arity → ℕ) →₀ A) ⧸ U.data.weightedLevel m ℓ N
local notation "D" => U.transpositionHomotopy l i j hne hs

private def w354_15_wedgeCoeff (a b : ℕ) (v : Fin a → Fin U.vars) (J : Fin b ↪o Fin U.vars) :
    H →ₗ[S] Q :=
  (weightedProjection U.data U.regular m ℓ N).restrictScalars S ∘ₗ
    LinearMap.proj J ∘ₗ ((D).hom a b).hom ∘ₗ
      LinearMap.pi (fun K : Fin a ↪o Fin U.vars ↦
        (Matrix.of fun s t : Fin a ↦ if K s = v t then (1 : S) else 0).det • LinearMap.id)

private theorem w354_15_wedgeCoeff_apply (a b : ℕ) (v : Fin a → Fin U.vars)
    (J : Fin b ↪o Fin U.vars) (z : H) :
    w354_15_wedgeCoeff U l i j hne hs m ℓ N a b v J z =
      weightedProjection U.data U.regular m ℓ N (((D).hom a b) (wedgeForm v z) J) := by rfl

/-- The projected exterior coefficient vanishes on a finite ordinary neighbourhood. -/
private theorem w354_15_wedgeCoeff_cont (a b : ℕ) (v : Fin a → Fin U.vars)
    (J : Fin b ↪o Fin U.vars) :
    ∃ k, ∀ z : H, z.val k = 0 → w354_15_wedgeCoeff U l i j hne hs m ℓ N a b v J z = 0 := by
  obtain ⟨n, hn⟩ := (weightedProjection_spec U.data U.regular m ℓ N).2
  obtain ⟨k, hk⟩ := (U.transpositionHomotopy_spec l i j hne hs).2 a b n
  refine ⟨k, fun z hz ↦ ?_⟩
  rw [w354_15_wedgeCoeff_apply]
  apply hn
  refine hk _ (fun K ↦ ?_) J
  rw [wedgeForm_apply, AdicCompletion.val_smul_apply, hz, smul_zero]

private theorem w354_15_polynomial_vanish (L : H →ₗ[S] Q) (k : ℕ)
    (hk : ∀ z : H, z.val k = 0 → L z = 0) :
    ∀ p ∈ U.ordinaryIdeal ^ k, (L ∘ₗ (Algebra.linearMap A H).restrictScalars S) p = 0 := by
  intro p hp
  apply hk
  rw [LinearMap.restrictScalars_apply, Algebra.linearMap_apply, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.of_apply, Submodule.mkQ_apply]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  simpa only [smul_eq_mul, mul_one] using
    (Submodule.smul_mem_smul hp (Submodule.mem_top : (1 : A) ∈ (⊤ : Submodule A A)))

private theorem w354_15_order_monomials
    (heq : U.data.ε (MvPolynomial.X i) = U.data.ε (MvPolynomial.X j))
    (t u : Fin U.vars) (htu : t ≠ u)
    (ht : t = i ∨ t = j) (hu : u = i ∨ u = j)
    (L : A →ₗ[S] Q) (k : ℕ) (hk : ∀ p ∈ U.ordinaryIdeal ^ k, L p = 0)
    (w : ℕ → Q) (hw : ∀ μ : Fin U.vars →₀ ℕ, L (MvPolynomial.monomial μ 1) =
      ((MvPolynomial.monomial ((μ.erase t).erase u) 1 : A) * MvPolynomial.X i ^ μ u) • w (μ t)) :
    ∃ s, L.IsDifferentialOperatorOfOrderLE A s := by
  have hε (v : Fin U.vars) (hv : v = i ∨ v = j) :
      U.data.ε (MvPolynomial.X v) = U.data.ε (MvPolynomial.X i) := by
    rcases hv with rfl | rfl
    · rfl
    · exact heq.symm
  let ρ := MvPolynomial.rename (R := S) (fun v ↦ if v = t then u else v)
  let α := MvPolynomial.rename (R := S) (fun v ↦ if v = t ∨ v = u then i else v)
  have hρ : U.data.ε.comp ρ = U.data.ε := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [ρ, AlgHom.comp_apply, MvPolynomial.rename_X]
    split_ifs with hv
    · exact (hε u hu).trans (hε v (hv ▸ ht)).symm
    · rfl
  have hα : U.data.ε.comp α = U.data.ε := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [α, AlgHom.comp_apply, MvPolynomial.rename_X]
    split_ifs with hv
    · exact (hε v (hv.elim (fun h ↦ h ▸ ht) (fun h ↦ h ▸ hu))).symm
    · rfl
  obtain ⟨b, hb⟩ := wn_main U.data m ℓ N
  have hb' : ∀ a ∈ U.ordinaryIdeal ^ (b : ℕ), ∀ z : Q, a • z = 0 := by
    intro a ha z
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hb (Submodule.smul_mem_smul ha trivial))
  refine ⟨k + b, w354_15_order_of_substitutions U.ordinaryIdeal ρ α ?_ ?_ L
    (w354_15_semilinear L t u i htu w hw) k b hk hb'⟩
  · intro a
    refine Ideal.mem_sup_right ?_
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr (AlgHom.congr_fun hρ a).symm
  · intro a
    refine Ideal.mem_sup_right ?_
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr (AlgHom.congr_fun hα a)


private theorem w354_15_bound_add {f g : A →ₗ[S] Q}
    (hf : ∃ s, f.IsDifferentialOperatorOfOrderLE A s)
    (hg : ∃ s, g.IsDifferentialOperatorOfOrderLE A s) :
    ∃ s, (f + g).IsDifferentialOperatorOfOrderLE A s := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  have hmono (L : A →ₗ[S] Q) (a b : ℕ) (hab : a ≤ b)
      (ha : L.IsDifferentialOperatorOfOrderLE A a) : L.IsDifferentialOperatorOfOrderLE A b :=
    Nat.le_induction ha (fun _ _ h ↦ LinearMap.isDifferentialOperatorOfOrderLE_succ h) b hab
  exact ⟨max s t, LinearMap.isDifferentialOperatorOfOrderLE_add
    (hmono f s _ (le_max_left _ _) hs) (hmono g t _ (le_max_right _ _) ht)⟩

local notation "Cw" => w354_15_wedgeCoeff U l i j hne hs m ℓ N
local notation "ι" => LinearMap.restrictScalars S (Algebra.linearMap A H)
local notation "π" => weightedProjection U.data U.regular m ℓ N
local notation "V" => U.dividedDifference i j hne (U.aug_eq_of_swap l hs)

private theorem w354_15_single_order (r : ℕ) (v : Fin r → Fin U.vars)
    (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (J : Fin r ↪o Fin U.vars) :
    (∃ s, (Cw (r+1) r (Fin.cons i v) J ∘ₗ ι).IsDifferentialOperatorOfOrderLE A s) ∧
    (∃ s, (Cw (r+1) r (Fin.cons j v) J ∘ₗ ι).IsDifferentialOperatorOfOrderLE A s) := by
  let c := (Matrix.of fun s t : Fin r ↦ if J s = v t then (1 : S) else 0).det
  have heq := U.aug_eq_of_swap l hs
  constructor
  · obtain ⟨k, hk⟩ := w354_15_wedgeCoeff_cont U l i j hne hs m ℓ N _ _ (Fin.cons i v) J
    refine w354_15_order_monomials U i j m ℓ N heq i j hne (Or.inl rfl) (Or.inr rfl)
      _ k (w354_15_polynomial_vanish U m ℓ N _ k hk) (fun n ↦ c • π (V n)) ?_
    intro μ
    have h := ((U.transpositionHomotopy_spec l i j hne hs).1 μ r).2 v hv |>.1
    rw [LinearMap.comp_apply, w354_15_wedgeCoeff_apply, LinearMap.restrictScalars_apply,
      Algebra.linearMap_apply, h,
      wedgeForm_apply]
    simp only [map_smul, LinearMap.map_smul_of_tower]
    exact smul_comm c _ _
  · obtain ⟨k, hk⟩ := w354_15_wedgeCoeff_cont U l i j hne hs m ℓ N _ _ (Fin.cons j v) J
    refine w354_15_order_monomials U i j m ℓ N heq j i hne.symm (Or.inr rfl) (Or.inl rfl)
      _ k (w354_15_polynomial_vanish U m ℓ N _ k hk) (fun n ↦ -(c • π (V n))) ?_
    intro μ
    have h := ((U.transpositionHomotopy_spec l i j hne hs).1 μ r).2 v hv |>.2.1
    rw [LinearMap.comp_apply, w354_15_wedgeCoeff_apply, LinearMap.restrictScalars_apply,
      Algebra.linearMap_apply, h,
      Pi.neg_apply, map_neg, wedgeForm_apply, w354_15_erase_comm μ j i]
    simp only [map_smul, LinearMap.map_smul_of_tower, smul_neg]
    exact congrArg Neg.neg (smul_comm c _ _)

/-- Subtract the first integral, using the one-differential form to retain continuity. -/
private theorem w354_15_pair_order (r : ℕ) (v : Fin r → Fin U.vars)
    (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (J : Fin (r+1) ↪o Fin U.vars) :
    ∃ s, (Cw (r+2) (r+1) (Fin.cons i (Fin.cons j v)) J ∘ₗ ι).IsDifferentialOperatorOfOrderLE A s := by
  let J₀ : Fin 0 ↪o Fin U.vars :=
    { toFun := Fin.elim0, inj' := fun a ↦ a.elim0, map_rel_iff' := fun {a} ↦ a.elim0 }
  let v₀ : Fin 0 → Fin U.vars := Fin.elim0
  have hv₀ : ∀ s, v₀ s ≠ i ∧ v₀ s ≠ j := fun s ↦ s.elim0
  let c := (Matrix.of fun s t : Fin (r+1) ↦
    if J s = (Fin.cons i v : Fin (r+1) → Fin U.vars) t then (1 : S) else 0).det
  let L₁ := c • (Cw 1 0 (Fin.cons i v₀) J₀ ∘ₗ ι)
  let L := Cw (r+2) (r+1) (Fin.cons i (Fin.cons j v)) J ∘ₗ ι
  let L₂ := L - L₁
  have h₁ := (w354_15_single_order U l i j hne hs m ℓ N 0 v₀ hv₀ J₀).1
  have ho₁ : ∃ s, L₁.IsDifferentialOperatorOfOrderLE A s := by
    obtain ⟨s, h⟩ := h₁
    refine ⟨s, ?_⟩
    have he : L₁ = (algebraMap S A c • (LinearMap.id : Q →ₗ[A] Q)).restrictScalars S ∘ₗ
        (Cw (0+1) 0 (Fin.cons i v₀) J₀ ∘ₗ ι) := by
      apply LinearMap.ext fun p ↦ ?_
      simp only [L₁, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
        LinearMap.id_apply, algebraMap_smul]
    rw [he]
    exact LinearMap.isDifferentialOperatorOfOrderLE_postcomp _ h
  obtain ⟨k₁, hk₁⟩ := w354_15_wedgeCoeff_cont U l i j hne hs m ℓ N 1 0 (Fin.cons i v₀) J₀
  obtain ⟨k, hk⟩ := w354_15_wedgeCoeff_cont U l i j hne hs m ℓ N _ _ (Fin.cons i (Fin.cons j v)) J
  have hkill : ∀ p ∈ U.ordinaryIdeal ^ max k k₁, L₂ p = 0 := by
    intro p hp
    rw [LinearMap.sub_apply, LinearMap.smul_apply,
      w354_15_polynomial_vanish U m ℓ N _ k hk p (Ideal.pow_le_pow_right (le_max_left _ _) hp),
      w354_15_polynomial_vanish U m ℓ N _ k₁ hk₁ p (Ideal.pow_le_pow_right (le_max_right _ _) hp),
      smul_zero, sub_zero]
  have heq := U.aug_eq_of_swap l hs
  have ho₂ : ∃ s, L₂.IsDifferentialOperatorOfOrderLE A s := by
    refine w354_15_order_monomials U i j m ℓ N heq j i hne.symm (Or.inr rfl) (Or.inl rfl)
      _ _ hkill (fun n ↦ c • π (V n + (MvPolynomial.C ADII.h * MvPolynomial.X i) • U.partialOp i (V n))) ?_
    intro μ
    have h := ((U.transpositionHomotopy_spec l i j hne hs).1 μ r).2 v hv |>.2.2
    have h₀ := ((U.transpositionHomotopy_spec l i j hne hs).1 μ 0).2 v₀ hv₀ |>.1
    simp only [L₂, L, L₁, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      w354_15_wedgeCoeff_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
      h, h₀, wedgeForm_apply, Matrix.det_isEmpty, one_smul, map_smul,
      LinearMap.map_smul_of_tower, map_add, w354_15_erase_comm μ j i]
    exact w354_15_pair_scalar c (MvPolynomial.monomial ((μ.erase i).erase j) 1)
      (MvPolynomial.X i ^ μ j) (MvPolynomial.X i ^ μ i) (π (V (μ i))) _
  simpa only [L₂, sub_add_cancel] using w354_15_bound_add U m ℓ N ho₂ ho₁


private theorem w354_15_perm_order (a b : ℕ) (v : Fin a → Fin U.vars) (J : Fin b ↪o Fin U.vars)
    (σ : Equiv.Perm (Fin a))
    (hv : ∃ s, (Cw a b v J ∘ₗ ι).IsDifferentialOperatorOfOrderLE A s) :
    ∃ s, (Cw a b (v ∘ σ) J ∘ₗ ι).IsDifferentialOperatorOfOrderLE A s := by
  let c : S := Equiv.Perm.sign σ
  have he : Cw a b (v ∘ σ) J ∘ₗ ι =
      (algebraMap S A c • (LinearMap.id : Q →ₗ[A] Q)).restrictScalars S ∘ₗ (Cw a b v J ∘ₗ ι) := by
    apply LinearMap.ext fun p ↦ ?_
    have hw (z : H) : wedgeForm (v ∘ σ) z = c • wedgeForm v z := by
      funext K
      rw [wedgeForm_apply, Pi.smul_apply, wedgeForm_apply, ← mul_smul]
      congr 1
      exact Matrix.det_permute' σ
        (Matrix.of fun s t : Fin a ↦ if K s = v t then (1 : S) else 0)
    simp only [LinearMap.comp_apply, w354_15_wedgeCoeff_apply, hw,
      LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]
    have heval := (((D).hom a b).hom).map_smul c (wedgeForm v (ι p))
    exact (congrArg (fun x : U.complex.X b ↦ π (x J)) heval).trans
      ((LinearMap.restrictScalars S π).map_smul c _)
  obtain ⟨s, hs'⟩ := hv
  rw [he]
  exact ⟨s, LinearMap.isDifferentialOperatorOfOrderLE_postcomp _ hs'⟩

private theorem w354_15_move_front {r n : ℕ} (v : Fin (r+1) → Fin n) (t : Fin n)
    (hv : Function.Injective v) (ht : ∃ p, v p = t) :
    ∃ (σ : Equiv.Perm (Fin (r+1))) (w : Fin r → Fin n),
      v ∘ σ = Fin.cons t w ∧ Function.Injective w ∧ ∀ s, w s ≠ t := by
  obtain ⟨p, hp⟩ := ht
  let σ := Equiv.swap 0 p
  have h0 : (v ∘ σ) 0 = t := by rw [Function.comp_apply, Equiv.swap_apply_left, hp]
  have hinj := hv.comp σ.injective
  refine ⟨σ, Fin.tail (v ∘ σ), ?_, hinj.comp (Fin.succ_injective r), fun s h ↦ ?_⟩
  · rw [← h0, Fin.cons_self_tail]
  · exact Fin.succ_ne_zero s (hinj (h.trans h0.symm))

private theorem w354_15_zero_order (r : ℕ) (v : Fin (r+1) → Fin U.vars)
    (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (J : Fin r ↪o Fin U.vars) :
    ∃ s, (Cw (r+1) r v J ∘ₗ ι).IsDifferentialOperatorOfOrderLE A s := by
  let L := Cw (r+1) r v J ∘ₗ ι
  have he : L = 0 := by
    apply LinearMap.ext fun p ↦ ?_
    rw [LinearMap.zero_apply]
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, add_zero]
    | monomial μ c =>
      have hc : MvPolynomial.monomial μ c = c • MvPolynomial.monomial μ 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have h := ((U.transpositionHomotopy_spec l i j hne hs).1 μ r).1 v hv
      rw [hc, map_smul, LinearMap.comp_apply, w354_15_wedgeCoeff_apply,
        LinearMap.restrictScalars_apply, Algebra.linearMap_apply, h]
      rw [show (0 : U.complex.X r) J = (0 : U.data.completedModule) from rfl, map_zero, smul_zero]
  refine ⟨0, ?_⟩
  have hz : L.IsDifferentialOperatorOfOrderLE A 0 := by
    rw [he]
    exact LinearMap.zero_isDifferentialOperatorOfOrderLE 0
  exact hz

/-- An injective exterior list reduces by permutation to the four printed cases. -/
private theorem w354_15_wedge_cases {n b : ℕ} (i j : Fin n)
    (property : (Fin (b+1) → Fin n) → Prop)
    (perm : ∀ v (σ : Equiv.Perm (Fin (b+1))), property (v ∘ σ) → property v)
    (neither : ∀ v, (∀ s, v s ≠ i ∧ v s ≠ j) → property v)
    (left : ∀ v, (∀ s, v s ≠ i ∧ v s ≠ j) → property (Fin.cons i v))
    (right : ∀ v, (∀ s, v s ≠ i ∧ v s ≠ j) → property (Fin.cons j v))
    (both : ∀ (r : ℕ) (h : b = r+1) (v : Fin r → Fin n),
      (∀ s, v s ≠ i ∧ v s ≠ j) → property (h.symm ▸ Fin.cons i (Fin.cons j v)))
    (v : Fin (b+1) → Fin n) (hv : Function.Injective v) : property v := by
  by_cases hi : ∃ p, v p = i
  · obtain ⟨σ, w, hw, hwinj, hwi⟩ := w354_15_move_front v i hv hi
    apply perm v σ
    rw [hw]
    by_cases hj : ∃ p, w p = j
    · cases b with
      | zero => exact False.elim ((hj.choose : Fin 0).elim0)
      | succ r =>
        obtain ⟨τ, u, hu, _, huj⟩ := w354_15_move_front w j hwinj hj
        let τ' := Equiv.Perm.decomposeFin.symm (0, τ)
        apply perm _ τ'
        have ht : Fin.cons i w ∘ τ' = Fin.cons i (Fin.cons j u) := by
          funext k
          refine Fin.cases ?_ (fun s ↦ ?_) k
          · simp only [Function.comp_apply, τ', Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cons_zero]
          · simp only [Function.comp_apply, τ', Equiv.Perm.decomposeFin_symm_apply_succ,
              Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
            exact congrFun hu s
        rw [ht]
        exact both r rfl u (fun s ↦ ⟨fun h ↦ hwi (τ s.succ) ((congrFun hu s.succ).trans h), huj s⟩)
    · exact left w (fun s ↦ ⟨hwi s, fun h ↦ hj ⟨s, h⟩⟩)
  · by_cases hj : ∃ p, v p = j
    · obtain ⟨σ, w, hw, _, hwj⟩ := w354_15_move_front v j hv hj
      apply perm v σ
      rw [hw]
      exact right w (fun s ↦ ⟨fun h ↦ hi ⟨σ s.succ, (congrFun hw s.succ).trans h⟩, hwj s⟩)
    · exact neither v (fun s ↦ ⟨fun h ↦ hi ⟨s, h⟩, fun h ↦ hj ⟨s, h⟩⟩)

private theorem w354_15_wedge_order (a b : ℕ) (v : Fin a → Fin U.vars)
    (hv : Function.Injective v) (J : Fin b ↪o Fin U.vars) :
    ∃ s, (Cw a b v J ∘ₗ ι).IsDifferentialOperatorOfOrderLE A s := by
  by_cases hab : b+1 = a
  · subst a
    refine w354_15_wedge_cases i j
      (fun v ↦ ∃ s, (Cw (b+1) b v J ∘ₗ ι).IsDifferentialOperatorOfOrderLE A s)
      ?_ (fun v hv ↦ w354_15_zero_order U l i j hne hs m ℓ N b v hv J)
      (fun v hv ↦ (w354_15_single_order U l i j hne hs m ℓ N b v hv J).1)
      (fun v hv ↦ (w354_15_single_order U l i j hne hs m ℓ N b v hv J).2) ?_ v hv
    · intro w σ hw
      simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
        w354_15_perm_order U l i j hne hs m ℓ N (b+1) b (w ∘ σ) J σ.symm hw
    · intro r hr w hw
      subst b
      exact w354_15_pair_order U l i j hne hs m ℓ N r w hw J
  · have hz : (D).hom a b = 0 := (D).zero a b hab
    have he : Cw a b v J ∘ₗ ι = 0 := by
      apply LinearMap.ext fun z ↦ ?_
      rw [LinearMap.comp_apply, w354_15_wedgeCoeff_apply, LinearMap.zero_apply]
      exact (congrArg (fun f : U.ordinaryComplex.X a ⟶ U.complex.X b ↦
        π (f (wedgeForm v (ι z)) J)) hz).trans (map_zero π)
    rw [he]
    exact ⟨0, LinearMap.zero_isDifferentialOperatorOfOrderLE 0⟩

/-- Factor the polynomial order bound through a quotient of the entire completion. -/
private theorem w354_15_main (a b : ℕ) (I : Fin a ↪o Fin U.vars)
    (J : Fin b ↪o Fin U.vars) :
    ∃ (k s : ℕ) (F : (A ⧸ U.ordinaryIdeal ^ k) →ₗ[S] Q),
      F.IsDifferentialOperatorOfOrderLE A s ∧
      ∀ z : H, F (AdicCompletion.evalₐ U.ordinaryIdeal k z) =
        π ((D).hom a b (fun K ↦ if K = I then z else 0) J) := by
  obtain ⟨k, hk⟩ := w354_15_wedgeCoeff_cont U l i j hne hs m ℓ N a b I J
  obtain ⟨F, hF⟩ := w354_15_factor (Cw a b I J) hk
  obtain ⟨s, hs'⟩ := w354_15_wedge_order U l i j hne hs m ℓ N a b I I.injective J
  let p := Algebra.linearMap A (A ⧸ U.ordinaryIdeal ^ k)
  have hp : Function.Surjective p := Ideal.Quotient.mk_surjective
  have hcomp : F ∘ₗ p.restrictScalars S = Cw a b I J ∘ₗ ι := by
    apply LinearMap.ext fun x ↦ ?_
    exact (congrArg F (AdicCompletion.evalₐ_of U.ordinaryIdeal k x).symm).trans (hF _)
  refine ⟨k, s, F, w354_15_order_descend p hp F s (hcomp.symm ▸ hs'), fun z ↦ ?_⟩
  rw [hF, w354_15_wedgeCoeff_apply, wedgeForm_orderEmb]

end

end HomotopyOrderHelpers

/-- Paper: Complete Lemma A.3.6.4, p. 502. For a transposition of two parameters with the same
augmentation, every exterior matrix coefficient of the homotopy `D` of Proposition A.3.4.14
(`FramedPresentation.transpositionHomotopy`), with values in `Q = H_{m,ℓ,N}`, is an ordinary differential
operator of finite order over `S`, defined on a finite quotient `A/𝔟^k` of its source. The value is
computed on the whole ordinary completion, not only on polynomials.
Deviation: the condition `m ≤ N` of Definition A.3.3.4 is not needed. -/
theorem homotopy_finite_order {d : ℕ} {g : Chart S R d} (U : FramedPresentation g)
    (l : ParameterLift U.toPolynomialPresentation U.toPolynomialPresentation (AlgHom.id S R))
    (i j : Fin U.vars) (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) (m ℓ N : ℕ+)
    (a b : ℕ) (I : Fin a ↪o Fin U.vars) (J : Fin b ↪o Fin U.vars) :
    let A := P[U.vars]
    ∃ (k s : ℕ) (F : (A ⧸ U.ordinaryIdeal ^ k) →ₗ[S]
        (((Fin U.data.arity → ℕ) →₀ A) ⧸ U.data.weightedLevel m ℓ N)),
      F.IsDifferentialOperatorOfOrderLE A s ∧ ∀ z : AdicCompletion U.ordinaryIdeal A,
        F (AdicCompletion.evalₐ U.ordinaryIdeal k z) =
          weightedProjection U.data U.regular m ℓ N
            ((U.transpositionHomotopy l i j hne hs).hom a b (fun K ↦ if K = I then z else 0) J) := by
  exact w354_15_main U l i j hne hs m ℓ N a b I J

section FiniteWitnessHelpers

/-- A tensor product `B ⊗[R] R` is nontrivial when `B` is, for any `R`-module structure on `B`
(the structure is an implicit argument so that it is found by unification). -/
private theorem nontrivial_tensor_rid {R B : Type*} [CommRing R] [AddCommGroup B]
    {_ : Module R B} [Nontrivial B] : Nontrivial (B ⊗[R] R) :=
  (TensorProduct.rid R B).toEquiv.nontrivial

end FiniteWitnessHelpers

/-- Paper: Complete Definitions A.3.6.1 and A.3.6.5, pp. 500, 502. At order zero for the identity
étale algebra, both tensor constructions are nontrivial and the identity has order zero. -/
theorem finite_witness :
    let D := CommAlgCat.of S S
    let M := ModuleCat.of S S
    Nontrivial (principalParts S 0 S) ∧ Nontrivial (finiteSections D M) ∧
      (LinearMap.id : S →ₗ[S] S).IsDifferentialOperatorOfOrderLE S 0 ∧
      Algebra.Etale S S := by
  refine ⟨?_, ?_, fun _ _ => rfl, inferInstance⟩
  · unfold principalParts
    dsimp only
    have : Nontrivial (S ⊗[S] S ⧸
        RingHom.ker (Algebra.TensorProduct.lmul' S : S ⊗[S] S →ₐ[S] S).toRingHom ^ (0 + 1)) := by
      rw [zero_add, pow_one]
      exact Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    exact nontrivial_tensor_rid
  · unfold finiteSections
    exact (TensorProduct.lid S S).toEquiv.nontrivial

end Masullo.ADI.EtaleSite
