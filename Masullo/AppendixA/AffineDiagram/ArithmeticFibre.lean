module

public import Masullo.AppendixA.AffineDiagram.OrdinaryDeRham
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Masullo.AppendixA.AffineDiagram.ArithmeticFibre_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, pp. 46–48: Lemma 4.2.8, Definition 4.2.9 and Lemma 4.2.10.

The ordinary evaluation `e_{p,m,σ} : J_{p,m}(P_σ, I_σ) → D_{p,m}(R)[1/p]` of the primewise graph
complex, the arithmetic fiber
`F_m(σ) = fib((D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ) → W_m(R))` of a string, and its strict functoriality
on the category of strings. Its identification with `L_m(R, g) = q-Ω^•_{R,g}/hᵐ` at the last
object (Lemma 4.2.11), the compatibility of Lemmas 4.2.8 and 4.2.10 with reduction in `m`, and
the transition maps `F_{m+1} → F_m` are in `Sec4l`.

Mapping fibers are modeled by Mathlib's mapping cocones `CochainComplex.mappingCocone φ`, which are
by definition the shifted mapping cones `cone(φ)[−1]` of `ℤ`-indexed complexes, as in the printed
proof of Lemma 4.2.10; `ℕ`-indexed complexes are extended by zero.

Deviation (whole file): the printed Lemma 4.2.10 also produces a functor of `∞`-categories
`N𝒟 → N Ch(S_m) → D_∞(S_m)`. The derived `∞`-category is not available, so we record the strict
functor `𝒟 → Ch(S_m)` (which carries all the coherence data) and its composite with the
localization `Ch(S_m) → D(S_m)` to the derived (homotopy) category. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Lemma 4.2.8: ordinary evaluation at a prime -/

section Evaluation

open scoped Classical

variable (Ch : Choices) (p : Nat.Primes) (m : ℕ)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete Lemma A.4.2.9, p. 514. The primewise graph complex `E_{p,m}(σ) = J_{p,m}(P_σ, I_σ)` of
(4.2.12). -/
@[expose] def primeComplex (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    CochainComplex (ModuleCat.{0} S) ℕ :=
  hPrecComplex p (idealAt Ch p σ hσ) m

/-- Paper: Complete Lemma A.4.2.9, p. 514. The polynomial form `b · dx_J` of the graph in `J_{p,m}(P_σ, I_σ)`,
for `b ∈ P_σ` over `S` and an increasing list `J` of variables of `P_σ`. -/
@[expose] def polyForm (σ : Str) (hσ : SpecialNonempty (last.obj σ)) {r : ℕ}
    (b : P[vars Ch σ hσ]) (J : Fin r ↪o Fin (vars Ch σ hσ)) : (primeComplex Ch p m σ hσ).X r :=
  (fun K ↦ if K = J then
    (rectSystem p (envelopeAlg p (idealAt Ch p σ hσ)) m).of
      (algebraMap Pₚ[vars Ch σ hσ] (envelopeAlg p (idealAt Ch p σ hσ)) (toSp p _ b)) else 0 :
    (Fin r ↪o Fin (vars Ch σ hσ)) → envelopeHPrec p (idealAt Ch p σ hσ) m)

/-- Paper: Complete Lemma A.4.2.9, p. 514. Ordinary evaluation of a coefficient on the wedge `dx_J` under
the graph augmentation `P_σ → R = t(σ)` at precision `hᵐ`:
`c ↦ ε_σ(c) · dε_σ(x_{J₁}) ∧ ⋯ ∧ dε_σ(x_{J_r})`. -/
@[expose] def evalForm (σ : Str) (hσ : SpecialNonempty (last.obj σ)) {r : ℕ}
    (J : Fin r ↪o Fin (vars Ch σ hσ)) :
    Rm P[vars Ch σ hσ] m →ₗ[ℤ] ((dFunctor m).obj (last.obj σ)).X r :=
  AddMonoidHom.toIntLinearMap
    (((LinearMap.toSpanSingleton (Rm (last.obj σ).ring m)
        (⋀[Rm (last.obj σ).ring m]^r (Ω[Rm (last.obj σ).ring m⁄Sm m]))
        (exteriorPower.ιMulti (Rm (last.obj σ).ring m) r fun k ↦
          KaehlerDifferential.D (Sm m) (Rm (last.obj σ).ring m)
            (rmMap (aug Ch σ hσ) m (rmMk _ m (MvPolynomial.X (J k)))))).toAddMonoidHom.comp
      (rmMap (aug Ch σ hσ) m).toRingHom.toAddMonoidHom :
      Rm P[vars Ch σ hσ] m →+ ((dFunctor m).obj (last.obj σ)).X r))

/-- Paper: Complete Lemma A.4.2.9, p. 514. The `p`-adic topology on the target: `x ↦ x` modulo `pⁿ`
vanishes. Used to state continuity of the integral part of `e_{p,m,σ}`. -/
@[expose] def IsContinuousEval (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (e : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ))) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, ∀ (r : ℕ) (x : (primeComplex Ch p m σ hσ).X r),
    (∀ J, hPrecToRect p (idealAt Ch p σ hσ) m a (x J) = 0) →
      (e.f r x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)})
        (⋀[Rm (last.obj σ).ring m]^r (Ω[Rm (last.obj σ).ring m⁄Sm m]))).val n = 0

end Evaluation

section Sec4kIntegralForms

/-- Reduction modulo `hᵐ` is base change from `S` to `S_m`. -/
private theorem sec4k_rm_pushout (A : Type) [CommRing A] [Algebra S A] (m : ℕ)
    [Algebra A (Rm A m)] [IsScalarTower S A (Rm A m)] [IsScalarTower S (Sm m) (Rm A m)]
    (hA : algebraMap A (Rm A m) = (rmMk A m).toRingHom) :
    Algebra.IsPushout S (Sm m) A (Rm A m) := by
  let I : Ideal S := Ideal.span {h ^ m}
  let J : Ideal A := hIdeal A ^ m
  have hJ : (I • (⊤ : Submodule S A)) = J.restrictScalars S := by
    rw [Ideal.smul_top_eq_map]
    congr 1
    simp only [I, J, hIdeal, Ideal.map_span, Set.image_singleton, map_pow,
      Ideal.span_singleton_pow]
  let e : Sm m ⊗[S] A ≃ₗ[S] Rm A m :=
    (TensorProduct.quotTensorEquivQuotSMul A I).trans
      ((Submodule.quotEquivOfEq _ _ hJ).trans (Submodule.Quotient.restrictScalarsEquiv S J))
  refine ⟨IsBaseChange.of_equiv
    (e.extendScalarsOfSurjective («S» := Sm m) (algebraMap_Sm_surjective m)) (fun x ↦ ?_)⟩
  change e (1 ⊗ₜ x) = algebraMap A (Rm A m) x
  rw [hA]
  change (Submodule.Quotient.restrictScalarsEquiv S J)
    (Submodule.quotEquivOfEq _ _ hJ
      (TensorProduct.quotTensorEquivQuotSMul A I ((1 : S ⧸ I) ⊗ₜ x))) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk,
    Submodule.Quotient.restrictScalarsEquiv_mk]
  rfl

/-- The exterior powers of differentials at precision `hᵐ` are torsion-free over `ℤ`. -/
private theorem sec4k_forms_torsionFree (A : AffObj) (m r : ℕ) :
    Module.IsTorsionFree ℤ (⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m])) := by
  obtain ⟨d, ⟨g⟩⟩ := A.admits
  let P := MvPolynomial (Fin d) S
  let B := Rm A.ring m
  let : Algebra P A.ring := g.map.toRingHom.toAlgebra
  let : IsScalarTower S P A.ring := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P A.ring := g.etale.toAlgebra
  let : Algebra A.ring B := (rmMk A.ring m).toRingHom.toAlgebra
  let : IsScalarTower S A.ring B := IsScalarTower.of_algHom (rmMk A.ring m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) A.ring B := sec4k_rm_pushout A.ring m rfl
  let : Algebra.Smooth S A.ring := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) A.ring B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  have : Module.Flat ℤ B := Module.Flat.trans ℤ (Sm m) B
  let b := ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange A.ring).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P A.ring)
  let b' := (b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquiv S (Sm m) A.ring B)
  have : Module.Free B (⋀[B]^r (Ω[B⁄Sm m])) := Module.Free.of_basis (b'.exteriorPower r)
  have : Module.Flat ℤ (⋀[B]^r (Ω[B⁄Sm m])) := Module.Flat.trans ℤ B _
  infer_instance

end Sec4kIntegralForms

section Sec4kCompletion

open Submodule

private theorem sec4k_completion_prime_eq_zero {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) (q : ℕ) (hq : q.Prime)
    (x : AdicCompletion (Ideal.span {(p.val : R)}) M) (hx : q • x = 0) : x = 0 := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hmem (n : ℕ) (x : M) : x ∈ (I ^ n • ⊤ : Submodule R M) ↔
      ∃ y : M, p.val ^ n • y = x := by
    simp only [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  apply AdicCompletion.ext
  intro n
  have he (k : ℕ) : q • AdicCompletion.eval I M k x = 0 := by rw [← map_nsmul, hx, map_zero]
  by_cases hqp : q = p.val
  · -- A residue killed by p at precision n + 1 vanishes at precision n.
    subst q
    obtain ⟨y, hy⟩ := (I ^ (n + 1) • (⊤ : Submodule R M)).mkQ_surjective
      (AdicCompletion.eval I M (n + 1) x)
    have hy' : p.val • y ∈ (I ^ (n + 1) • ⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul, hy]
      exact he _
    obtain ⟨z, hz⟩ := (hmem (n + 1) _).1 hy'
    have hz' : p.val ^ n • z = y := by
      have : HasUniqueDiv M := HasUniqueDiv.of_isTorsionFree ℤ M
      apply nsmul_right_injective p.prop.ne_zero
      simpa only [pow_succ', mul_smul] using hz
    have hy0 : (I ^ n • (⊤ : Submodule R M)).mkQ y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨z, hz'⟩)
    have htransition := congrArg (AdicCompletion.transitionMap I M (Nat.le_succ n)) hy
    simp only [AdicCompletion.eval_apply, AdicCompletion.transitionMap_comp_eval_apply] at htransition
    exact htransition.symm.trans hy0
  · -- A prime distinct from p is invertible on each residue module by Bézout.
    have hc : q.Coprime (p.val ^ n) :=
      p.prop.coprime_pow_of_not_dvd (fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq p.prop hq).1 hd).symm)
    obtain ⟨y, hy⟩ := (I ^ n • (⊤ : Submodule R M)).mkQ_surjective (AdicCompletion.eval I M n x)
    have hp0 : p.val ^ n • AdicCompletion.eval I M n x = 0 := by
      rw [← hy, ← map_nsmul]
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨y, rfl⟩)
    have hb := Nat.gcd_eq_gcd_ab q (p.val ^ n)
    rw [hc.gcd_eq_one, Nat.cast_one] at hb
    have hv := congrArg (fun a : ℤ ↦ a • AdicCompletion.eval I M n x) hb
    rw [one_smul, add_smul, mul_comm (q : ℤ), mul_smul, mul_comm ((p.val ^ n : ℕ) : ℤ),
      mul_smul, natCast_zsmul, natCast_zsmul, he, hp0, smul_zero, smul_zero, add_zero] at hv
    exact hv

/-- Completion at a prime preserves integer torsion-freeness. -/
private theorem sec4k_completion_torsionFree {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) :
    Module.IsTorsionFree ℤ (AdicCompletion (Ideal.span {(p.val : R)}) M) := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hnat (q : ℕ) : q ≠ 0 → Function.Injective (q • · : AdicCompletion I M → AdicCompletion I M) := by
    induction q using Nat.recOnMul with
    | zero => exact fun hn ↦ (hn rfl).elim
    | one =>
        intro _ x y hxy
        simpa only [one_nsmul] using hxy
    | prime q hq =>
        exact fun _ ↦ IsSMulRegular.of_right_eq_zero_of_smul (sec4k_completion_prime_eq_zero p q hq)
    | mul a b ha hb =>
        intro hab x y hxy
        apply hb (right_ne_zero_of_mul hab)
        apply ha (left_ne_zero_of_mul hab)
        simpa only [mul_smul] using hxy
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x hx
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr (hnat a.natAbs (Int.natAbs_ne_zero.mpr ha) ?_)
  have hx' : a.natAbs • x = 0 := by
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with h | h
    · rwa [← h]
    · rwa [h, neg_smul, neg_eq_zero] at hx
  exact hx'.trans (nsmul_zero _).symm

end Sec4kCompletion

section Sec4kDivideEvaluation

private theorem sec4k_rat_unit_injective (m : ℕ) (M : ModuleCat.{0} (Sm m))
    [Module.IsTorsionFree ℤ M] (x : M) (hx : (ratUnit m).app M x = 0) : x = 0 := by
  change x ⊗ₜ[ℤ] (1 : ℚ) = (0 : M ⊗[ℤ] ℚ) at hx
  have h := congrArg (TensorProduct.comm ℤ M ℚ) hx
  rw [TensorProduct.comm_tmul, map_zero] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).1 h
  exact (smul_right_injective M (nonZeroDivisors.coe_ne_zero s)) (hs.trans (smul_zero _).symm)

/-- The map to the rationalized complex given in each degree by `x ↦ x ⊗ q`. -/
private def sec4k_ratUnitWith (m : ℕ) (q : ℚ) :
    𝟭 (CochainComplex (ModuleCat.{0} (Sm m)) ℕ) ⟶ ratCC m where
  app _K :=
    { f := fun _r ↦ ModuleCat.ofHom
        { toFun := fun x ↦ x ⊗ₜ[ℤ] q
          map_add' := fun x y ↦ TensorProduct.add_tmul x y q
          map_smul' := fun c x ↦ (TensorProduct.smul_tmul' c x q).symm }
      comm' := fun _ _ _ ↦ rfl }
  naturality _ _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

private theorem sec4k_clear_ratUnitWith (m : ℕ) (K : CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    {N : ℕ} (hN : 0 < N) :
    (N : ℤ) • (sec4k_ratUnitWith m (N : ℚ)⁻¹).app K = ratUnitC m K := by
  ext r x
  change (N : ℤ) • (x ⊗ₜ[ℤ] (N : ℚ)⁻¹) = x ⊗ₜ[ℤ] (1 : ℚ)
  rw [← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Positive integer multiplication is injective on a rationalized abelian group. -/
private theorem sec4k_tensor_zsmul_injective (M : Type) [AddCommGroup M] {N : ℕ} (hN : 0 < N) :
    Function.Injective ((AddCommGroup.toIntModule (M := M ⊗[ℤ] ℚ)).smul (N : ℤ)) := by
  intro y z hyz
  let c := TensorProduct.comm ℤ M ℚ
  let s : nonZeroDivisors ℤ := ⟨(N : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hN.ne')⟩
  apply c.injective
  apply IsLocalizedModule.smul_injective (TensorProduct.mk ℤ ℚ M 1) s
  change (N : ℤ) • c y = (N : ℤ) • c z
  rw [← map_smul c, ← map_smul c]
  exact congrArg c ((int_smul_eq_zsmul _ _ _).trans (hyz.trans (int_smul_eq_zsmul _ _ _).symm))

end Sec4kDivideEvaluation

section EvaluationConstruction

/- First clear the scalar denominators in the algebraic envelope. This
also gives uniqueness by density in the rectangular inverse limit. -/
open scoped Classical
open Masullo.ADII (qInt qInt_eq_sum)
local notation "Pₚ[" p "," e "]" => MvPolynomial (Fin e) (Sp p)

private theorem af346_scalar_denominator (p : Nat.Primes) {d : ℕ}
    (s : (toricAmbient p d).denoms p) :
    ∃ t : S, t.eval 1 ≠ 0 ∧ algebraMap S Pₚ[p,d] t = s := by
  let T : Submonoid Pₚ[p,d] :=
    { carrier := {s | ∃ t : S, t.eval 1 ≠ 0 ∧ algebraMap S Pₚ[p,d] t = s}
      one_mem' := ⟨1, by rw [Polynomial.eval_one]; exact one_ne_zero, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u * v, by rw [Polynomial.eval_mul]; exact mul_ne_zero hu hv, map_mul _ _ _⟩ }
  have hT : (toricAmbient p d).denoms p ≤ T := by
    apply sup_le
    · rintro _ ⟨n, hn, rfl⟩
      refine ⟨(n : S), ?_, map_intCast _ _⟩
      simpa only [Polynomial.eval_intCast, Int.cast_id] using nonZeroDivisors.ne_zero hn
    · apply Submonoid.closure_le.mpr
      rintro _ ⟨j, rfl⟩
      let _ : Fact p.val.Prime := ⟨p.property⟩
      refine ⟨_, ?_, ((toricAmbient p d).adams_iterate_qInt p j).symm⟩
      rw [Polynomial.eval_one_cyclotomic_prime_pow]
      exact Int.natCast_ne_zero.mpr p.property.ne_zero
  exact hT s.property

private theorem af346_clear_base (p : Nat.Primes) {d : ℕ} (z : Pₚ[p,d]) :
    ∃ (n : ℤ) (b : P[d]), n ≠ 0 ∧ n • z = toSp p d b := by
  induction z using MvPolynomial.induction_on' with
  | monomial α c =>
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hcs⟩ := IsLocalization.surj (primeToDenoms p) c
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p s).mp hs
    refine ⟨n, MvPolynomial.monomial α a, fun h0 ↦ hn (h0 ▸ dvd_zero _), ?_⟩
    rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_monomial]
    change n • MvPolynomial.monomial α c = MvPolynomial.monomial α (algebraMap S (Sp p) a)
    rw [← hcs, map_intCast, mul_comm, MvPolynomial.smul_monomial, zsmul_eq_mul]
  | add z w hz hw =>
    obtain ⟨n, b, hn, hb⟩ := hz
    obtain ⟨k, c, hk, hc⟩ := hw
    refine ⟨n * k, k • b + n • c, mul_ne_zero hn hk, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, ← hb, ← hc, smul_add, mul_smul, mul_smul,
      smul_comm n k z]

/-- At precision `hᵐ`, a nonzero integer multiple of each algebraic coefficient
comes from the integral polynomial presentation. -/
private theorem af346_clear_envelope (p : Nat.Primes) (m : ℕ) {d : ℕ}
    (I : Ideal Pₚ[p,d]) (w : envelopeAlg p I) :
    ∃ (n : ℤ) (b : P[d]), n ≠ 0 ∧
      n • (rectSystem p (envelopeAlg p I) m).of w =
        (rectSystem p (envelopeAlg p I) m).of
          (algebraMap Pₚ[p,d] (envelopeAlg p I) (toSp p d b)) := by
  let A := envelopeAlg p I
  let H := envelopeHPrec p I m
  let inc := algebraMap Pₚ[p,d] A
  let ρ : A →+* H := (rectSystem p A m).of
  let f := ρ.comp (algebraMap S A)
  obtain ⟨⟨z, s⟩, hzs⟩ := IsLocalization.surj ((toricAmbient p d).denoms p) w.val
  obtain ⟨t, ht, hts⟩ := af346_scalar_denominator p s
  have hw : w * inc s = inc z := Subtype.ext hzs
  have hh : f h ^ m = 0 := by
    rw [← map_pow]
    refine Subtype.ext (funext fun a ↦ ?_)
    change Ideal.Quotient.mk (rectIdeal p A a m) (algebraMap S A (h ^ m)) = 0
    rw [map_pow, Ideal.Quotient.eq_zero_iff_mem, rectIdeal]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hd : h ∣ t - ((t.eval 1 : ℤ) : S) := by
    simpa only [Masullo.ADII.h, map_one, eq_intCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := t))
  let q := Ideal.Quotient.mk (Ideal.span ({h ^ m} : Set S))
  have hqnil : (q t - ((t.eval 1 : ℤ) : S ⧸ Ideal.span ({h ^ m} : Set S))) ^ m = 0 := by
    obtain ⟨u, hu⟩ := map_dvd q hd
    rw [map_sub, map_intCast] at hu
    rw [hu, mul_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
  obtain ⟨a, ha⟩ := (show q t ∣ ((t.eval 1 : ℤ) : S ⧸ Ideal.span ({h ^ m} : Set S)) ^ m by
    simpa only [pow_one] using
      (Commute.pow_dvd_pow_of_sub_pow_eq_zero (m := 1) (p := m) (by omega)
        (Commute.all (q t) ((t.eval 1 : ℤ) : S ⧸ Ideal.span ({h ^ m} : Set S))) hqnil))
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective a
  let lift := Ideal.Quotient.lift (Ideal.span ({h ^ m} : Set S)) f
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr
      (by rw [map_pow, hh]))))
  have he : ((t.eval 1 : ℤ) : H) ^ m = f t * f v := by
    have hv := congrArg lift ha
    rw [map_pow, map_intCast, map_mul] at hv
    exact hv
  have hnum : (t.eval 1 ^ m : ℤ) • ρ w =
      ρ (inc (algebraMap S Pₚ[p,d] v * z)) := by
    have ht' : f t = ρ (inc s) := by
      change ρ (algebraMap S A t) = _
      rw [IsScalarTower.algebraMap_apply S Pₚ[p,d] A, hts]
    have hv' : f v = ρ (inc (algebraMap S Pₚ[p,d] v)) := by
      change ρ (algebraMap S A v) = _
      rw [IsScalarTower.algebraMap_apply S Pₚ[p,d] A]
    rw [zsmul_eq_mul, Int.cast_pow, he, ht', hv', mul_right_comm, ← ρ.map_mul,
      mul_comm (inc s) w, hw, ← ρ.map_mul, ← inc.map_mul, mul_comm z]
  obtain ⟨n, b, hn, hb⟩ := af346_clear_base p (algebraMap S Pₚ[p,d] v * z)
  refine ⟨n * t.eval 1 ^ m, b, mul_ne_zero hn (pow_ne_zero _ ht), ?_⟩
  change (n * t.eval 1 ^ m) • ρ w = ρ (inc (toSp p d b))
  rw [mul_smul, hnum]
  exact ((ρ.comp inc).toAddMonoidHom.map_zsmul _ _).symm.trans (congrArg (ρ.comp inc) hb)

/-- A continuous integral map vanishing on the polynomial forms vanishes
on the entire completed term. -/
private theorem af346_continuous_eq_zero (p : Nat.Primes) (m : ℕ) {d : ℕ}
    (I : Ideal Pₚ[p,d]) {K M : Type} [Fintype K] [AddCommGroup M] [Module (Sm m) M]
    [Module.IsTorsionFree ℤ M]
    (φ : (K → envelopeHPrec p I m) →+ AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)}) M)
    (hpoly : ∀ (b : P[d]) (j : K), φ (fun k ↦ if k = j then
      (rectSystem p (envelopeAlg p I) m).of
        (algebraMap Pₚ[p,d] (envelopeAlg p I) (toSp p d b)) else 0) = 0)
    (hcont : ∀ a, ∃ b, ∀ x, (∀ j, hPrecToRect p I m b (x j) = 0) → (φ x).val a = 0)
    (x : K → envelopeHPrec p I m) : φ x = 0 := by
  let ρ := (rectSystem p (envelopeAlg p I) m).of
  have _ : Module.IsTorsionFree ℤ
      (AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)}) M) := sec4k_completion_torsionFree p
  have halg (w : envelopeAlg p I) (j : K) :
      φ (fun k ↦ if k = j then ρ w else 0) = 0 := by
    obtain ⟨n, b, hn, hb⟩ := af346_clear_envelope p m I w
    have he : n • (fun k ↦ if k = j then ρ w else 0) = fun k ↦ if k = j then
        ρ (algebraMap Pₚ[p,d] (envelopeAlg p I) (toSp p d b)) else 0 := by
      funext k
      by_cases hk : k = j
      · simpa only [Pi.smul_apply, ite_eq_left hk] using hb
      · simp only [Pi.smul_apply, ite_eq_right hk, smul_zero]
    have hnz := (φ.map_zsmul n (fun k ↦ if k = j then ρ w else 0)).symm.trans
      ((congrArg φ he).trans (hpoly b j))
    exact (smul_eq_zero.mp hnz).resolve_left hn
  refine AdicCompletion.ext fun a ↦ ?_
  obtain ⟨b, hb⟩ := hcont a
  choose w hw using fun j ↦ Ideal.Quotient.mk_surjective (hPrecToRect p I m b (x j))
  let u : K → envelopeHPrec p I m := fun j ↦ ρ (w j)
  have hu : u = ∑ j : K, (fun k ↦ if k = j then ρ (w j) else 0) := by
    funext k
    simp only [u, Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hφu : φ u = 0 := by
    rw [hu]
    exact (map_sum φ (fun j ↦ fun k ↦ if k = j then ρ (w j) else 0) Finset.univ).trans
      (Finset.sum_eq_zero fun j _ ↦ halg (w j) j)
  have hx : (φ (x - u)).val a = 0 := hb _ fun j ↦ by
    exact ((hPrecToRect p I m b).map_sub (x j) (u j)).trans (sub_eq_zero.mpr (hw j).symm)
  rw [φ.map_sub, hφu, sub_zero] at hx
  exact hx

private theorem af346_rect_zero_of_le (p : Nat.Primes) {d : ℕ} (I : Ideal Pₚ[p,d]) (m : ℕ)
    {a b : ℕ} (hab : a ≤ b) (x : envelopeHPrec p I m)
    (hx : hPrecToRect p I m b x = 0) : hPrecToRect p I m a x = 0 := by
  have ha := (rectSystem p (envelopeAlg p I) m).compat x hab
  exact ha.symm.trans ((congrArg (Ideal.Quotient.factor
    (rectIdeal_anti p (envelopeAlg p I) hab (le_refl m))) hx).trans (map_zero _))

/- The inverse Taylor evaluation factors through the m-th power of the
graph ideal enlarged by h. This finite quotient lets us control all
the δ-generators at once, using the substitution t = h/p at small primes. -/
section
open Masullo.ADI.Scholze.Construction.IntegralOrbit TauCeti DeltaRing

variable {A : Type} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]
  {V : Subring A} {r : A}

-- In the scaled lattice the successive divided powers of any element of pV remain in pV.
private theorem af356_tower (hr : (p : A) * r = 1)
    {x : A} (hx : r * x ∈ V) :
    ∃ c : ℕ → A, c 0 = x ∧ (∀ i, c i ^ p = p * c (i + 1)) ∧ ∀ i, c i ∈ V := by
  let c (i : ℕ) := (fun a : A => r * a ^ p)^[i] x
  have hc (i : ℕ) : c (i + 1) = r * c i ^ p := Function.iterate_succ_apply' _ _ _
  have h (i : ℕ) : r * c i ∈ V := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      have he : c i = (p : A) * (r * c i) := by rw [← mul_assoc, hr, one_mul]
      rw [hc, he, mul_pow, ← mul_assoc, ← mul_assoc, ← pow_two,
        show (p : A) ^ p = (p : A) ^ 2 * (p : A) ^ (p - 2) by
          rw [← pow_add, Nat.add_sub_of_le hp.out.two_le],
        ← mul_assoc, ← mul_pow, mul_comm r (p : A), hr, one_pow, one_mul]
      exact V.mul_mem (V.pow_mem (natCast_mem V _) _) (V.pow_mem ih _)
  refine ⟨c,rfl,fun i => ?_,fun i => ?_⟩
  · rw [hc, ← mul_assoc, hr, one_mul]
  · simpa only [← mul_assoc, hr, one_mul] using V.mul_mem (natCast_mem V p) (h i)

-- For t = h/p we have φ(t) = pt(1+tu), where [p] = p+hu.
private theorem af356_scaled (hr : (p : A) * r = 1)
    {t u : A} (ht : r * t ∈ V) (hu : ∀ n, u ∈ through p V n)
    (hf : frobenius p A t = p * (t * (1 + t * u))) :
    ∀ n i : ℕ, (fun a : A => r * a ^ p)^[i] t ∈ through p V n := by
  obtain ⟨c, hc, hd, hm⟩ := af356_tower hr ht
  subst t
  have hunit : IsUnit (p : A) := ⟨⟨_,r,hr,(mul_comm _ _).trans hr⟩,rfl⟩
  have he (n i : ℕ) : c i ∈ through p V n := by
    induction n generalizing i with
    | zero => exact zero_iff.mpr (hm i)
    | succ n ih =>
      let W := through p V n
      have hφ (j : ℕ) : ∃ b ∈ W, frobenius p A (c j) = p * b := by
        induction j with
        | zero => exact ⟨_, W.mul_mem (ih 0) (W.add_mem W.one_mem (W.mul_mem (ih 0) (hu n))), hf⟩
        | succ j hj =>
          obtain ⟨b,hb,hφ⟩ := hj
          refine ⟨(p : A) ^ (p - 2) * b ^ p,
            W.mul_mem (W.pow_mem (natCast_mem W _) _) (W.pow_mem hb _), hunit.mul_left_cancel ?_⟩
          have e := congrArg (frobenius p A) (hd j)
          rw [map_mul, map_natCast, map_pow, hφ, mul_pow] at e
          rw [← e, ← mul_assoc (p : A) (_ ^ _) _, ← mul_assoc, ← mul_assoc, ← pow_two,
            ← pow_add, Nat.add_sub_of_le hp.out.two_le]
      obtain ⟨b,hb,hb'⟩ := hφ i
      have e : delta p (c i) = b - c (i + 1) := by
        apply hunit.mul_left_cancel
        rw [← frobenius_sub_pow, hb', hd, mul_sub]
      exact succ_iff.mpr ⟨ih i, e.symm ▸ W.sub_mem hb (ih _)⟩
  intro n i
  suffices (fun a : A => r * a ^ p)^[i] (c 0) = c i by rw [this]; exact he n i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [hd, ← mul_assoc, mul_comm r, hr, one_mul]

private theorem af356_inv (hr : (p : A) * r = 1)
    {t u y : A} (ht : r * t ∈ V) (hu : ∀ n, u ∈ through p V n)
    (hf : frobenius p A t = p * (t * (1 + t * u))) (hy : (1 + t * u) * y = 1)
    (m : ℕ) (hm : ∀ a : A, t ^ m ∣ a → a ∈ V) (n : ℕ) : y ∈ through p V n := by
  have hunit : IsUnit (p : A) := ⟨⟨_,r,hr,(mul_comm _ _).trans hr⟩,rfl⟩
  have hI (a : A) (ha : t ^ m ∣ a) : a ∈ through p V n := by
    apply of_ideal hunit (Ideal.span {t^m}) (fun z hz => hm z (Ideal.mem_span_singleton.mp hz))
      _ (Ideal.mem_span_singleton.mpr ha)
    intro z hz
    have e := map_dvd (frobenius p A) (Ideal.mem_span_singleton.mp hz)
    rw [map_pow, hf] at e
    exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow_of_dvd
      (dvd_mul_of_dvd_right (dvd_mul_right t _) _) m).trans e)
  let W := through p V n
  let z := -(t * u)
  have hz : z ∈ W := W.neg_mem (W.mul_mem (af356_scaled hr ht hu hf n 0) (hu n))
  let s := ∑ i ∈ Finset.range m, z ^ i
  have hs : s ∈ W := W.sum_mem fun i _ => W.pow_mem hz _
  have he : s * (1 + t * u) = 1 - z^m := by
    simpa only [z, sub_neg_eq_add] using geom_sum_mul_neg z m
  have hd : t ^ m ∣ y - s := by
    rw [show y - s = z^m * y by
      rw [show z^m = 1 - s * (1 + t * u) by rw [he, sub_sub_cancel], sub_mul,
        mul_assoc, hy, mul_one, one_mul]]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_mul_right _ _)) m) y
  simpa only [sub_add_cancel] using W.add_mem (hI _ hd) hs
end

section
open Masullo.ADI.Scholze.Construction.IntegralOrbit TauCeti DeltaRing
open scoped nonZeroDivisors
variable {P : Type} [CommRing P] [Algebra S P] (L : ADII.Ambient P) (p : Nat.Primes)
local notation "A" => Localization (L.denoms p)
local notation "ι" => algebraMap P (A)
local notation "H" => algebraMap S P h

private theorem af356_unit : IsUnit (p.val : A) := by
  have hp : (p.val : P) ∈ L.denoms p := by
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤ L.denoms p)
    exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero),
      Int.cast_natCast _⟩
  simpa only [map_natCast] using IsLocalization.map_units (A) (⟨_, hp⟩ : L.denoms p)

private theorem af356_qInt : h ∣ qInt p.val - (p.val : S) := by
  simpa only [ADII.h, qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_one,
      map_one, eq_intCast, Int.cast_natCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := qInt p.val))

private theorem af356_frob_h :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI := L.localizationDelta p
    frobenius p.val (A) (ι H) = ι H * ι (algebraMap S P (qInt p.val)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  let := L.localizationDelta p
  rw [← (L.localizationCoeff_isDeltaMap p).map_frobenius]
  have hq : h * qInt p.val = Polynomial.X ^ p.val - 1 := by
    rw [ADII.h, qInt_eq_sum, mul_geom_sum]
  rw [← map_mul, ← map_mul, hq, ADII.h, map_sub, map_one, map_sub, map_one,
    L.frobenius_deltaRing, L.adams_q _ p.property.ne_zero]
  simp only [map_sub, map_pow, map_one]

private theorem af356_coeff [Fact p.val.Prime] (V : Subring (A)) (hP : ∀ x : P, ι x ∈ V) (x : P) (n : ℕ) :
    letI := L.localizationDelta p
    ι x ∈ through p.val V n := by
  let := L.deltaRing p
  let := L.localizationDelta p
  induction n generalizing x with
  | zero => exact zero_iff.mpr (hP x)
  | succ n ih =>
    refine succ_iff.mpr ⟨ih x, ?_⟩
    rw [← (L.localizationCoeff_isDeltaMap p).map_delta]
    exact ih _

/-- The denominator [p]/p is 1 plus a multiple of t = h/p. Both its
inverse and the numerator φ(x)/p have integral δ-iterates in V. -/
private theorem af356_orbit (I : Ideal P) (m : ℕ) (V : Subring (A)) (r : A)
    (hr : (p.val : A) * r = 1) (hP : ∀ x : P, ι x ∈ V)
    (hx : ∀ x ∈ I, r * ι x ∈ V) (ht : r * (r * ι H) ∈ V)
    (hm : ∀ a : A, ι H ^ m ∣ a → a ∈ V) (w : L.Ef I p) : w.val ∈ V := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  let := L.localizationDelta p
  have hc (x : P) (n : ℕ) : ι x ∈ through p.val V n := af356_coeff L p V hP x n
  obtain ⟨u,hu⟩ := af356_qInt p
  let d : L.denoms p := ⟨algebraMap S P (qInt p.val), by
    apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
    exact Submonoid.subset_closure ⟨0, rfl⟩⟩
  let t := r * ι H
  let b := ι (algebraMap S P u)
  have he : ι d.val = p.val * (1 + t * b) := by
    dsimp only [d, t, b]
    rw [sub_eq_iff_eq_add.mp hu, map_add, map_natCast, map_mul, map_add, map_mul, map_natCast,
      mul_add, mul_one, ← mul_assoc, ← mul_assoc, hr, one_mul, add_comm]
  have hf : frobenius p.val (A) (ι H) = ι H * ι d.val := af356_frob_h L p
  have hφ : frobenius p.val (A) t = p.val * (t * (1 + t * b)) := by
    apply (af356_unit L p).mul_left_cancel
    have hp : p.val * t = ι H := by dsimp only [t]; rw [← mul_assoc, hr, one_mul]
    rw [← map_natCast (frobenius p.val (A)), ← map_mul, hp, hf, he, map_natCast,
      ← hp]
    ring
  have hu' : IsUnit (1 + t * b) := isUnit_of_mul_isUnit_right (he ▸
    (IsLocalization.map_units (A) d : IsUnit (ι d.val)))
  obtain ⟨y,hy⟩ := hu'.exists_right_inv
  have hiy (n) : y ∈ through p.val V n :=
    af356_inv hr ht (hc _) hφ hy m (fun a ha =>
      hm a ((pow_dvd_pow_of_dvd (dvd_mul_left _ r) m).trans ha)) n
  refine Algebra.adjoin_induction (p := fun z _ => z ∈ V) ?_ hP
    (fun _ _ _ _ => V.add_mem) (fun _ _ _ _ => V.mul_mem) w.property
  rintro _ ⟨x,hx',n,rfl⟩
  have hf' : ι d.val * L.fraction p x = frobenius p.val (A) (ι x) := by
    rw [← (L.localizationCoeff_isDeltaMap p).map_frobenius, L.frobenius_deltaRing]
    exact (congrArg (ι d.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
        (IsLocalization.mk'_spec' _ _ d)
  obtain ⟨c,hc',hd',hm'⟩ := af356_tower hr (hx x hx')
  have hn := normalized (y := (1 + t * b) * L.fraction p x) (af356_unit L p) c hd' hm'
    (hc'.symm ▸ hc x) (by rw [hc', ← hf', he, mul_assoc]) n
  apply to_iterate (p := p.val) (n := n)
  simpa only [← mul_assoc, mul_comm y (1 + t * b), hy, one_mul] using
    (through p.val V n).mul_mem (hiy n) hn
end

section
variable {P D : Type} [CommRing P] [CommRing D] (g : P →+* D) (J : Ideal P) (m p : ℕ)
-- Multipliers of the lattice tested against all scaled powers of J.
private def af356_lattice : AddSubgroup D where
  carrier := {z | ∀ n : ℕ, ∀ x ∈ J ^ n, (p : D) ^ (2 * (m - n)) * g x * z ∈ g.range}
  zero_mem' := fun _ _ _ => by rw [mul_zero]; exact g.range.zero_mem
  add_mem' := by
    intro x y hx hy n a ha
    rw [mul_add]
    exact g.range.add_mem (hx n a ha) (hy n a ha)
  neg_mem' := by
    intro x hx n a ha
    rw [mul_neg]
    exact g.range.neg_mem (hx n a ha)

private def af356_multipliers (T : AddSubgroup D) : Subring D where
  carrier := {z | ∀ y ∈ T, z * y ∈ T}
  zero_mem' := fun _ _ => by rw [zero_mul]; exact T.zero_mem
  one_mem' := fun _ hy => by rw [one_mul]; exact hy
  add_mem' := fun {a b} ha hb y hy => by rw [add_mul]; exact T.add_mem (ha y hy) (hb y hy)
  neg_mem' := fun {a} ha y hy => by rw [neg_mul]; exact T.neg_mem (ha y hy)
  mul_mem' := fun {a b} ha hb y hy => by rw [mul_assoc]; exact ha _ (hb y hy)

private theorem af356_mem (x : P) :
    g x ∈ af356_multipliers (af356_lattice g J m p) := by
  intro y hy n a ha
  rw [← mul_assoc, mul_assoc (_ ^ _), ← map_mul]
  exact hy n _ (Ideal.mul_mem_right x _ ha)

private theorem af356_scale (hn : J ^ m ≤ RingHom.ker g)
    (r : D) (hr : (p : D) * r = 1) (x : P) (hx : x ∈ J) :
    r * (r * g x) ∈ af356_multipliers (af356_lattice g J m p) := by
  intro y hy n a ha
  rcases lt_or_ge n m with hlt | hge
  · have hax : a * x ∈ J ^ (n + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul ha hx
    have he : 2 * (m - n) = 2 * (m - (n + 1)) + 2 := by omega
    rw [he, pow_add, show (p : D) ^ (2 * (m - (n + 1))) * p ^ 2 * g a * (r * (r * g x) * y) =
      (p : D) ^ (2 * (m - (n + 1))) * g (a * x) * y * (p * r) ^ 2 by rw [map_mul]; ring,
      hr, one_pow, mul_one]
    exact hy _ _ hax
  · rw [RingHom.mem_ker.mp (hn (Ideal.pow_le_pow_right hge ha)), mul_zero, zero_mul]
    exact g.range.zero_mem

private theorem af356_bound (z : D) (hz : z ∈ af356_multipliers (af356_lattice g J m p)) :
    (p : D) ^ (2 * m) * z ∈ g.range := by
  have h1 : (1 : D) ∈ af356_lattice g J m p := by
    intro n a _
    rw [mul_one]
    exact g.range.mul_mem (g.range.pow_mem (natCast_mem _ _) _) (RingHom.mem_range_self _ _)
  have h0 : (1 : P) ∈ J ^ 0 := by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  simpa only [mul_one, Nat.sub_zero, map_one] using hz 1 h1 0 1 h0
end

section
variable {P : Type} [CommRing P] [Algebra S P] (L : ADII.Ambient P) (p : Nat.Primes)
local notation "A" => Localization (L.denoms p)
local notation "ι" => algebraMap P (A)

/-- The algebraic evaluation only needs the m-th infinitesimal neighbourhood.
Clearing p^(2m) on this neighbourhood works for the entire δ-envelope. -/
private theorem af356_jet (I J : Ideal P) (hI : I ≤ J)
    (hh : algebraMap S P h ∈ J) (m : ℕ) (w : L.Ef I p) :
    ∃ b : P, (p.val : A) ^ (2 * m) * w.val - ι b ∈ (J ^ m).map ι := by
  let q := Ideal.Quotient.mk ((J ^ m).map ι)
  let g := q.comp ι
  let V := af356_multipliers (af356_lattice g J m p.val)
  have hJ : J ^ m ≤ RingHom.ker g :=
    fun _ hx => RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  obtain ⟨r,hr⟩ := (af356_unit L p).exists_right_inv
  have hpr : (p.val : _) * q r = 1 := by rw [← map_natCast q, ← map_mul, hr, map_one]
  have hw : q w.val ∈ V := by
    refine af356_orbit L p I m (V.comap q) r hr (af356_mem g J m p.val) ?_ ?_ ?_ w
    · intro x hx
      rw [Subring.mem_comap, map_mul]
      have he := V.mul_mem (natCast_mem V p.val)
        (af356_scale g J m p.val hJ (q r) hpr x (hI hx))
      rw [← mul_assoc, hpr, one_mul] at he
      exact he
    · rw [Subring.mem_comap, map_mul, map_mul]
      exact af356_scale g J m p.val hJ (q r) hpr _ hh
    · rintro _ ⟨a,rfl⟩
      rw [Subring.mem_comap, map_mul, ← map_pow ι, ← RingHom.comp_apply,
        RingHom.mem_ker.mp (hJ (Ideal.pow_mem_pow hh m)), zero_mul]
      exact V.zero_mem
  obtain ⟨b,hb⟩ := af356_bound g J m p.val _ hw
  refine ⟨b, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub, map_mul, map_pow, map_natCast, sub_eq_zero]
  exact hb.symm
end

section
variable {A : Type} [CommRing A] [Algebra S A] (K : Ideal A)

private theorem af356_deriv (hh : algebraMap S A h ∈ K) (D : Derivation S A A)
    (m : ℕ) (z : A) (hz : z ∈ K ^ m) :
    algebraMap S A h * D z ∈ K ^ m := by
  induction m generalizing z with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m ih =>
    rw [pow_succ] at hz ⊢
    refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun a b ha hb => ?_)
    · rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
        mul_left_comm _ x, mul_left_comm _ y]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hx (Ideal.mul_mem_right _ _ hh))
        (by rw [mul_comm y]; exact Ideal.mul_mem_mul (ih x hx) hy)
    · rw [map_add, mul_add]
      exact Ideal.add_mem _ ha hb

private theorem af356_taylor (hh : algebraMap S A h ∈ K) (D : Derivation S A A)
    (x : A) (m : ℕ) (z : A) (hz : z ∈ K ^ m) :
    taylorInv A x D.toLinearMap m z ∈ K ^ m := by
  have ht (w : A) (hw : w ∈ K ^ m) : taylor A x D.toLinearMap m w ∈ K ^ m := by
    have hd (n : ℕ) :
        algebraMap S A h ^ n * (D.toLinearMap ^ n) w ∈ K ^ m := by
      induction n with
      | zero => simpa only [pow_zero, one_mul, one_apply_eq_self] using hw
      | succ n ih =>
        have e := af356_deriv K hh D m _ ih
        rw [← map_pow, ← Algebra.smul_def (h ^ n)] at e
        rw [D.map_smul, Algebra.smul_def, map_pow, ← mul_assoc] at e
        rw [pow_succ' (algebraMap S A h), pow_succ' D.toLinearMap]
        exact e
    rw [taylor, LinearMap.sum_apply]
    refine Ideal.sum_mem _ fun n _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, mul_right_comm _ (_ ^ n) (x ^ n), mul_assoc]
    exact Ideal.mul_mem_left _ _ (hd n)
  rw [taylorInv, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun n hn => ?_
  clear hn
  induction n with
  | zero => rw [pow_zero]; exact hz
  | succ n ih =>
    rw [pow_succ']
    exact Ideal.sub_mem _ ih (ht _ ih)

private theorem af356_list (L : List (A →ₗ[S] A))
    (hL : ∀ f ∈ L, ∀ z ∈ K, f z ∈ K) (z : A) (hz : z ∈ K) : L.prod z ∈ K := by
  induction L with
  | nil => exact hz
  | cons f l ih =>
    rw [List.prod_cons]
    exact hL f List.mem_cons_self _ (ih fun g hg => hL g (List.mem_cons_of_mem _ hg))
end

section
variable {B : Type} [CommRing B] [Algebra S B] {d r : ℕ}
/-- Ordinary graph evaluation after inverse Taylor factors through the
quotient by (I,h)^m. -/
private theorem af356_vanish (f : P[d] →ₐ[S] B) (m : ℕ) (J : Fin r ↪o Fin d)
    (b : P[d]) (hb : b ∈ (RingHom.ker f.toRingHom ⊔ hIdeal P[d]) ^ m) :
    rmLocMap f m (taylorSetInv (Graph.identityChart d) m J (rmLocOf _ m (rmMk _ m b))) = 0 := by
  let F := rmLocMap f m
  let K := (hIdeal (RmLoc B m)).comap F
  let g := ((rmLocOf P[d] m).comp (rmMk P[d] m)).toRingHom
  have hc (x) : F (g x) = rmLocOf _ m (rmMk _ m (f x)) :=
    (rmLocMap_of f m _).trans (congrArg _ (rmMap_mk f m x))
  have hh : algebraMap S (RmLoc P[d] m) h ∈ K := by
    have he : g (algebraMap S P[d] h) = algebraMap S (RmLoc P[d] m) h :=
      AlgHom.commutes ((rmLocOf P[d] m).comp (rmMk P[d] m)) _
    rw [← he, Ideal.mem_comap, hc, f.commutes, AlgHom.commutes, AlgHom.commutes]
    exact Ideal.subset_span rfl
  have hg : RingHom.ker f.toRingHom ⊔ hIdeal P[d] ≤ K.comap g := by
    apply sup_le
    · intro x hx
      have he : f x = 0 := RingHom.mem_ker.mp hx
      rw [Ideal.mem_comap, Ideal.mem_comap, hc, he, map_zero, map_zero]
      exact Ideal.zero_mem _
    · rw [hIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      exact ((rmLocOf P[d] m).comp (rmMk P[d] m)).commutes h |>.symm ▸ hh
  have hb' : g b ∈ K ^ m := by
    have hle := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hg) m
    rw [← Ideal.map_pow] at hle
    exact hle (Ideal.mem_map_of_mem _ hb)
  have h0 : hIdeal (RmLoc B m) ^ m ≤ RingHom.ker (RingHom.id _) := by
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      RingHom.id_apply, IsScalarTower.algebraMap_apply S (Rm B m) (RmLoc B m), ← map_pow]
    have he : algebraMap S (Rm B m) h ^ m = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (span_le_comap_hIdeal_pow B m (Ideal.subset_span rfl))
    rw [he, map_zero]
  have hkm : K ^ m ≤ RingHom.ker F := by
    have he := Ideal.pow_right_mono (Ideal.map_comap_le (f := F) (K := hIdeal (RmLoc B m))) m
    rw [← Ideal.map_pow] at he
    exact fun _ hx => RingHom.mem_ker.mpr (RingHom.mem_ker.mp (h0 (he (Ideal.mem_map_of_mem F hx))))
  apply RingHom.mem_ker.mp
  apply hkm
  rw [taylorSetInv]
  refine af356_list _ _ ?_ _ hb'
  intro T hT
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hT
  exact af356_taylor K hh (ordPartialLoc _ m _) _ m
end

section
variable (Ch : Choices) (p : Nat.Primes) (σ : Str)
local notation "d[" hs "]" => vars Ch σ hs
private theorem af356_graphIdeal (hσ : SpecialNonempty (last.obj σ)) :
    idealAt Ch p σ hσ ≤ (ideal Ch σ hσ ⊔ hIdeal P[d[hσ]]).map (toSp p d[hσ]) := by
  let R := (last.obj σ).ring
  obtain ⟨_,⟨c⟩⟩ := (last.obj σ).admits
  have : Algebra.Smooth S R := c.smooth
  have hinj : Function.Injective (algebraMap S (Sp p)) := by
    refine IsLocalization.injective (Sp p) (M := primeToDenoms p) fun s hs ↦ ?_
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p s).mp hs
    refine mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr fun h0 ↦ hn ?_)
    rw [h0]; exact dvd_zero _
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := R)
    (Algebra.linearMap S (Sp p)) hinj
  have key : ((augAt Ch p σ hσ).restrictScalars S).comp (toSp p d[hσ]) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p) (B := R)).comp (aug Ch σ hσ) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    change augAt Ch p σ hσ (MvPolynomial.map (algebraMap S (Sp p)) (MvPolynomial.X j)) =
      (1 : Sp p) ⊗ₜ[S] aug Ch σ hσ (MvPolynomial.X j)
    rw [MvPolynomial.map_X]
    exact MvPolynomial.aeval_X _ _
  let : Algebra P[d[hσ]] Pₚ[p,d[hσ]] := MvPolynomial.algebraMvPolynomial
  let M := (primeToDenoms p).map (MvPolynomial.C : S →+* P[d[hσ]])
  have : IsLocalization M Pₚ[p,d[hσ]] := MvPolynomial.isLocalization _ _
  intro x hx
  obtain ⟨⟨b,s⟩,hb⟩ := IsLocalization.surj M x
  have hb' : (1 : Sp p) ⊗ₜ[S] aug Ch σ hσ b = 0 := by
    have h0 : augAt Ch p σ hσ x = 0 := RingHom.mem_ker.mp hx
    have he : augAt Ch p σ hσ (algebraMap P[d[hσ]] Pₚ[p,d[hσ]] b) =
        (1 : Sp p) ⊗ₜ[S] aug Ch σ hσ b := congrArg (fun F => F b) key
    rw [← he, ← hb, map_mul, h0, zero_mul]
  have hz : aug Ch σ hσ b = 0 := by
    have he : (1 : S) ⊗ₜ[S] aug Ch σ hσ b = (0 : S ⊗[S] R) := by
      apply hi
      rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one, map_zero]
      exact hb'
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using congrArg (TensorProduct.lid S R) he
  apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units Pₚ[p,d[hσ]] s)).mp
  rw [mul_comm, hb]
  exact Ideal.mem_map_of_mem (toSp p d[hσ]) (Ideal.mem_sup_left (RingHom.mem_ker.mpr hz))
end

section
variable (p : Nat.Primes) {d : ℕ}
private theorem af356_clear_sp (K : Ideal P[d]) (z : Pₚ[p,d])
    (hz : z ∈ K.map (toSp p d)) :
    ∃ n : ℤ, ¬ (p.val : ℤ) ∣ n ∧ ∃ b ∈ K, (n : Pₚ[p,d]) * z = toSp p d b := by
  let : Algebra P[d] Pₚ[p,d] := MvPolynomial.algebraMvPolynomial
  let M := (primeToDenoms p).map (MvPolynomial.C : S →+* P[d])
  have : IsLocalization M Pₚ[p,d] := MvPolynomial.isLocalization _ _
  obtain ⟨⟨⟨b,hb⟩, ⟨s,a,ha,rfl⟩⟩,he⟩ :=
    (IsLocalization.mem_map_algebraMap_iff M Pₚ[p,d] (I := K)).mp hz
  obtain ⟨n,hn,rfl⟩ := (mem_primeToDenoms p _).mp ha
  refine ⟨n, hn, b, hb, ?_⟩
  have he' : z * algebraMap P[d] Pₚ[p,d] (MvPolynomial.C (n : S)) = toSp p d b := he
  rw [map_intCast, map_intCast, mul_comm] at he'
  exact he'

private theorem af356_clear_kernel (I : Ideal Pₚ[p,d]) (K : Ideal P[d]) (w : envelopeAlg p I)
    (hw : w.val ∈ (K.map (toSp p d)).map
      (algebraMap Pₚ[p,d] (Localization ((toricAmbient p d).denoms p)))) :
    ∃ t : S, t.eval 1 ≠ 0 ∧ ∃ b ∈ K, algebraMap S (envelopeAlg p I) t * w =
      algebraMap Pₚ[p,d] (envelopeAlg p I) (toSp p d b) := by
  let L := toricAmbient p d
  let E := envelopeAlg p I
  let A := Localization (L.denoms p)
  let i := algebraMap Pₚ[p,d] A
  obtain ⟨⟨⟨z,hz⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff (L.denoms p) A).mp hw
  obtain ⟨n,hn,b,hb,hb'⟩ := af356_clear_sp p K z hz
  obtain ⟨t,ht,hs⟩ := af346_scalar_denominator p s
  refine ⟨(n : S) * t, ?_, b, hb, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_intCast, Int.cast_id]
    exact mul_ne_zero (fun hn' => hn (hn' ▸ dvd_zero _)) ht
  rw [IsScalarTower.algebraMap_apply S Pₚ[p,d] E, map_mul, map_intCast, hs]
  apply Subtype.ext
  change i ((n : Pₚ[p,d]) * s.val) * w.val = i (toSp p d b)
  rw [map_mul, mul_assoc, mul_comm (i s.val), show w.val * i s.val = i z from he, ← map_mul, hb']
end

section
variable (Ch : Choices) (p : Nat.Primes) (σ : Str)
local notation "d[" hs "]" => vars Ch σ hs
local notation "I[" hs "]" => idealAt Ch p σ hs
local notation "E[" hs "]" => envelopeAlg p I[hs]
local notation "K[" hs "]" => ideal Ch σ hs ⊔ hIdeal P[d[hs]]
local notation "ι[" hs "]" => RingHom.comp (algebraMap Pₚ[p,d[hs]] E[hs]) (AlgHom.toRingHom (toSp p d[hs]))

/-- After clearing p^(2m) and a prime-to-p integer on a coefficient,
the difference from a polynomial belongs to (I,h)^m up to a scalar
which is nonzero at q = 1. -/
private theorem af356_represent (hσ : SpecialNonempty (last.obj σ)) (m : ℕ) (w : E[hσ]) :
    ∃ n : ℤ, ¬ (p.val : ℤ) ∣ n ∧ ∃ b : P[d[hσ]], ∃ t : S, t.eval 1 ≠ 0 ∧
      ∃ c ∈ (K[hσ]) ^ m, algebraMap S E[hσ] t * ((n : E[hσ]) * ((p.val : E[hσ]) ^ (2 * m) * w) - ι[hσ] b) = ι[hσ] c := by
  have hh : algebraMap S Pₚ[p,d[hσ]] h ∈ (K[hσ]).map (toSp p d[hσ]) := by
    rw [← (toSp p d[hσ]).commutes]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
  obtain ⟨z,hz⟩ := af356_jet (toricAmbient p d[hσ]) p I[hσ] _ (af356_graphIdeal Ch p σ hσ) hh m w
  rw [← Ideal.map_pow] at hz
  have htop : z ∈ (⊤ : Ideal P[d[hσ]]).map (toSp p d[hσ]) := by
    rw [Ideal.map_top]; exact Submodule.mem_top
  obtain ⟨n,hn,b,_,hb⟩ := af356_clear_sp p ⊤ z htop
  refine ⟨n,hn,b,af356_clear_kernel p I[hσ] ((K[hσ]) ^ m) _ ?_⟩
  let A := Localization ((toricAmbient p d[hσ]).denoms p)
  let i := algebraMap Pₚ[p,d[hσ]] A
  have he : ((n : E[hσ]) * ((p.val : E[hσ]) ^ (2 * m) * w) - ι[hσ] b).val =
      (n : A) * ((p.val : A) ^ (2 * m) * w.val - i z) := by
    rw [mul_sub, ← map_intCast i n, ← map_mul i, hb, map_intCast]
    rfl
  rw [he]
  exact Ideal.mul_mem_left _ _ hz
end

section
variable {M : Type} [AddCommGroup M]

-- Nonzero specialization makes a scalar cancellable on h-nilpotent, torsion-free modules.
private theorem af356_cancel [Module S M] [Module.IsTorsionFree ℤ M]
    (m : ℕ) (x : M) (hx : h ^ m • x = 0) (t : S) (ht : t.eval 1 ≠ 0)
    (he : t • x = 0) : x = 0 := by
  have hd : h ∣ t - ((t.eval 1 : ℤ) : S) := by
    simpa only [Masullo.ADII.h, map_one, eq_intCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := t))
  let a := t.eval 1
  have hp (n : ℕ) : (t - (a : S)) ^ n • x = (-a) ^ n • x := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ n ih =>
      rw [pow_succ, mul_smul, sub_smul, he, zero_sub, Int.cast_smul_eq_zsmul,
        ← neg_smul, smul_comm, ih, ← mul_smul, pow_succ']
  have hz : (-a) ^ m • x = 0 := by
    obtain ⟨u, hu⟩ := pow_dvd_pow_of_dvd hd m
    rw [← hp, show (t - (a : S)) ^ m = h ^ m * u from hu, mul_comm, mul_smul, hx, smul_zero]
  exact (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr ht))

end

section
variable (Ch : Choices) (m : ℕ) (σ : Str)
local notation "d[" hs "]" => vars Ch σ hs
local notation "K[" hs "]" => ideal Ch σ hs ⊔ hIdeal P[d[hs]]

private theorem af356_form_zero (hσ : SpecialNonempty (last.obj σ)) {r : ℕ} (J : Fin r ↪o Fin d[hσ])
    (b : P[d[hσ]]) (hb : b ∈ (K[hσ]) ^ m)
    (y : Rm P[d[hσ]] m) (hy : rmLocOf _ m y = (taylorDenom m : RmLoc P[d[hσ]] m) *
      taylorSetInv (Graph.identityChart d[hσ]) m J (rmLocOf _ m (rmMk _ m b)))
    (htf : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r)) :
    evalForm Ch m σ hσ J y = 0 := by
  let A := Rm (last.obj σ).ring m
  let a := rmMap (aug Ch σ hσ) m y
  have h0 : rmLocOf _ m a = 0 := by
    dsimp only [a]
    rw [← rmLocMap_of, hy, map_mul, af356_vanish _ _ _ b hb, mul_zero]
  obtain ⟨⟨_,l,rfl⟩,hl⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (m.factorial : A)) (RmLoc (last.obj σ).ring m) a).mp h0
  have hmul : (m.factorial ^ l : ℕ) • a = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow]
    exact hl
  have he : ((m.factorial ^ l : ℕ) : ℤ) • evalForm Ch m σ hσ J y = 0 := by
    rw [natCast_zsmul]
    let v := exteriorPower.ιMulti A r fun j => KaehlerDifferential.D (Sm m) A
      (rmMap (aug Ch σ hσ) m (rmMk _ m (MvPolynomial.X (J j))))
    change (m.factorial ^ l : ℕ) • (a • v) = 0
    rw [← smul_assoc, hmul, zero_smul]
  exact (smul_eq_zero.mp he).resolve_left
    (Int.natCast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_pos _).ne'))
end

private def af356_insert {A B J : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] (f : A →ₗ[S] B) (j : J) : A →ₗ[S] (J → B) where
  toFun w := fun i => if i = j then f w else 0
  map_add' x y := by
    funext i
    by_cases e : i = j
    · simp only [Pi.add_apply, ite_eq_left e, map_add]
    · simp only [Pi.add_apply, ite_eq_right e, add_zero]
  map_smul' t x := by
    funext i
    by_cases e : i = j
    · simp only [Pi.smul_apply, ite_eq_left e, RingHom.id_apply, map_smul]
    · simp only [Pi.smul_apply, ite_eq_right e, smul_zero]

private theorem af356_expand {J A : Type} [Fintype J] [AddCommGroup A] (u : J → A) :
    u = ∑ j : J, (fun i => if i = j then u j else 0) := by
  funext i
  simp only [Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem af356_ite {B : Type} (P : Prop) (x y : B) {d₁ d₂ : Decidable P} :
    @ite B P d₁ x y = @ite B P d₂ x y := by
  rw [Subsingleton.elim d₁ d₂]

section
open Masullo.ADI.Scholze.Construction.IntegralOrbit TauCeti DeltaRing
variable {P : Type} [CommRing P] [Algebra S P] (L : ADII.Ambient P) (p : Nat.Primes)
local notation "A" => Localization (L.denoms p)
local notation "ι" => algebraMap P (A)
local notation "H" => algebraMap S P h

private theorem af2074_largeTower (p : Nat.Primes) {B D : Type} [CommRing B] [CommRing D]
    (q : B →+* D) (g : P →+* D) {x r : B} {m : ℕ} (hr : (p.val : B) * r = 1)
    (hm : m < p.val) (hV : x ∈ g.range.comap q) (hx : q x ^ m = 0) :
    ∃ c : ℕ → B, c 0 = x ∧ (∀ i, c i ^ p.val = p.val * c (i+1)) ∧
      ∀ i, c i ∈ g.range.comap q := by
  let V := g.range.comap q
  let c (i : ℕ) := (fun a : B => r * a ^ p.val)^[i] x
  have hs (i : ℕ) : c (i+1) = r * c i ^ p.val := Function.iterate_succ_apply' _ _ _
  have hzero (i : ℕ) : q (c (i+1)) = 0 := by
    induction i with
    | zero =>
      rw [hs, map_mul, map_pow, pow_eq_zero_of_le hm.le (show q (c 0) ^ m = 0 from hx), mul_zero]
    | succ i ih => rw [hs (i+1), map_mul, map_pow, ih, zero_pow p.property.ne_zero, mul_zero]
  have hmem (i : ℕ) : c i ∈ V := by
    cases i with
    | zero => exact hV
    | succ i => exact ⟨0, (map_zero g).trans (hzero i).symm⟩
  exact ⟨c, rfl, fun i => by rw [hs, ← mul_assoc, hr, one_mul], hmem⟩

/-- For a large prime the first divided power already vanishes in the jet.
Every further divided power vanishes there as well. -/
private theorem af2074_largeJet (I J : Ideal P) (hI : I ≤ J)
    (hh : H ∈ J) (m : ℕ) (hm : m < p.val) (w : L.Ef I p) :
    ∃ b : P, w.val - ι b ∈ (J ^ m).map ι := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  let := L.localizationDelta p
  let q := Ideal.Quotient.mk ((J ^ m).map ι)
  let g := q.comp ι
  let V := g.range.comap q
  have hP (x : P) : ι x ∈ V := ⟨x, rfl⟩
  have hc (x : P) (n : ℕ) : ι x ∈ through p.val V n := af356_coeff L p V hP x n
  have hz (x : P) (hx : x ∈ J) : q (ι x) ^ m = 0 := by
    rw [← map_pow, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hx _))
  obtain ⟨r,hr⟩ := (af356_unit L p).exists_right_inv
  let d : L.denoms p := ⟨algebraMap S P (qInt p.val), by
    apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
    exact Submonoid.subset_closure ⟨0, rfl⟩⟩
  have hd : ∑ i ∈ Finset.range p.val, (1 + ι H) ^ i = ι d.val := by
    simp only [d, qInt_eq_sum, map_sum, map_pow, ADII.h, map_sub, map_one, add_sub_cancel]
  have hr' : IsUnit r := ⟨⟨_,p.val,(mul_comm _ _).trans hr,hr⟩, rfl⟩
  obtain ⟨y,hy⟩ := ((IsLocalization.map_units (A) d).mul hr').exists_right_inv
  have hden (n : ℕ) : y ∈ through p.val V n := by
    refine denominator (m := m) hr (fun hle => (hm.not_ge hle).elim) (hc H)
      ?_ (dvd_of_mul_right_eq _ (af356_frob_h L p).symm) (by rw [hd]; exact hy) n
    rintro _ ⟨a,rfl⟩
    exact ⟨0, by rw [map_zero, map_mul, map_pow, hz _ hh, zero_mul]⟩
  suffices w.val ∈ V by
    obtain ⟨b,hb⟩ := this
    exact ⟨b, Ideal.Quotient.eq_zero_iff_mem.mp ((map_sub q _ _).trans (sub_eq_zero.mpr hb.symm))⟩
  refine Algebra.adjoin_induction (p := fun z _ => z ∈ V) ?_ hP
    (fun _ _ _ _ => V.add_mem) (fun _ _ _ _ => V.mul_mem) w.property
  rintro _ ⟨x,hx,n,rfl⟩
  have hf : ι d.val * L.fraction p x = frobenius p.val (A) (ι x) := by
    rw [← (L.localizationCoeff_isDeltaMap p).map_frobenius, L.frobenius_deltaRing]
    exact (congrArg (ι d.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
        (IsLocalization.mk'_spec' _ _ d)
  obtain ⟨c,hc0,hs,hmem⟩ := af2074_largeTower p q g hr hm (hP x) (hz x (hI hx))
  have hn := normalized (y := ι d.val * r * L.fraction p x) (af356_unit L p) c
    hs hmem (hc0.symm ▸ hc x)
    (by rw [hc0, ← mul_assoc, mul_left_comm (p.val : A), hr, mul_one]; exact hf.symm) n
  apply to_iterate (p := p.val) (n := n)
  simpa only [← mul_assoc, mul_comm y (ι d.val * r), hy, one_mul] using
    (through p.val V n).mul_mem (hden n) hn
end

section
variable (Ch : Choices) (p : Nat.Primes) (σ : Str)
local notation "d[" hs "]" => vars Ch σ hs
local notation "I[" hs "]" => idealAt Ch p σ hs
local notation "E[" hs "]" => envelopeAlg p I[hs]
local notation "K[" hs "]" => ideal Ch σ hs ⊔ hIdeal P[d[hs]]
local notation "ι[" hs "]" => RingHom.comp (algebraMap Pₚ[p,d[hs]] E[hs]) (AlgHom.toRingHom (toSp p d[hs]))

private theorem af2074_represent (hσ : SpecialNonempty (last.obj σ)) (m : ℕ) (hm : m < p.val) (w : E[hσ]) :
    ∃ n : ℤ, ¬ (p.val : ℤ) ∣ n ∧ ∃ b : P[d[hσ]], ∃ t : S, t.eval 1 ≠ 0 ∧
      ∃ c ∈ (K[hσ]) ^ m, algebraMap S E[hσ] t * ((n : E[hσ]) * w - ι[hσ] b) = ι[hσ] c := by
  have hh : algebraMap S Pₚ[p,d[hσ]] h ∈ (K[hσ]).map (toSp p d[hσ]) := by
    rw [← (toSp p d[hσ]).commutes]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
  obtain ⟨z,hz⟩ := af2074_largeJet (toricAmbient p d[hσ]) p I[hσ] _ (af356_graphIdeal Ch p σ hσ) hh m hm w
  rw [← Ideal.map_pow] at hz
  have htop : z ∈ (⊤ : Ideal P[d[hσ]]).map (toSp p d[hσ]) := by
    rw [Ideal.map_top]; exact Submodule.mem_top
  obtain ⟨n,hn,b,_,hb⟩ := af356_clear_sp p ⊤ z htop
  refine ⟨n,hn,b,af356_clear_kernel p I[hσ] ((K[hσ]) ^ m) _ ?_⟩
  let A := Localization ((toricAmbient p d[hσ]).denoms p)
  let i := algebraMap Pₚ[p,d[hσ]] A
  have he : ((n : E[hσ]) * w - ι[hσ] b).val =
      (n : A) * (w.val - i z) := by
    rw [mul_sub, ← map_intCast i n, ← map_mul i, hb, map_intCast]
    rfl
  rw [he]
  exact Ideal.mul_mem_left _ _ hz
end

section
variable {B E M : Type} [AddCommGroup B] [Module S B] [AddCommGroup E] [Module S E]
  [AddCommGroup M] [Module S M] [Module.IsTorsionFree ℤ M]

/-- Clearing a scalar regular at q = 1 characterizes the extension, independently
of the chosen polynomial representative. -/
private theorem af2074_extend (ι : B →ₗ[S] E) (hi : Function.Injective ι) (F : B →ₗ[S] M)
    (m : ℕ) (hm : ∀ x : M, h ^ m • x = 0) (c N : ℤ) (hc : c ≠ 0)
    (hr : ∀ w : E, ∃ y : M, ∃ t : S, t.eval 1 ≠ 0 ∧
      ∃ b : B, t • w = ι b ∧ t • (c • y) = N • F b) :
    ∃ G : E →ₗ[S] M, ∀ b, c • G (ι b) = N • F b := by
  choose G t ht b hb he using hr
  have cancel (s : S) (hs : s.eval 1 ≠ 0) (x y : M) (hxy : s • (c • x) = s • (c • y)) :
      x = y := by
    apply smul_right_injective M hc
    apply sub_eq_zero.mp
    exact af356_cancel m _ (hm _) s hs (by rw [smul_sub, hxy, sub_self])
  have key (w : E) (s : S) (v : B) (hv : s • w = ι v) :
      s • (c • G w) = N • F v := by
    have eq : s • b w = t w • v := hi (by rw [map_smul, map_smul, ← hb, ← hv, smul_comm])
    apply sub_eq_zero.mp
    refine af356_cancel m _ (hm _) (t w) (ht w) ?_
    rw [smul_sub, smul_comm (t w) s, he, smul_comm s N, ← map_smul, eq, map_smul,
      smul_comm N (t w), sub_self]
  refine ⟨{ toFun := G, map_add' := ?_, map_smul' := ?_ }, fun v => ?_⟩
  · intro x y
    apply cancel (t x * t y) (by rw [Polynomial.eval_mul]; exact mul_ne_zero (ht x) (ht y))
    have hx : (t x * t y) • x = ι (t y • b x) := by rw [mul_comm, mul_smul, hb, map_smul]
    have hy : (t x * t y) • y = ι (t x • b y) := by rw [mul_smul, hb, map_smul]
    rw [smul_add, smul_add, key x _ _ hx, key y _ _ hy,
      key (x + y) _ (t y • b x + t x • b y) (by rw [smul_add, hx, hy, map_add]),
      map_add, smul_add]
  · intro s x
    apply cancel (t x) (ht x)
    rw [key (s • x) _ (s • b x) (by rw [smul_comm, hb, map_smul]), map_smul,
      RingHom.id_apply, smul_comm c s, smul_comm (t x) s, he, smul_comm N s]
  · exact (one_smul S _).symm.trans (key (ι v) 1 v (one_smul _ _))

/-- The jet bound gives a lift after dividing only by units of the completion. -/
private theorem af2074_jetLift (p : Nat.Primes) (ι : B →ₗ[S] E) (hi : Function.Injective ι)
    (F : B →ₗ[S] M) (m : ℕ) (hm : ∀ x : M, h ^ m • x = 0)
    (hu : ∀ n : ℤ, ¬ (p.val : ℤ) ∣ n → ∀ x : M, ∃ y : M, n • y = x)
    (c N : ℤ) (hc : ¬ (p.val : ℤ) ∣ c) (hn : N ≠ 0)
    (hr : ∀ w : E, ∃ n : ℤ, ¬ (p.val : ℤ) ∣ n ∧ ∃ b : B, ∃ t : S, t.eval 1 ≠ 0 ∧
      ∃ z : B, F z = 0 ∧ t • (n • (N • w) - ι b) = ι z) :
    ∃ G : E →ₗ[S] M, ∀ b, c • G (ι b) = N • F b := by
  apply af2074_extend ι hi F m hm c N (fun e => hc (e ▸ dvd_zero _))
  intro w
  obtain ⟨n,hp,b,t,ht,z,hz,hb⟩ := hr w
  obtain ⟨u,hu'⟩ := hu n hp (F b)
  obtain ⟨y,hy⟩ := hu c hc u
  refine ⟨y, t * (n : S) * (N : S), ?_, z + t • b, ?_, ?_⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_intCast, Int.cast_id]
    exact mul_ne_zero (mul_ne_zero ht (fun e => hp (e ▸ dvd_zero _))) hn
  · rw [smul_sub, sub_eq_iff_eq_add] at hb
    rw [mul_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hb, map_add, map_smul]
  · rw [mul_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hy, smul_comm n N,
      hu', map_add, hz, zero_add, map_smul, smul_comm t N]
end

section
variable (p : Nat.Primes) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
local notation "I" => Ideal.span {(p.val : R)}
local notation "Q[" a "]" => M ⧸ ((I) ^ a • ⊤ : Submodule R M)

private theorem af2074_ann (a : ℕ) (x : Q[a]) : ((p.val ^ a : ℕ) : ℤ) • x = 0 := by
  obtain ⟨y,rfl⟩ := ((I) ^ a • (⊤ : Submodule R M)).mkQ_surjective x
  rw [natCast_zsmul, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact ⟨y, rfl⟩

private theorem af2074_divide (n : ℤ) (hn : ¬ (p.val : ℤ) ∣ n)
    (x : AdicCompletion (I) M) : ∃ y : AdicCompletion (I) M, n • y = x := by
  have hcop (a : ℕ) : IsCoprime n ((p.val ^ a : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact p.property.coprime_pow_of_not_dvd (fun h => hn (Int.natCast_dvd.mpr h))
  choose u v huv using hcop
  have inv (a : ℕ) (z : Q[a]) : u a • (n • z) = z := by
    have he := congrArg (fun t : ℤ => t • z) (huv a)
    rw [add_smul, mul_smul, mul_smul, af2074_ann, smul_zero, add_zero, one_smul] at he
    exact he
  have hi (a : ℕ) : n • (u a • x.val a) = x.val a := by rw [smul_comm, inv]
  refine ⟨⟨fun a => u a • x.val a, ?_⟩, AdicCompletion.ext hi⟩
  intro a b hab
  apply Function.LeftInverse.injective (f := (n • · : Q[a] → Q[a])) (g := (u a • ·)) (inv a)
  dsimp only
  rw [← map_zsmul, hi, hi, AdicCompletion.transitionMap_comp_eval_apply]
end

section
variable (p : Nat.Primes) (m : ℕ) {d : ℕ} (I : Ideal Pₚ[p,d]) (M : ModuleCat.{0} (Sm m))
local notation "E" => envelopeAlg p I
local notation "H" => envelopeHPrec p I m
local notation "ρ" => System.of (rectSystem p E m)
local notation "A" => Ideal.span {(p.val : Sm m)}
local notation "T" => (Functor.obj (ModuleCat.restrictScalars (algebraMap S (Sm m)))
  (Functor.obj (pCompletion m p) M) : ModuleCat S)

private theorem af2074_nil (x : T) : h ^ m • x = 0 := by
  have he : algebraMap S (Sm m) (h ^ m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change algebraMap S (Sm m) (h ^ m) • (x : AdicCompletion (A) M) = 0
  rw [he, zero_smul]

private theorem af2074_mod (F : E →ₗ[S] T) (a : ℕ) (u v : E)
    (he : Ideal.Quotient.mk (rectIdeal p E a m) u = Ideal.Quotient.mk _ v) :
    (F u : AdicCompletion (A) M).val a = (F v : AdicCompletion (A) M).val a := by
  obtain ⟨b,c,hbc⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq.mp he)
  have hbc' : u - v = ((p.val ^ a : ℕ) : ℤ) • b + h ^ m • c := by
    rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow, Algebra.smul_def, map_pow,
      mul_comm _ b, mul_comm _ c, hbc]
  have hF := congrArg F hbc'
  rw [map_sub, map_add, map_zsmul, map_smul, af2074_nil, add_zero] at hF
  apply sub_eq_zero.mp
  exact (congrArg (fun z : AdicCompletion (A) M => z.val a) hF).trans
    (af2074_ann p a ((F b : AdicCompletion (A) M).val a))

/-- Take compatible residues of a linear map on the algebraic envelope.
At each level this uses only the input modulo the corresponding rectangle. -/
private theorem af2074_complete (F : E →ₗ[S] T) :
    ∃ G : H →ₗ[S] T, (∀ w, G (ρ w) = F w) ∧
      ∀ a x, hPrecToRect p I m a x = 0 → (G x : AdicCompletion (A) M).val a = 0 := by
  let π := hPrecToRect p I m
  let q a := Ideal.Quotient.mk (rectIdeal p E a m)
  choose w hw using fun x : H => fun a => Ideal.Quotient.mk_surjective (π a x)
  let ev (a : ℕ) (z : T) := (z : AdicCompletion (A) M).val a
  have agree (a) (x : H) (v : E) (hv : q a v = π a x) :
      ev a (F (w x a)) = ev a (F v) := af2074_mod p m I M F a _ _ ((hw x a).trans hv.symm)
  have compat (x : H) {a b : ℕ} (hab : a ≤ b) :
      AdicCompletion.transitionMap (A) M hab (ev b (F (w x b))) = ev a (F (w x a)) := by
    refine (AdicCompletion.transitionMap_comp_eval_apply _ _ _ _).trans (agree a x _ ?_).symm
    exact (congrArg (Ideal.Quotient.factor (rectIdeal_anti p E hab (le_refl m)))
      (hw x b)).trans ((rectSystem p E m).compat x hab)
  have hadd (a) (x y : H) : q a (w x a + w y a) = π a (x+y) := by
    rw [RingHom.map_add (q a), RingHom.map_add (π a), show q a (w x a) = π a x from hw x a,
      show q a (w y a) = π a y from hw y a]
  have hsmul (a) (s : S) (x : H) : q a (s • w x a) = π a (s • x) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
      show q a (w x a) = π a x from hw x a]
    rfl
  let G : H →ₗ[S] T :=
    { toFun := fun x => (⟨fun a => ev a (F (w x a)), compat x⟩ : AdicCompletion (A) M)
      map_add' := fun x y => AdicCompletion.ext fun a => by
        refine (agree a (x+y) _ (hadd a x y)).trans ?_
        rw [F.map_add]; rfl
      map_smul' := fun s x => AdicCompletion.ext fun a => by
        refine (agree a (s • x) _ (hsmul a s x)).trans ?_
        rw [F.map_smul]; rfl }
  refine ⟨G, fun u => AdicCompletion.ext fun a => agree a _ u rfl, fun a x hx => ?_⟩
  exact (agree a x 0 ((map_zero (q a)).trans hx.symm)).trans (by rw [map_zero]; rfl)
end

section
open scoped nonZeroDivisors
variable (p : Nat.Primes) {d : ℕ} (I : Ideal Pₚ[p,d])
local notation "E" => envelopeAlg p I

private def af2074_inc : P[d] →ₐ[S] E :=
  (IsScalarTower.toAlgHom S Pₚ[p,d] E).comp (toSp p d)

private theorem af2074_inj : Function.Injective (af2074_inc p I) := by
  have hd : primeToDenoms p ≤ nonZeroDivisors S := by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p s).mp hs
    exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr fun h0 ↦ hn (h0 ▸ dvd_zero _))
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors (Sp p) hd
  have hi := IsLocalization.injective (Sp p) hd
  have hm : (toricAmbient p d).denoms p ≤ nonZeroDivisors Pₚ[p,d] := by
    intro s hs
    obtain ⟨t,ht,he⟩ := af346_scalar_denominator p (d := d) ⟨s,hs⟩
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [← show algebraMap S Pₚ[p,d] t = s from he, MvPolynomial.algebraMap_apply,
      ne_eq, MvPolynomial.C_eq_zero, map_eq_zero_iff _ hi]
    exact fun ht0 => ht (ht0 ▸ Polynomial.eval_zero)
  intro x y he
  apply MvPolynomial.map_injective _ hi
  exact IsLocalization.injective (Localization ((toricAmbient p d).denoms p)) hm
    (congrArg Subtype.val he)
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str) (hs : SpecialNonempty (last.obj σ))
local notation "d" => vars Ch σ hs
local notation "I" => idealAt Ch p σ hs
local notation "E" => envelopeAlg p I
local notation "K" => ideal Ch σ hs ⊔ hIdeal P[d]
local notation "H" => envelopeHPrec p I m
local notation "ρ" => System.of (rectSystem p E m)
local notation "N" => (ite (m < p.val) 1 (p.val ^ (2 * m)) : ℕ)

private theorem af2074_coefficient (M : ModuleCat.{0} (Sm m)) [Module.IsTorsionFree ℤ M]
    (F : P[d] →ₗ[S] (ModuleCat.restrictScalars (algebraMap S (Sm m))).obj ((pCompletion m p).obj M))
    (hv : ∀ b ∈ (K) ^ m, F b = 0)
    (c : ℤ) (hc : ¬ (p.val : ℤ) ∣ c) :
    ∃ G : H →ₗ[S] (ModuleCat.restrictScalars (algebraMap S (Sm m))).obj ((pCompletion m p).obj M),
      (∀ b, c • G (ρ (af2074_inc p I b)) = (N : ℤ) • F b) ∧
      ∀ a x, hPrecToRect p I m a x = 0 →
        (G x : AdicCompletion (Ideal.span {(p.val : Sm m)}) M).val a = 0 := by
  let T := (ModuleCat.restrictScalars (algebraMap S (Sm m))).obj ((pCompletion m p).obj M)
  have : Module.IsTorsionFree ℤ T := sec4k_completion_torsionFree p
  have hN : (N : ℤ) ≠ 0 := by
    apply Int.natCast_ne_zero.mpr
    split
    · exact one_ne_zero
    · exact pow_ne_zero _ p.property.ne_zero
  obtain ⟨f,hf⟩ := af2074_jetLift p (af2074_inc p I).toLinearMap (af2074_inj p I) F m
    (af2074_nil p m M) (fun n hn => af2074_divide p n hn) c N hc hN (by
      intro w
      by_cases hp : m < p.val
      · obtain ⟨n,hn,b,t,ht,z,hz,he⟩ := af2074_represent Ch p σ hs m hp w
        refine ⟨n,hn,b,t,ht,z,hv z hz,?_⟩
        rw [ite_eq_left hp, Nat.cast_one, one_smul, Algebra.smul_def, zsmul_eq_mul]
        exact he
      · obtain ⟨n,hn,b,t,ht,z,hz,he⟩ := af356_represent Ch p σ hs m w
        refine ⟨n,hn,b,t,ht,z,hv z hz,?_⟩
        rw [ite_eq_right hp, Algebra.smul_def, zsmul_eq_mul, zsmul_eq_mul,
          Int.cast_natCast, Nat.cast_pow]
        exact he)
  obtain ⟨G,hG,hcont⟩ := af2074_complete p m I M f
  exact ⟨G, fun b => by rw [hG]; exact hf b, hcont⟩
end

/- The inverse Taylor comparison in ordered coordinates, followed by
the identification with Kähler forms. This is the polynomial input to
the comparison in LastObjectComparison, which imports this module. -/
section
open KaehlerDifferential
variable {d : ℕ} {M₁ N₁ : Type} [AddCommGroup M₁] [AddCommGroup N₁] [Module S M₁] [Module S N₁]

private def af2074_coeffWedge (g : M₁ →ₗ[S] N₁) (n : ℕ) :
    ((Fin n ↪o Fin d) → M₁) →ₗ[S] ((Fin n ↪o Fin d) → N₁) :=
  LinearMap.pi fun I ↦ g.comp (LinearMap.proj I)

/-- Base change of the étale chart gives an exact basis of differentials modulo `hᵐ`.
Flatness over the integers also makes localization at `m!` injective. -/
private theorem af2074_basis {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) :
    ∃ b : Module.Basis (Fin d) (Rm R m) (Ω[Rm R m⁄Sm m]),
      (∀ i, b i = KaehlerDifferential.D (Sm m) (Rm R m)
        (rmMk R m (g.map (MvPolynomial.X i)))) ∧
      Module.Flat ℤ (Rm R m) ∧ Function.Injective (rmLocOf R m) := by
  let P := MvPolynomial (Fin d) S
  let B := Rm R m
  let : Algebra P R := g.map.toRingHom.toAlgebra
  let : IsScalarTower S P R := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P R := g.etale.toAlgebra
  let : Algebra R B := (rmMk R m).toRingHom.toAlgebra
  let : IsScalarTower S R B := IsScalarTower.of_algHom (rmMk R m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) R B := sec4k_rm_pushout R m rfl
  let : Algebra.Smooth S R := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) R B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  have : Module.Flat ℤ B := Module.Flat.trans ℤ (Sm m) B
  have : Module.IsTorsionFree ℤ B := inferInstance
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P R
  let b := ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange R).map e
  have hb (i : Fin d) : b i = KaehlerDifferential.D S R (g.map (MvPolynomial.X i)) := by
    apply e.symm.injective
    simp only [b, Module.Basis.map_apply, e.symm_apply_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply, e]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
      S P R (MvPolynomial.X i)).symm
  refine ⟨(b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquiv S (Sm m) R B), ?_,
    inferInstance, ?_⟩
  · intro i
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
      KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
    rfl
  · apply IsLocalization.injective (M := Submonoid.powers ((m.factorial : ℕ) : B))
    rw [Submonoid.powers_le]
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    exact (smul_right_injective B (show (m.factorial : ℤ) ≠ 0 by
      exact_mod_cast Nat.factorial_ne_zero m)) (by
      change (m.factorial : ℤ) • x = (m.factorial : ℤ) • (0 : B)
      rw [smul_zero, zsmul_eq_mul, Int.cast_natCast]
      exact hx)

variable {d : ℕ}

private def af2074_wedgeBasis {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) :
    Module.Basis (Fin p ↪o Fin d) A (⋀[A]^p M) :=
  (B.exteriorPower p).reindex Set.powersetCard.ofFinEmbEquiv.symm

private theorem af2074_wedgeBasis_apply {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) (I : Fin p ↪o Fin d) :
    af2074_wedgeBasis B p I = exteriorPower.ιMulti A p (fun i => B (I i)) := by
  simp only [af2074_wedgeBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply,
    Function.comp_def]

private theorem af2074_wedgeBasis_repr {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) (I : Fin p ↪o Fin d) (v : Fin p → M) :
    (af2074_wedgeBasis B p).repr (exteriorPower.ιMulti A p v) I =
      (Matrix.of fun i j => B.coord (I j) (v i)).det := by
  simp only [af2074_wedgeBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Equiv.symm_apply_apply]

private theorem af2074_deRham_coord_summand {C A : Type} [CommRing C] [CommRing A] [Algebra C A] (t : Fin d → A)
    (B : Module.Basis (Fin d) A (Ω[A⁄C])) (hB : ∀ i, B i = D C A (t i))
    (p : ℕ) (K : Fin p ↪o Fin d) (J : Fin (p+1) ↪o Fin d) (x : A) :
    (af2074_wedgeBasis B (p+1)).repr (deRhamDifferential (A := C) p (x • af2074_wedgeBasis B p K)) J =
      ∑ j, (-1 : ℤ) ^ j.val •
        B.coord (J j) (D C A ((af2074_wedgeBasis B p).repr (x • af2074_wedgeBasis B p K)
          (j.succAboveOrderEmb.trans J))) := by
  classical
  let c : Fin (p+1) → A := Fin.cons x (fun i => t (K i))
  have hd := deRhamDifferential_smul_ιMulti_D (A := C) p c
  simp only [c, Fin.cons_zero, Fin.cons_succ, ← hB, ← af2074_wedgeBasis_apply] at hd
  rw [hd, af2074_wedgeBasis_repr, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  let I := j.succAboveOrderEmb.trans J
  have hminor : ((Matrix.of fun i l => B.coord (J l) (D C A (c i))).submatrix Fin.succ j.succAbove).det =
      (af2074_wedgeBasis B p).repr (af2074_wedgeBasis B p K) I := by
    rw [af2074_wedgeBasis_apply B p K, af2074_wedgeBasis_repr]
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, c, Fin.cons_succ, ← hB]
    rfl
  rw [hminor]
  change (-1 : A) ^ j.val * B.coord (J j) (D C A x) * _ =
    (-1 : ℤ) ^ j.val • B.coord (J j) (D C A ((af2074_wedgeBasis B p).repr (x • af2074_wedgeBasis B p K) I))
  by_cases e : K = I
  · subst K
    simp [Module.Basis.repr_self, zsmul_eq_mul]
  · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm e), I]

/-- In a basis of exact one-forms the de Rham differential differentiates the coefficients
and inserts the omitted basis element with its exterior sign. -/
private theorem af2074_deRham_coord {C A : Type} [CommRing C] [CommRing A] [Algebra C A] (t : Fin d → A)
    (B : Module.Basis (Fin d) A (Ω[A⁄C])) (hB : ∀ i, B i = D C A (t i))
    (p : ℕ) (J : Fin (p+1) ↪o Fin d) (w : ⋀[A]^p (Ω[A⁄C])) :
    (af2074_wedgeBasis B (p+1)).repr (deRhamDifferential (A := C) p w) J =
      ∑ j, (-1 : ℤ) ^ j.val • B.coord (J j)
        (D C A ((af2074_wedgeBasis B p).repr w (j.succAboveOrderEmb.trans J))) := by
  classical
  conv_lhs => rw [← (af2074_wedgeBasis B p).sum_repr w]
  simp only [map_sum, Finsupp.finsetSum_apply, af2074_deRham_coord_summand t B hB]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum, ← map_sum, ← map_sum, ← Finsupp.finsetSum_apply, ← map_sum,
    Module.Basis.sum_repr]

private theorem af2074_partial {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (B : Module.Basis (Fin d) (Rm R m) (Ω[Rm R m⁄Sm m]))
    (hB : ∀ i, B i = D (Sm m) (Rm R m) (rmMk R m (g.map (MvPolynomial.X i))))
    (i : Fin d) (x : Rm R m) :
    rmLocOf R m (B.coord i (D (Sm m) (Rm R m) x)) =
      ordPartialLoc g m i (rmLocOf R m x) := by
  let A := Rm R m
  let L := RmLoc R m
  let : Algebra (Sm m) L := ((algebraMap A L).comp (algebraMap (Sm m) A)).toAlgebra
  let : IsScalarTower (Sm m) A L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower S (Sm m) A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower S (Sm m) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let δ₀ := (ordPartialLoc g m i).compAlgebraMap A
  let δ : Derivation (Sm m) A L := Derivation.mk'
    { toFun := δ₀
      map_add' := map_add δ₀
      map_smul' := fun a b ↦ by
        obtain ⟨s, rfl⟩ := algebraMap_Sm_surjective m a
        rw [RingHom.id_apply, algebraMap_smul]
        exact δ₀.toLinearMap.map_smul s b } δ₀.leibniz
  let q := (Algebra.linearMap A L).comp (B.coord i)
  have he : q = δ.liftKaehlerDifferential := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      hB, Derivation.liftKaehlerDifferential_comp_D]
    change algebraMap A L (if j = i then 1 else 0) =
      ordPartialLoc g m i (coordLoc g m j)
    rw [ordPartialLoc_coord]
    split_ifs <;> simp only [map_one, map_zero]
  exact (LinearMap.congr_fun he (D (Sm m) A x)).trans
    (Derivation.liftKaehlerDifferential_comp_D δ x)

private def af2074_resPi {R : Type} [CommRing R] [Algebra S R] {m : ℕ} {ι : Type}
    {X : ModuleCat.{0} (Sm m)} (v : ι → (X ⟶ ModuleCat.of (Sm m) (Rm R m))) :
    (ModuleCat.restrictScalars (algebraMap S (Sm m))).obj X ⟶ ModuleCat.of S (ι → RmLoc R m) :=
  letI : Module S X := Module.compHom X (algebraMap S (Sm m))
  ModuleCat.ofHom
    { toFun := fun x i ↦ rmLocOf R m (v i x)
      map_add' := fun x y ↦ funext fun i ↦ by
        let f : X →ₗ[Sm m] Rm R m := (v i).hom
        exact (congrArg (rmLocOf R m) (map_add f x y)).trans (map_add (rmLocOf R m) _ _)
      map_smul' := fun a x ↦ funext fun i ↦ by
        let : IsScalarTower S (Sm m) (Rm R m) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        let f : X →ₗ[Sm m] Rm R m := (v i).hom
        change rmLocOf R m (f (algebraMap S (Sm m) a • (x : X))) =
          a • rmLocOf R m (f (x : X))
        rw [map_smul, algebraMap_smul, map_smul] }

/-- Taking wedge coordinates and localizing intertwines the two ordinary differentials. -/
private theorem af2074_ordinaryMap {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (B : Module.Basis (Fin d) (Rm R m) (Ω[Rm R m⁄Sm m]))
    (hB : ∀ i, B i = D (Sm m) (Rm R m) (rmMk R m (g.map (MvPolynomial.X i)))) :
    ∃ u : (resC m).obj (dComplex m R) ⟶ ordinaryFormsLoc g m,
      ∀ r x I, u.f r x I = rmLocOf R m ((af2074_wedgeBasis B r).repr x I) := by
  let : IsScalarTower S (Sm m) (Rm R m) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let u (r : ℕ) : ((resC m).obj (dComplex m R)).X r ⟶ (ordinaryFormsLoc g m).X r :=
    af2074_resPi (R := R) (m := m) (X := (dComplex m R).X r) fun I : Fin r ↪o Fin d ↦
      ModuleCat.ofHom (((af2074_wedgeBasis B r).coord I).restrictScalars (Sm m))
  refine ⟨⟨u, ?_⟩, fun _ _ _ ↦ rfl⟩
  intro i j hij
  obtain rfl : j = i + 1 := hij.symm
  have key (x : ⋀[Rm R m]^i (Ω[Rm R m⁄Sm m])) (J : Fin (i + 1) ↪o Fin d) :
      ADII.jacksonDifferential (fun k ↦ (ordPartialLoc g m k : RmLoc R m →ₗ[S] RmLoc R m))
        i (fun I ↦ rmLocOf R m ((af2074_wedgeBasis B i).repr x I)) J =
      rmLocOf R m ((af2074_wedgeBasis B (i + 1)).repr
        (deRhamDifferential (A := Sm m) i x) J) := by
    rw [af2074_deRham_coord _ B hB, map_sum]
    simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_zsmul,
      af2074_partial g m B hB, Derivation.coeFn_coe]
  have hd : (ordinaryFormsLoc g m).d i (i + 1) = ModuleCat.ofHom
      (ADII.jacksonDifferential (fun k ↦ (ordPartialLoc g m k : RmLoc R m →ₗ[S] RmLoc R m))
        i) := by simp only [ordinaryFormsLoc, ADII.jacksonComplex, CochainComplex.of_d]
  rw [hd]
  simp only [resC, dComplex, Functor.mapHomologicalComplex_obj_d, deRhamComplex_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext (key x))

private theorem af2074_lift {A : Type} [CommRing A]
    {K L T : CochainComplex (ModuleCat.{0} A) ℕ} (u : L ⟶ T) (f : K ⟶ T)
    (hi : ∀ r, Function.Injective (u.f r))
    (hf : ∀ r (x : K.X r), ∃ y, u.f r y = f.f r x) :
    ∃ p : K ⟶ L, ∀ r (x : K.X r), u.f r (p.f r x) = f.f r x := by
  choose p hp using hf
  let q (r : ℕ) : K.X r ⟶ L.X r := ModuleCat.ofHom
    { toFun := p r
      map_add' := fun x y ↦ hi r (by rw [hp, map_add, map_add, hp, hp])
      map_smul' := fun a x ↦ hi r (by rw [hp, map_smul, map_smul, hp]; rfl) }
  have he (r) (x : K.X r) : u.f r (q r x) = f.f r x := hp r x
  have hc (i j : ℕ) : q i ≫ L.d i j = K.d i j ≫ q j := by
    have : Mono (u.f j) := (ModuleCat.mono_iff_injective _).mpr (hi j)
    have he' (r) : q r ≫ u.f r = f.f r := ModuleCat.hom_ext (LinearMap.ext (he r))
    rw [← cancel_mono (u.f j), Category.assoc, Category.assoc, ← u.comm, ← Category.assoc,
      he', he', f.comm]
  exact ⟨⟨q, fun i j _ ↦ hc i j⟩, he⟩

private theorem af2074_commute_inv {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (F : RmLoc R m →ₗ[S] RmLoc R m) (j : Fin d)
    (hF : Commute F (taylorChart g m j)) : Commute F (taylorChartInv g m j) := by
  change Commute F (∑ k ∈ Finset.range m, (1 - taylorChart g m j) ^ k)
  exact Commute.sum_right _ _ _ fun k _ ↦
    ((Commute.one_right _).sub_right hF).pow_right k

private theorem af2074_taylorSet_mul_inv {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) {r : ℕ} (I : Fin r ↪o Fin d) :
    taylorSet g m I * taylorSetInv g m I = 1 := by
  have hcomm (i j : Fin d) : Commute (taylorChart g m i) (taylorChartInv g m j) :=
    af2074_commute_inv g m _ j (taylorChart_commute g m i j)
  have hp (l : List (Fin d)) : (l.map (taylorChart g m)).prod *
      (l.map (taylorChartInv g m)).prod = 1 := by
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, mul_one]
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hc : Commute (l.map (taylorChart g m)).prod (taylorChartInv g m i) := by
        apply Commute.list_prod_left
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact hcomm j i
      rw [mul_assoc, ← mul_assoc (l.map (taylorChart g m)).prod, hc.eq, mul_assoc,
        ih, mul_one]
      exact (taylorChart_inv g m i).1
  rw [taylorSet, taylorSetInv, List.ofFn_comp' (fun k ↦ I k) (taylorChart g m),
    List.ofFn_comp' (fun k ↦ I k) (taylorChartInv g m)]
  exact hp (List.ofFn fun k ↦ I k)

private theorem af2074_jacksonReduction {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) :
    ∃ u : g.complex ⟶ jacksonFormsLoc g m,
      ∀ r x I, u.f r x I = rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (x I)) := by
  let π : AdicCompletion (hIdeal R) R →ₗ[S] RmLoc R m :=
    (rmLocOf R m).toLinearMap.comp ((AdicCompletion.evalₐ (hIdeal R) m).restrictScalars S).toLinearMap
  let u (r : ℕ) : g.complex.X r ⟶ (jacksonFormsLoc g m).X r :=
    ModuleCat.ofHom (af2074_coeffWedge (d := d) π r)
  refine ⟨⟨u, ?_⟩, fun _ _ _ ↦ rfl⟩
  intro i j hij
  obtain rfl : j = i + 1 := hij.symm
  have key (x : (Fin i ↪o Fin d) → AdicCompletion (hIdeal R) R) (J : Fin (i + 1) ↪o Fin d) :
      ADII.jacksonDifferential (jacksonLoc g m) i (fun I ↦ π (x I)) J =
      π (g.differential i x J) := by
    rw [g.differential_apply, map_sum]
    simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_smul]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact congrArg ((-1 : S) ^ a.val • ·) (jacksonLoc_spec g m _ _)
  have hd : (jacksonFormsLoc g m).d i (i + 1) =
      ModuleCat.ofHom (ADII.jacksonDifferential (jacksonLoc g m) i) := by
    simp only [jacksonFormsLoc, ADII.jacksonComplex, CochainComplex.of_d]
  have he : g.complex.d i (i + 1) = ModuleCat.ofHom (g.differential i) := by
    simp only [Chart.complex, CochainComplex.of_d]
  rw [hd, he]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext (key x))

/-- Apply the inverse Taylor isomorphism to the reduced coefficients, then clear denominators. -/
private theorem af2074_scaledTaylor {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) :
    ∃ t : g.complex ⟶ ordinaryFormsLoc g m,
      ∀ r (x : g.complex.X r) (I : Fin r ↪o Fin d), t.f r x I = (taylorDenom m : RmLoc R m) *
        taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (x I))) := by
  obtain ⟨v, hv⟩ := af2074_jacksonReduction g m
  obtain ⟨e, he⟩ := exists_taylorIso g m
  have he' (r : ℕ) (z : (jacksonFormsLoc g m).X r) (I : Fin r ↪o Fin d) :
      e.inv.f r z I = taylorSetInv g m I (z I) := by
    have hbij : Function.Injective (e.hom.f r) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    let z' : (ordinaryFormsLoc g m).X r := fun I ↦ taylorSetInv g m I (z I)
    have hz : e.hom.f r z' = z := by
      funext J
      refine (he r z' J).trans ?_
      exact LinearMap.congr_fun (af2074_taylorSet_mul_inv g m J) (z J)
    have h : e.inv.f r z = z' := hbij (by
      rw [hz, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id]
      rfl)
    exact congrFun h I
  let t := (taylorDenom m : ℤ) • (v ≫ e.inv)
  have ht (r : ℕ) (x : g.complex.X r) (I : Fin r ↪o Fin d) :
      t.f r x I = (taylorDenom m : RmLoc R m) *
        taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (x I))) := by
    change (taylorDenom m : ℤ) • e.inv.f r (v.f r x) I = _
    rw [he', hv, zsmul_eq_mul, Int.cast_natCast]
  exact ⟨t, ht⟩

open scoped Classical in
/-- Lift the scaled inverse Taylor map through the injective map of ordinary complexes.
The uniform denominator ensures every coordinate has an integral lift. -/
private theorem af2074_integralTaylor {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) :
    ∃ f : g.complex ⟶ (resC m).obj (dComplex m R),
      ∀ (r : ℕ) (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m),
        rmLocOf R m y = (taylorDenom m : RmLoc R m) *
          taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b)) →
        f.f r (fun K ↦ if K = I then b else 0) =
          y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ D (Sm m) (Rm R m)
            (rmMk R m (g.map (MvPolynomial.X (I k))))) := by
  classical
  obtain ⟨B, hB, _, hinj⟩ := af2074_basis g m
  obtain ⟨u, hu⟩ := af2074_ordinaryMap g m B hB
  obtain ⟨t, ht⟩ := af2074_scaledTaylor g m
  have hi (r : ℕ) : Function.Injective (u.f r) := by
    intro a b hab
    apply (af2074_wedgeBasis B r).repr.injective
    ext I
    apply hinj
    exact (hu r a I).symm.trans ((congrFun hab I).trans (hu r b I))
  have hr (r : ℕ) (x : g.complex.X r) : ∃ y, u.f r y = t.f r x := by
    choose y hy using fun I : Fin r ↪o Fin d ↦
      (taylorDenom_clears g m I (AdicCompletion.evalₐ (hIdeal R) m (x I))).2
    let w : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m]) := ∑ I, y I • af2074_wedgeBasis B r I
    refine ⟨w, funext fun I ↦ (hu r w I).trans ((Eq.trans ?_ (ht r x I).symm))⟩
    simp only [w, map_sum, Finsupp.finsetSum_apply, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hy I).symm
  obtain ⟨f, hf⟩ := af2074_lift u t hi hr
  refine ⟨f, fun r I b y hy ↦ hi r ((hf r _).trans ?_)⟩
  funext J
  refine (ht r _ J).trans (Eq.trans ?_ (hu r _ J).symm)
  have hW : exteriorPower.ιMulti (Rm R m) r (fun k ↦ D (Sm m) (Rm R m)
      (rmMk R m (g.map (MvPolynomial.X (I k))))) = af2074_wedgeBasis B r I := by
    rw [af2074_wedgeBasis_apply]
    exact congrArg _ (funext fun k ↦ (hB (I k)).symm)
  change (taylorDenom m : RmLoc R m) * taylorSetInv g m J
      (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (if J = I then b else 0))) =
    rmLocOf R m ((af2074_wedgeBasis B r).repr (y • exteriorPower.ιMulti (Rm R m) r
      (fun k ↦ D (Sm m) (Rm R m) (rmMk R m (g.map (MvPolynomial.X (I k)))))) J)
  rw [hW, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  by_cases hJI : J = I
  · subst J
    rw [ite_eq_left (rfl : I = I), ite_eq_left (rfl : I = I)]
    exact hy.symm
  · have h0 : rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m 0) = 0 :=
      (congrArg (rmLocOf R m) (map_zero (AdicCompletion.evalₐ (hIdeal R) m))).trans
        (map_zero (rmLocOf R m))
    rw [ite_eq_right hJI, ite_eq_right (Ne.symm hJI), h0, map_zero, mul_zero, map_zero]

end

section
open Masullo.ADII (jacksonPolynomial jacksonShift)
open Masullo.ADI.Graph
open scoped nonZeroDivisors
variable {B : Type} [CommRing B] [Algebra S B] {N : ℕ}
private theorem af2074_shift_X (j k : Fin N) :
    jacksonShift j (MvPolynomial.X k : P[N]) =
      if k = j then MvPolynomial.C Polynomial.X * MvPolynomial.X k else MvPolynomial.X k :=
  MvPolynomial.aeval_X _ _

private theorem af2074_chart_scaling_alg {n : ℕ} (g : Chart S B n) (i : Fin n) (p : P[n]) :
    g.scaling i (algebraMap B (AdicCompletion (hIdeal B) B) (g.map p)) =
      algebraMap B _ (g.map (Masullo.ADII.jacksonShift i p)) := by
  have key : ((g.scaling i).toAlgHom.comp
      ((IsScalarTower.toAlgHom S B (AdicCompletion (hIdeal B) B)).comp g.map)) =
      (IsScalarTower.toAlgHom S B _).comp (g.map.comp (Masullo.ADII.jacksonShift i)) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom,
      af2074_shift_X]
    have hc := (g.scaling_spec i).2.2.2 j
    simp only [Chart.coord] at hc
    rw [hc]
    split_ifs
    · rw [map_mul, map_mul, MvPolynomial.algHom_C, ← IsScalarTower.algebraMap_apply]
    · rfl
  exact AlgHom.congr_fun key p

private theorem af2074_chart_jackson_alg {n : ℕ} (g : Chart S B n) (i : Fin n) (p : P[n]) :
    g.jackson i (algebraMap B (AdicCompletion (hIdeal B) B) (g.map p)) =
      algebraMap B _ (g.map (jacksonPolynomial i p)) := by
  refine (g.existsUnique_difference i _).unique (g.jackson_spec i _) ?_
  rw [af2074_chart_scaling_alg, ← map_sub, ← map_sub, ← Masullo.ADII.jacksonPolynomial_difference,
    map_mul, map_mul, map_mul, map_mul, MvPolynomial.algHom_C, ← IsScalarTower.algebraMap_apply,
    Chart.coord]

variable (p : Nat.Primes) {e : ℕ}
private theorem af2074_polyJackson_toSp (i : Fin e) (b : P[e]) :
    polyJackson p i (toSp p e b) = toSp p e (ADII.jacksonPolynomial i b) := by
  have hden : primeToDenoms p ≤ nonZeroDivisors S := by
    rw [primeToDenoms, Submonoid.map_le_iff_le_comap, Submonoid.closure_le]
    intro n hn
    refine mem_nonZeroDivisors_of_ne_zero ?_
    simp only [Int.coe_castRingHom, ne_eq, Int.cast_eq_zero]
    rintro rfl
    exact hn (dvd_zero _)
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors (Sp p) hden
  have hne : algebraMap S Pₚ[p,e] h * MvPolynomial.X i ≠ 0 := by
    refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero i)
    rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero,
      map_eq_zero_iff _ (IsLocalization.injective (Sp p) hden)]
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hX (j : Fin e) : toSp p e (MvPolynomial.X j) = MvPolynomial.X j := by
    rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
  have hC (s : S) : toSp p e (MvPolynomial.C s) = algebraMap S Pₚ[p,e] s :=
    (toSp p e).commutes s
  have hs : ((scaling p i).restrictScalars S).comp (toSp p e) =
      (toSp p e).comp (ADII.jacksonShift i) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hX,
      scaling, ADII.jacksonShift, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs
    · rw [map_mul, hC, hX]
    · rw [hX]
  have hb := AlgHom.congr_fun hs b
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.comp_apply] at hb
  apply mul_left_cancel₀ hne
  rw [polyJackson_spec, hb, ← map_sub, ← ADII.jacksonPolynomial_difference, map_mul, map_mul, hC, hX]

end

section
open Masullo.ADII (jacksonPolynomial jacksonDifferential)
open Masullo.ADI.Graph (identityChart identityChart_map)
variable (p : Nat.Primes) (m : ℕ) {d : ℕ} (I : Ideal Pₚ[p,d])
local notation "E" => envelopeAlg p I
local notation "H" => envelopeHPrec p I m
local notation "ρ" => System.of (rectSystem p E m)
local notation "B" => AdicCompletion (hIdeal P[d]) P[d]

private def af2074_poly : P[d] →ₗ[S] H :=
  let f : E →ₐ[S] H := { (ρ) with commutes' := fun _ => rfl }
  (f.comp (af2074_inc p I)).toLinearMap

private theorem af2074_hPrec_partial (i : Fin d) (b : P[d]) :
    jacksonHPrec p I m i (af2074_poly p m I b) =
      af2074_poly p m I (jacksonPolynomial i b) := by
  refine Subtype.ext (funext fun a => ?_)
  refine (jacksonHPrec_spec p I m i _ a (algebraMap Pₚ[p,d] E (toSp p d b)) rfl).trans ?_
  rw [jackson_algebraMap, af2074_polyJackson_toSp]
  rfl

private theorem af2074_poly_d (r : ℕ) (x : (Fin r ↪o Fin d) → P[d]) :
    (hPrecComplex p I m).d r (r+1) (fun J => af2074_poly p m I (x J)) =
      fun J => af2074_poly p m I (jacksonDifferential jacksonPolynomial r x J) := by
  have hd : (hPrecComplex p I m).d r (r+1) =
      ModuleCat.ofHom (jacksonDifferential (jacksonHPrec p I m) r) := by
    simp only [hPrecComplex, ADII.jacksonComplex, CochainComplex.of_d]
  rw [hd]
  funext J
  change jacksonDifferential (jacksonHPrec p I m) r (fun K => af2074_poly p m I (x K)) J = _
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum, map_zsmul, af2074_hPrec_partial]

private theorem af2074_rect_d (r a : ℕ) (x : (Fin r ↪o Fin d) → H)
    (hx : ∀ J, hPrecToRect p I m a (x J) = 0) :
    ∀ J, hPrecToRect p I m a ((hPrecComplex p I m).d r (r+1) x J) = 0 := by
  have hd : (hPrecComplex p I m).d r (r+1) =
      ModuleCat.ofHom (jacksonDifferential (jacksonHPrec p I m) r) := by
    simp only [hPrecComplex, ADII.jacksonComplex, CochainComplex.of_d]
  have hz (i : Fin d) (J) : hPrecToRect p I m a (jacksonHPrec p I m i (x J)) = 0 :=
    (jacksonHPrec_spec p I m i _ a 0 ((hx J).trans (map_zero _).symm)).trans
      (by rw [map_zero, map_zero])
  intro J
  rw [hd]
  change hPrecToRect p I m a (jacksonDifferential (jacksonHPrec p I m) r x J) = 0
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  apply (map_sum (hPrecToRect p I m a).toAddMonoidHom _ _).trans
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul]
  exact (congrArg ((-1 : ℤ) ^ j.val • ·) (hz _ _)).trans (smul_zero _)

private theorem af2074_chart_d (r : ℕ) (x : (Fin r ↪o Fin d) → P[d]) :
    (identityChart d).complex.d r (r+1) (fun J => algebraMap P[d] B (x J)) =
      fun J => algebraMap P[d] B (jacksonDifferential jacksonPolynomial r x J) := by
  have hd : (identityChart d).complex.d r (r+1) =
      ModuleCat.ofHom ((identityChart d).differential r) := by
    simp only [Chart.complex, CochainComplex.of_d]
  rw [hd]
  funext J
  change (identityChart d).differential r (fun K => algebraMap P[d] B (x K)) J = _
  simp only [Chart.differential_apply, jacksonDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := af2074_chart_jackson_alg (identityChart d) (J j) (x (j.succAboveOrderEmb.trans J))
  rw [identityChart_map, AlgHom.id_apply, AlgHom.id_apply] at hj
  rw [hj, ← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str) (hs : SpecialNonempty (last.obj σ))
local notation "d" => vars Ch σ hs
local notation "I" => idealAt Ch p σ hs
local notation "K" => ideal Ch σ hs ⊔ hIdeal P[d]
local notation "H" => envelopeHPrec p I m
local notation "B" => AdicCompletion (hIdeal P[d]) P[d]
local notation "C" => primeComplex Ch p m σ hs
local notation "W" => Chart.complex (Graph.identityChart d)
local notation "D" => Functor.obj (dFunctor m) (Functor.obj last σ)
local notation "T" => Functor.obj (resC m) (Functor.obj (dpFunctor m p) (Functor.obj last σ))
local notation "A" => Ideal.span {(p.val : Sm m)}
local notation "N" => (ite (m < p.val) 1 (p.val ^ (2 * m)) : ℕ)
local notation "π" => af2074_poly p m I
local notation "ι" => IsScalarTower.toAlgHom S P[d] B

private theorem af2074_ordinary :
    ∃ F : W ⟶ T, ∀ (r : ℕ) (b : P[d]) (J : Fin r ↪o Fin d) (y : Rm P[d] m),
      rmLocOf _ m y = (taylorDenom m : RmLoc P[d] m) *
        taylorSetInv (Graph.identityChart d) m J (rmLocOf _ m (rmMk _ m b)) →
      F.f r (fun L => if L = J then ι b else 0) =
        (pUnitC m p D).f r (evalForm Ch m σ hs J y) := by
  obtain ⟨f,hf⟩ := af2074_integralTaylor (Graph.identityChart d) m
  refine ⟨f ≫ (resC m).map (dMap m (aug Ch σ hs) ≫ pUnitC m p D), ?_⟩
  intro r b J y hy
  have hval := hf r J (ι b) y (by
    rw [show (AdicCompletion.evalₐ (hIdeal P[d]) m (ι b) : Rm P[d] m) = rmMk _ m b from
      AdicCompletion.evalₐ_of _ _ _]
    exact hy)
  simp only [Graph.identityChart_map, AlgHom.id_apply] at hval
  change (pUnitC m p D).f r ((dMap m (aug Ch σ hs)).f r (f.f r _)) = _
  rw [hval]
  exact congrArg ((pUnitC m p D).f r)
    (dMap_spec m (aug Ch σ hs) r y (fun i => rmMk _ m (MvPolynomial.X (J i))))

private def af2074_sum {X Y J : Type} [Fintype J] [AddCommGroup X] [Module S X]
    [AddCommGroup Y] [Module S Y] (f : J → X →ₗ[S] Y) : (J → X) →ₗ[S] Y where
  toFun x := ∑ j, f j (x j)
  map_add' x y := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' s x := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

private theorem af2074_row (F : W ⟶ T) (r : ℕ)
    (hv : ∀ (J : Fin r ↪o Fin d) b, b ∈ (K) ^ m →
      F.f r (fun L => if L = J then ι b else 0) = 0)
    (c : ℤ) (hc : ¬ (p.val : ℤ) ∣ c) :
    ∃ G : (C).X r ⟶ (T).X r,
      (∀ x : (Fin r ↪o Fin d) → P[d], c • G (fun J => π (x J)) =
        (N : ℤ) • F.f r (fun J => ι (x J))) ∧
      ∀ a (x : (C).X r), (∀ J, hPrecToRect p I m a (x J) = 0) →
        (G x : AdicCompletion (A) ((D).X r)).val a = 0 := by
  have : Module.IsTorsionFree ℤ ((D).X r) := sec4k_forms_torsionFree _ _ _
  let f (J : Fin r ↪o Fin d) := (F.f r).hom.comp (af356_insert (ι).toLinearMap J)
  choose g hg hcont using fun J => af2074_coefficient Ch p m σ hs ((D).X r)
    (f J) (fun b hb => (congrArg (F.f r) (funext fun L => af356_ite (L = J) (ι b) 0)).trans
      (hv J b hb)) c hc
  let g' : (Fin r ↪o Fin d) → H →ₗ[S] ((T).X r) := g
  let u := af2074_sum g'
  let V : ((Fin r ↪o Fin d) → B) →ₗ[S] ((T).X r) := (F.f r).hom
  refine ⟨ModuleCat.ofHom (Y := (T).X r) u, fun x => ?_, fun a x hx => ?_⟩
  · have he : (fun J => ι (x J)) = ∑ J, af356_insert (ι).toLinearMap J (x J) :=
      af356_expand (fun J => ι (x J))
    change c • (∑ J, g' J (π (x J))) = (N : ℤ) • V (fun J => ι (x J))
    rw [he, map_sum V, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun J _ => hg J (x J)
  · let ev : ((T).X r) →+ _ := (AdicCompletion.eval (A) ((D).X r) a).toAddMonoidHom
    change ev (∑ J, g' J (x J)) = 0
    rw [map_sum ev]
    exact Finset.sum_eq_zero fun J _ => hcont J a _ (hx J)
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str) (hs : SpecialNonempty (last.obj σ))
local notation "d" => vars Ch σ hs
local notation "I" => idealAt Ch p σ hs
local notation "K" => ideal Ch σ hs ⊔ hIdeal P[d]
local notation "H" => envelopeHPrec p I m
local notation "B" => AdicCompletion (hIdeal P[d]) P[d]
local notation "C" => primeComplex Ch p m σ hs
local notation "W" => Chart.complex (Graph.identityChart d)
local notation "D" => Functor.obj (dFunctor m) (Functor.obj last σ)
local notation "T" => Functor.obj (resC m) (Functor.obj (dpFunctor m p) (Functor.obj last σ))
local notation "A" => Ideal.span {(p.val : Sm m)}
local notation "N" => (ite (m < p.val) 1 (p.val ^ (2 * m)) : ℕ)
local notation "π" => af2074_poly p m I
local notation "ι" => IsScalarTower.toAlgHom S P[d] B

private theorem af2074_comm (F : W ⟶ T) (c : ℤ) (hc : c ≠ 0)
    (G : ∀ r, (C).X r ⟶ (T).X r)
    (hg : ∀ r (x : (Fin r ↪o Fin d) → P[d]), c • G r (fun J => π (x J)) =
      (N : ℤ) • F.f r (fun J => ι (x J)))
    (hcont : ∀ r a (x : (C).X r), (∀ J, hPrecToRect p I m a (x J) = 0) →
        (G r x : AdicCompletion (A) ((D).X r)).val a = 0) (r : ℕ) :
    G r ≫ (T).d r (r+1) = (C).d r (r+1) ≫ G (r+1) := by
  let δ := (T).d r (r+1)
  let δ₀ := (C).d r (r+1)
  let φ := (G r ≫ δ) - (δ₀ ≫ G (r+1))
  have ht : Module.IsTorsionFree ℤ ((D).X (r+1)) := sec4k_forms_torsionFree _ _ _
  have ht' : Module.IsTorsionFree ℤ ((T).X (r+1)) := sec4k_completion_torsionFree p
  have hpoly (x : (Fin r ↪o Fin d) → P[d]) : φ (fun J => π (x J)) = 0 := by
    let u : (C).X r := fun J => π (x J)
    let v : (W).X r := fun J => ι (x J)
    let z := ADII.jacksonDifferential ADII.jacksonPolynomial r x
    have hu : δ₀ u = (fun J => π (z J)) := af2074_poly_d p m I r x
    have hv : (W).d r (r+1) v = (fun J => ι (z J)) := af2074_chart_d r x
    change δ (G r u) - G (r+1) (δ₀ u) = 0
    apply sub_eq_zero.mpr
    apply smul_right_injective ((T).X (r+1)) hc
    have huv : c • G r u = (N : ℤ) • F.f r v := hg r x
    dsimp only
    rw [← map_zsmul, huv, map_zsmul, hu, hg, ← hv]
    exact congrArg ((N : ℤ) • ·) (congrArg (fun f => f v) (F.comm r (r+1)))
  apply sub_eq_zero.mp
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine af346_continuous_eq_zero p m I φ.hom.toAddMonoidHom ?_ ?_ x
  · intro b J
    have he : (fun L => π (if L = J then b else 0)) =
        (fun L => if L = J then π b else 0) := by
      funext L
      split_ifs <;> first | rfl | exact map_zero _
    have h := hpoly (fun L => if L = J then b else 0)
    rw [he] at h
    exact (congrArg φ.hom.toAddMonoidHom (funext fun L => af356_ite (L = J) (π b) 0)).trans h
  · intro a
    refine ⟨a, fun x hx => ?_⟩
    let f := ((D).d r (r+1)).hom
    let u : AdicCompletion (A) ((D).X r) := G r x
    let v : AdicCompletion (A) ((D).X (r+1)) := G (r+1) (δ₀ x)
    change (AdicCompletion.map (A) f u).val a - v.val a = 0
    rw [AdicCompletion.map_val_apply, show u.val a = 0 from hcont r a x hx, map_zero,
      show v.val a = 0 from hcont _ a _ (af2074_rect_d p m I r a x hx), sub_zero]

end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str) (hs : SpecialNonempty (last.obj σ))
local notation "d" => vars Ch σ hs
local notation "I" => idealAt Ch p σ hs
local notation "K" => ideal Ch σ hs ⊔ hIdeal P[d]
local notation "H" => envelopeHPrec p I m
local notation "B" => AdicCompletion (hIdeal P[d]) P[d]
local notation "C" => primeComplex Ch p m σ hs
local notation "W" => Chart.complex (Graph.identityChart d)
local notation "D" => Functor.obj (dFunctor m) (Functor.obj last σ)
local notation "T" => Functor.obj (resC m) (Functor.obj (dpFunctor m p) (Functor.obj last σ))
local notation "A" => Ideal.span {(p.val : Sm m)}
local notation "N" => (ite (m < p.val) 1 (p.val ^ (2 * m)) : ℕ)
local notation "π" => af2074_poly p m I
local notation "ι" => IsScalarTower.toAlgHom S P[d] B

private theorem af2074_denominator :
    ∃ k c : ℕ, (m < p.val → k = 0) ∧ ¬ (p.val : ℤ) ∣ (c : ℤ) ∧
      ∀ {M : Type} [AddCommGroup M] (x y : M), (c : ℤ) • x = (N : ℤ) • y →
        (taylorDenom m : ℤ) • x = ((p.val ^ k : ℕ) : ℤ) • y := by
  by_cases hp : m < p.val
  · refine ⟨0, taylorDenom m, fun _ => rfl, ?_, ?_⟩
    · intro hd
      exact hp.not_ge ((Nat.Prime.dvd_factorial p.property).mp
        (p.property.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hd : p.val ∣ m.factorial ^ (m - 1))))
    · intro M _ x y he
      rw [he, ite_eq_left hp, pow_zero]
  obtain ⟨j,c,hc,hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (taylorDenom_witness.2 m).ne'
    p.val p.property.ne_one
  refine ⟨j + 2 * m, c, fun h => (hp h).elim, fun h => hc (Int.natCast_dvd_natCast.mp h), ?_⟩
  intro M _ x y he
  rw [hj, Nat.cast_mul, mul_smul, he, ite_eq_right hp, pow_add, Nat.cast_mul, mul_smul]

private theorem af2074_integral :
    ∃ k : ℕ, (m < p.val → k = 0) ∧ ∃ G : C ⟶ T, IsContinuousEval Ch p m σ hs G ∧
      ∀ (r : ℕ) (b : P[d]) (J : Fin r ↪o Fin d) (y : Rm P[d] m),
        rmLocOf _ m y = (taylorDenom m : RmLoc P[d] m) *
          taylorSetInv (Graph.identityChart d) m J (rmLocOf _ m (rmMk _ m b)) →
        (taylorDenom m : ℤ) • G.f r (polyForm Ch p m σ hs b J) =
          ((p.val ^ k : ℕ) : ℤ) • (pUnitC m p D).f r (evalForm Ch m σ hs J y) := by
  obtain ⟨k,c,hk,hc,hd⟩ := af2074_denominator p m
  obtain ⟨F,hF⟩ := af2074_ordinary Ch p m σ hs
  have hv (r : ℕ) (J : Fin r ↪o Fin d) (b : P[d]) (hb : b ∈ (K) ^ m) :
      F.f r (fun L => if L = J then ι b else 0) = 0 := by
    obtain ⟨y,hy⟩ := (taylorDenom_clears (Graph.identityChart d) m J (rmMk _ m b)).2
    rw [hF r b J y hy.symm, af356_form_zero Ch m σ hs J b hb y hy.symm
      (sec4k_forms_torsionFree _ _ _), map_zero]
    rfl
  choose G hg hcont using fun r => af2074_row Ch p m σ hs F r (hv r) c hc
  have hcomm := af2074_comm Ch p m σ hs F c (fun e => hc (e ▸ dvd_zero _)) G hg hcont
  let E : C ⟶ T := ⟨G, fun i j hij => by obtain rfl : j = i+1 := hij.symm; exact hcomm i⟩
  refine ⟨k,hk,E,fun a => ⟨a,fun r => hcont r a⟩,?_⟩
  intro r b J y hy
  have eq := hg r (fun L => if L = J then b else 0)
  have h1 : (fun L => π (if L = J then b else 0)) = polyForm Ch p m σ hs b J := by
    funext L
    simp only [polyForm, apply_ite (π), map_zero]
    exact af356_ite (L = J) (π b) 0
  have h2 : (fun L => ι (if L = J then b else 0)) =
      (fun L => if L = J then ι b else 0) := by
    funext L
    split_ifs <;> rfl
  rw [h1, h2, hF r b J y hy] at eq
  exact hd _ _ eq
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str) (hs : SpecialNonempty (last.obj σ))
local notation "C" => primeComplex Ch p m σ hs
local notation "D" => Functor.obj (dpFunctor m p) (Functor.obj last σ)
local notation "U" => CategoryTheory.Functor.map (resC m) (ratUnitC m D)

private theorem af2074_unique (L R : C ⟶ (resC m).obj ((ratCC m).obj D))
    (he : ∀ r b (J : Fin r ↪o Fin (vars Ch σ hs)),
      L.f r (polyForm Ch p m σ hs b J) = R.f r (polyForm Ch p m σ hs b J))
    (k l : ℕ) (E G : C ⟶ (resC m).obj D)
    (hE : ((p.val ^ k : ℕ) : ℤ) • L = E ≫ U)
    (hG : ((p.val ^ l : ℕ) : ℤ) • R = G ≫ U)
    (hEc : IsContinuousEval Ch p m σ hs E) (hGc : IsContinuousEval Ch p m σ hs G) :
    L = R := by
  let Δ := ((p.val ^ l : ℕ) : ℤ) • E - ((p.val ^ k : ℕ) : ℤ) • G
  have hΔ : Δ ≫ U = ((p.val ^ (k + l) : ℕ) : ℤ) • (L - R) := by
    simp only [Δ, Preadditive.sub_comp, Preadditive.zsmul_comp, ← hE, ← hG,
      smul_sub, ← mul_smul, ← Nat.cast_mul, ← pow_add, add_comm l k]
  have hzero : Δ = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun r => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
    have ht : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r) :=
      sec4k_forms_torsionFree (last.obj σ) m r
    have : Module.IsTorsionFree ℤ ((D).X r) := sec4k_completion_torsionFree p
    refine af346_continuous_eq_zero p m (idealAt Ch p σ hs)
      (Δ.f r).hom.toAddMonoidHom ?_ ?_ x
    · intro b J
      apply sec4k_rat_unit_injective m ((D).X r)
      have hvalue := congrArg (fun f => f.f r (polyForm Ch p m σ hs b J)) hΔ
      change (ratUnit m).app _ (Δ.f r (polyForm Ch p m σ hs b J)) =
        ((p.val ^ (k + l) : ℕ) : ℤ) •
          (L.f r (polyForm Ch p m σ hs b J) - R.f r (polyForm Ch p m σ hs b J)) at hvalue
      exact hvalue.trans (by rw [he, sub_self, smul_zero]; rfl)
    · intro a
      obtain ⟨b,hb⟩ := hEc a
      obtain ⟨c,hc⟩ := hGc a
      refine ⟨max b c, fun z hz => ?_⟩
      have hb' := hb r z (fun j => af346_rect_zero_of_le p _ m (le_max_left b c) _ (hz j))
      have hc' := hc r z (fun j => af346_rect_zero_of_le p _ m (le_max_right b c) _ (hz j))
      let A := Ideal.span {(p.val : Sm m)}
      let M := ((dFunctor m).obj (last.obj σ)).X r
      let u : AdicCompletion A M := E.f r z
      let v : AdicCompletion A M := G.f r z
      change ((p.val ^ l : ℕ) : ℤ) • u.val a - ((p.val ^ k : ℕ) : ℤ) • v.val a = 0
      rw [show u.val a = 0 from hb', show v.val a = 0 from hc', smul_zero, smul_zero, sub_zero]
  have hscaled : ((p.val ^ (k + l) : ℕ) : ℤ) • (L - R) = 0 := by
    rw [← hΔ, hzero, zero_comp]
  refine HomologicalComplex.hom_ext _ _ fun r => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply sec4k_tensor_zsmul_injective ((D).X r) (pow_pos p.property.pos _)
  have hx := congrArg (fun f => f.f r x) hscaled
  change ((p.val ^ (k + l) : ℕ) : ℤ) • (L.f r x - R.f r x) = 0 at hx
  rw [smul_sub, sub_eq_zero] at hx
  exact hx
end

section
private theorem af2074_fractions (M : Type) [AddCommGroup M] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (x y : M) (he : (b : ℤ) • x = (a : ℤ) • y) :
    x ⊗ₜ[ℤ] (a : ℚ)⁻¹ = y ⊗ₜ[ℤ] (b : ℚ)⁻¹ := by
  apply sec4k_tensor_zsmul_injective M (Nat.mul_pos ha hb)
  change ((a * b : ℕ) : ℤ) • (x ⊗ₜ[ℤ] (a : ℚ)⁻¹) =
    ((a * b : ℕ) : ℤ) • (y ⊗ₜ[ℤ] (b : ℚ)⁻¹)
  have hclear {n : ℕ} (hn : 0 < n) (v : M) :
      (n : ℤ) • (v ⊗ₜ[ℤ] (n : ℚ)⁻¹) = v ⊗ₜ[ℤ] (1 : ℚ) := by
    rw [← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  rw [Nat.cast_mul, mul_smul, mul_smul, smul_comm (a : ℤ) (b : ℤ),
    hclear ha, hclear hb, TensorProduct.smul_tmul', TensorProduct.smul_tmul', he]
end

end EvaluationConstruction

section Evaluation

open scoped Classical

variable (Ch : Choices) (p : Nat.Primes) (m : ℕ)

/-- Paper: Complete Lemma A.4.2.9, p. 514, display (A.4.2.9). For the graph `(P_σ, I_σ)` of a string with last
algebra `R` and each prime `p` there is a continuous cochain map
`e_{p,m,σ} : J_{p,m}(P_σ, I_σ) → D_{p,m}(R)[1/p]` which on polynomial forms applies `T_J⁻¹` in
the given exterior components and then evaluates coefficients and ordinary differentials under
`P_σ → R`. Its denominators are a power `pᵏ` with `k = 0` for `p > m`, and `pᵏ e_{p,m,σ}` is
continuous into `D_{p,m}(R)`.
Deviation: `D_{p,m}(R)[1/p]` is written `D_{p,m}(R) ⊗_ℤ ℚ`, the same module since the integers
prime to `p` act invertibly on the `p`-completion; the map is recorded through restriction of
scalars to `S`. The printed statement asserts only existence; the characterization on
polynomial forms is the construction in the printed proof, and with continuity it determines
the map: it is unique because polynomial forms span `J_{p,m}(P_σ, I_σ)` up to the denominators
`n · φʲ(d)` of the divided powers, which `S`-linearity clears in the `ℤ`-torsion-free target, and
continuity extends this to the completion. On a polynomial form `b · dx_J` we write
`T_J⁻¹(b̄) = c_m⁻¹ · y` with `y` integral, using the uniform denominator `c_m = taylorDenom m` of
(4.2.19) (`taylorDenom_clears`); since `P_σ/hᵐ` is `ℤ`-torsion-free, `y` is unique. -/
theorem exists_evalP (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! e : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((ratCC m).obj ((dpFunctor m p).obj (last.obj σ))),
      (∀ (r : ℕ) (b : P[vars Ch σ hσ]) (J : Fin r ↪o Fin (vars Ch σ hσ)) (y : Rm P[vars Ch σ hσ] m),
        rmLocOf _ m y = (taylorDenom m : RmLoc P[vars Ch σ hσ] m) *
          taylorSetInv (Graph.identityChart (vars Ch σ hσ)) m J (rmLocOf _ m (rmMk _ m b)) →
        e.f r (polyForm Ch p m σ hσ b J) =
          (ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj σ))).f r)
            (evalForm Ch m σ hσ J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
      ∃ k : ℕ, (m < p.val → k = 0) ∧
        ∃ e' : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ)),
          (((p.val ^ k : ℕ) : ℤ) • e = e' ≫ (resC m).map (ratUnitC m _)) ∧
            IsContinuousEval Ch p m σ hσ e' := by
  obtain ⟨k,hk,G,hcont,hG⟩ := af2074_integral Ch p m σ hσ
  let D := (dpFunctor m p).obj (last.obj σ)
  let N := p.val ^ k
  let e := G ≫ (resC m).map ((sec4k_ratUnitWith m (N : ℚ)⁻¹).app D)
  have he : (N : ℤ) • e = G ≫ (resC m).map (ratUnitC m D) := by
    have : (resC m).Additive := inferInstanceAs
      ((ModuleCat.restrictScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)).Additive
    dsimp only [e]
    rw [← Preadditive.comp_zsmul, ← Functor.map_zsmul, sec4k_clear_ratUnitWith m D
      (show 0 < N from pow_pos p.property.pos k)]
  have hpoly (r : ℕ) (b : P[vars Ch σ hσ]) (J : Fin r ↪o Fin (vars Ch σ hσ))
      (y : Rm P[vars Ch σ hσ] m) (hy : rmLocOf _ m y =
        (taylorDenom m : RmLoc P[vars Ch σ hσ] m) *
          taylorSetInv (Graph.identityChart (vars Ch σ hσ)) m J (rmLocOf _ m (rmMk _ m b))) :
      e.f r (polyForm Ch p m σ hσ b J) =
        (ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj σ))).f r)
          (evalForm Ch m σ hσ J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)) := by
    let x : D.X r := G.f r (polyForm Ch p m σ hσ b J)
    let v : D.X r := (pUnitC m p ((dFunctor m).obj (last.obj σ))).f r (evalForm Ch m σ hσ J y)
    exact af2074_fractions (D.X r) (pow_pos p.property.pos k) (taylorDenom_witness.2 m)
      x v (hG r b J y hy)
  refine ⟨e, ⟨hpoly, k, hk, G, he, hcont⟩, ?_⟩
  rintro f ⟨hf,l,_,H,hH,hc⟩
  refine af2074_unique Ch p m σ hσ f e ?_ l k H G hH he hc hcont
  intro r b J
  obtain ⟨y,hy⟩ := (taylorDenom_clears (Graph.identityChart _) m J (rmMk _ m b)).2
  exact (hf r b J y hy.symm).trans (hpoly r b J y hy.symm).symm

/-- Paper: Complete Lemma A.4.2.9, p. 514, display (A.4.2.9). The ordinary evaluation `e_{p,m,σ}`. -/
def evalP (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    primeComplex Ch p m σ hσ ⟶ (resC m).obj ((ratCC m).obj ((dpFunctor m p).obj (last.obj σ))) :=
  (exists_evalP Ch p m σ hσ).exists.choose

/-- Paper: Complete Lemma A.4.2.9, p. 514. `evalP` is `T_J⁻¹` followed by ordinary evaluation on polynomial
forms, and has bounded `p`-power denominators with continuous integral part, integral for
`p > m`. -/
theorem evalP_spec (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (∀ (r : ℕ) (b : P[vars Ch σ hσ]) (J : Fin r ↪o Fin (vars Ch σ hσ)) (y : Rm P[vars Ch σ hσ] m),
      rmLocOf _ m y = (taylorDenom m : RmLoc P[vars Ch σ hσ] m) *
        taylorSetInv (Graph.identityChart (vars Ch σ hσ)) m J (rmLocOf _ m (rmMk _ m b)) →
      (evalP Ch p m σ hσ).f r (polyForm Ch p m σ hσ b J) =
        (ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj σ))).f r)
          (evalForm Ch m σ hσ J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
    ∃ k : ℕ, (m < p.val → k = 0) ∧
      ∃ e' : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ)),
        (((p.val ^ k : ℕ) : ℤ) • evalP Ch p m σ hσ = e' ≫ (resC m).map (ratUnitC m _)) ∧
          IsContinuousEval Ch p m σ hσ e' :=
  (exists_evalP Ch p m σ hσ).exists.choose_spec

section Sec4kWitness

private theorem sec4k_of_tmul_ne_zero {m' : ℕ} (p' : Nat.Primes) (M : ModuleCat.{0} (Sm m'))
    (ω : M) (lam : M →+ ℤ) (hlam : lam ω = 1) :
    ((AdicCompletion.of (Ideal.span {((p'.val : ℕ) : Sm m')}) M ω) ⊗ₜ[ℤ] (1 : ℚ) :
      AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m')}) M ⊗[ℤ] ℚ) ≠ 0 := by
  intro h0
  have h1 : (1 : ℚ) ⊗ₜ[ℤ] (AdicCompletion.of (Ideal.span {((p'.val : ℕ) : Sm m')}) M ω) = 0 := by
    have h := congrArg (TensorProduct.comm ℤ _ _) h0
    rwa [TensorProduct.comm_tmul, map_zero] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m')}) M) 1)).1 h1
  have hn : (s : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hs' : AdicCompletion.of (Ideal.span {((p'.val : ℕ) : Sm m')}) M ((s : ℤ) • ω) = 0 := by
    rw [map_zsmul]
    exact hs
  have hdvd : ∀ k : ℕ, ((p'.val ^ k : ℕ) : ℤ) ∣ (s : ℤ) := by
    intro k
    have hk := congrArg (AdicCompletion.eval _ _ k) hs'
    rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hk
    obtain ⟨y, -, hy⟩ := hk
    have h2 := congrArg lam hy
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, map_zsmul, hlam] at h2
    rw [nsmul_eq_mul, smul_eq_mul, mul_one] at h2
    exact ⟨lam y, h2.symm⟩
  have h3 := Int.natAbs_dvd_natAbs.2 (hdvd (s : ℤ).natAbs)
  rw [Int.natAbs_natCast] at h3
  have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 hn) h3
  have h5 := Nat.lt_pow_self (n := (s : ℤ).natAbs) p'.prop.one_lt
  omega

private theorem sec4k_line_eval : ∃ φ : P[1] →+* ℤ, hIdeal P[1] ≤ RingHom.ker φ := by
  refine ⟨MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (RingHom.id ℤ) 1) (fun _ ↦ 0), ?_⟩
  rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
  simp [Masullo.ADII.h, MvPolynomial.algebraMap_eq]

private theorem sec4k_line_special : Nontrivial (P[1] ⧸ hIdeal P[1]) := by
  obtain ⟨φ, hφ⟩ := sec4k_line_eval
  rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one]
  intro h1
  have h0 := hφ h1
  rw [RingHom.mem_ker, map_one] at h0
  exact one_ne_zero h0

private theorem sec4k_line_lam : ∃ lam : (⋀[Rm P[1] 1]^0 (Ω[Rm P[1] 1⁄Sm 1])) →+ ℤ,
    ∀ f, lam (exteriorPower.ιMulti (Rm P[1] 1) 0 f) = 1 := by
  obtain ⟨φ, hφ⟩ := sec4k_line_eval
  let φ' : Rm P[1] 1 →+* ℤ := Ideal.Quotient.lift (hIdeal P[1] ^ 1) φ
    (fun a ha ↦ hφ (by rwa [pow_one] at ha))
  refine ⟨φ'.toAddMonoidHom.comp
    (exteriorPower.zeroEquiv (Rm P[1] 1) (Ω[Rm P[1] 1⁄Sm 1])).toLinearMap.toAddMonoidHom,
    fun f ↦ ?_⟩
  show φ' (exteriorPower.zeroEquiv (Rm P[1] 1) (Ω[Rm P[1] 1⁄Sm 1])
    (exteriorPower.ιMulti (Rm P[1] 1) 0 f)) = 1
  rw [exteriorPower.zeroEquiv_ιMulti, map_one]

end Sec4kWitness

/-- Paper: Complete Lemma A.4.2.9, p. 514. Non-vacuity: on the identity edge of the polynomial line at
precision `h` the evaluation is nonzero in degree zero (it sends the constant `1` to `1`). -/
theorem evalP_witness : ∃ (R : AffObj) (hR : SpecialNonempty (last.obj (ofHom (𝟙 R)))),
    (evalP Ch p 1 (ofHom (𝟙 R)) hR).f 0 (polyForm Ch p 1 (ofHom (𝟙 R)) hR 1 OrderEmbedding.ofIsEmpty) ≠ 0 := by
  let R : AffObj := ⟨CommAlgCat.of S P[1], ⟨1, ⟨Graph.identityChart 1⟩⟩⟩
  have hR : SpecialNonempty (last.obj (ofHom (𝟙 R))) := sec4k_line_special
  refine ⟨R, hR, ?_⟩
  generalize (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin (vars Ch (ofHom (𝟙 R)) hR)) = J
  have hy : rmLocOf P[vars Ch (ofHom (𝟙 R)) hR] 1 1 =
      (taylorDenom 1 : RmLoc P[vars Ch (ofHom (𝟙 R)) hR] 1) *
        taylorSetInv (Graph.identityChart (vars Ch (ofHom (𝟙 R)) hR)) 1 J
          (rmLocOf _ 1 (rmMk _ 1 1)) := by
    simp [taylorDenom, taylorSetInv]
  rw [(evalP_spec Ch p 1 (ofHom (𝟙 R)) hR).1 0 1 J 1 hy]
  obtain ⟨lam, hlam⟩ := sec4k_line_lam
  have hq : ((taylorDenom 1 : ℕ) : ℚ)⁻¹ = 1 := by simp [taylorDenom]
  rw [hq]
  have hω : evalForm Ch 1 (ofHom (𝟙 R)) hR J 1 =
      LinearMap.toSpanSingleton (Rm P[1] 1) (⋀[Rm P[1] 1]^0 (Ω[Rm P[1] 1⁄Sm 1]))
        (exteriorPower.ιMulti (Rm P[1] 1) 0 fun k ↦ KaehlerDifferential.D (Sm 1) (Rm P[1] 1)
          (rmMap (aug Ch (ofHom (𝟙 R)) hR) 1 (rmMk _ 1 (MvPolynomial.X (J k)))))
        (rmMap (aug Ch (ofHom (𝟙 R)) hR) 1 1) := rfl
  refine sec4k_of_tmul_ne_zero p (((dFunctor 1).obj (last.obj (ofHom (𝟙 R)))).X 0)
    (evalForm Ch 1 (ofHom (𝟙 R)) hR J 1) lam ?_
  rw [hω, map_one]
  refine Eq.trans (congrArg lam ?_) (hlam fun k ↦ KaehlerDifferential.D (Sm 1) (Rm P[1] 1)
    (rmMap (aug Ch (ofHom (𝟙 R)) hR) 1 (rmMk _ 1 (MvPolynomial.X (J k)))))
  exact one_smul (Rm P[1] 1) _

end Evaluation



/-! ### Definition 4.2.9: the arithmetic complex of a string -/

section Fiber

variable (m : ℕ)

/-- Paper: Complete Definition A.4.2.10, p. 516. Extension by zero of `ℕ`-indexed complexes of `S_m`-modules
to `ℤ`-indexed complexes. -/
@[expose] def extZ : CochainComplex (ModuleCat.{0} (Sm m)) ℕ ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  ComplexShape.embeddingUpNat.extendFunctor _

/-- Extension by zero is additive. -/
instance instExtZAdditiveSec4k : (extZ m).Additive :=
  inferInstanceAs (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} (Sm m))).Additive

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.12). `∏_p D_{p,m}(R)`, the product over all
primes, taken before rationalization. -/
@[expose] def prodD (R : AffObj) : CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  ∏ᶜ fun p : Nat.Primes ↦ (dpFunctor m p).obj R

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.12). `W_m(R) = (∏_p D_{p,m}(R)) ⊗_ℤ ℚ`;
rationalization is taken after forming the product. -/
@[expose] def wComplex (R : AffObj) : CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (ratCC m).obj (prodD m R)

/-- Paper: Complete Definition A.4.2.10, p. 516. The map `D_m(R) ⊗ ℚ → W_m(R)` induced by the diagonal map
to the completions. -/
@[expose] def diagW (R : AffObj) : (ratCC m).obj ((dFunctor m).obj R) ⟶ wComplex m R :=
  (ratCC m).map (Pi.lift fun p ↦ pUnitC m p ((dFunctor m).obj R))

/-- Paper: Complete Definition A.4.2.10, p. 516. The unit `K → S_m ⊗_S K` of extension of scalars, as a map
of complexes of `S`-modules. -/
@[expose] def toSmUnitC (K : CochainComplex (ModuleCat.{0} S) ℕ) : K ⟶ (resC m).obj ((toSmC m).obj K) where
  f r := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.app (K.X r)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.naturality (K.d i j)).symm

section Sec4kTranspose

/-- Transposition under extension/restriction of scalars along `S → S_m`, termwise on complexes. -/
private theorem sec4k_transpose_unique (m : ℕ) (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (g : K ⟶ (resC m).obj L) :
    ∃! e : (toSmC m).obj K ⟶ L, toSmUnitC m K ≫ (resC m).map e = g := by
  refine ⟨{ f := fun r ↦ ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv
      (K.X r) (L.X r)).symm (g.f r), comm' := ?_ }, ?_, ?_⟩
  · intro i j _
    have h1 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_left_symm
      (K.d i j) (g.f j)
    have h2 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_right_symm
      (g.f i) (L.d i j)
    have h3 : g.f i ≫ (ModuleCat.restrictScalars (algebraMap S (Sm m))).map (L.d i j) =
        K.d i j ≫ g.f j := g.comm i j
    exact (h2.symm.trans (congrArg _ h3)).trans h1
  · ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  · intro e' he'
    ext r : 1
    have h : (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv _ _ (e'.f r) =
        g.f r :=
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).trans
        (HomologicalComplex.congr_hom he' r)
    exact (Equiv.eq_symm_apply _).2 h

end Sec4kTranspose

variable (Ch : Choices)

/-- Paper: Complete Definition A.4.2.10, p. 516. The evaluation `e_{p,m,σ}` as a map of complexes of
`S_m`-modules out of `S_m ⊗_S E_{p,m}(σ)`: the transpose of `evalP` under extension of scalars. -/
theorem exists_evalSm (p : Nat.Primes) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! e : (toSmC m).obj (primeComplex Ch p m σ hσ) ⟶ (ratCC m).obj ((dpFunctor m p).obj (last.obj σ)),
      toSmUnitC m _ ≫ (resC m).map e = evalP Ch p m σ hσ :=
  sec4k_transpose_unique m _ _ (evalP Ch p m σ hσ)

/-- Paper: Complete Definition A.4.2.10, p. 516. `e_{p,m,σ}` over `S_m`. -/
def evalSm (p : Nat.Primes) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (toSmC m).obj (primeComplex Ch p m σ hσ) ⟶ (ratCC m).obj ((dpFunctor m p).obj (last.obj σ)) :=
  (exists_evalSm m Ch p σ hσ).exists.choose

/-- Paper: Complete Definition A.4.2.10, p. 516. `evalSm` is the transpose of `evalP`. -/
theorem evalSm_spec (p : Nat.Primes) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    toSmUnitC m _ ≫ (resC m).map (evalSm m Ch p σ hσ) = evalP Ch p m σ hσ :=
  (exists_evalSm m Ch p σ hσ).exists.choose_spec

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.12). `∏_p E_{p,m}(σ)`. -/
@[expose] def prodE (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  ∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch p m σ hσ)

section Sec4kRationalProduct

/-- A common denominator reduces joint injectivity to the integral projections. -/
private theorem sec4k_rat_jointly_injective {ι : Type} (m : ℕ)
    (M : ModuleCat.{0} (Sm m)) (N : ι → ModuleCat.{0} (Sm m))
    (f : ∀ i, M ⟶ N i) (hN : ∀ i, Module.IsTorsionFree ℤ (N i))
    (hf : ∀ y : M, (∀ i, f i y = 0) → y = 0)
    (x : (ratC m).obj M) (hx : ∀ i, (ratC m).map (f i) x = 0) : x = 0 := by
  let z : M ⊗[ℤ] ℚ := x
  let c := TensorProduct.comm ℤ M ℚ
  let u := TensorProduct.mk ℤ ℚ M 1
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) u (c z)
  have hz : (s : ℤ) • z = y ⊗ₜ[ℤ] (1 : ℚ) := by
    apply c.injective
    rw [map_zsmul]
    exact hs.trans (TensorProduct.comm_tmul ℤ M ℚ y 1).symm
  have hs' : (s : ℤ) • x = (ratUnit m).app M y := hz
  have hy : y = 0 := hf y fun i ↦ by
    have := hN i
    apply sec4k_rat_unit_injective m (N i)
    have hn := congrArg (fun g : M ⟶ (ratC m).obj (N i) ↦ g y)
      ((ratUnit m).naturality (f i))
    change (ratUnit m).app (N i) (f i y) = (ratC m).map (f i) ((ratUnit m).app M y) at hn
    rw [hn, ← hs', map_zsmul, hx i, smul_zero]
  have hzero : c z = 0 := (IsLocalizedModule.smul_inj u s _ _).1 (by
    rw [smul_zero]
    exact hs.trans (hy ▸ map_zero u))
  exact c.injective (hzero.trans (map_zero c).symm)

private theorem sec4k_product_degree_jointly_injective {ι : Type} (m r : ℕ)
    (K : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (y : (∏ᶜ K).X r)
    (hy : ∀ i, (Pi.π K i).f r y = 0) : y = 0 := by
  let F := HomologicalComplex.eval (ModuleCat.{0} (Sm m)) (.up ℕ) r
  let cmp := piComparison F K
  have : IsIso cmp := inferInstanceAs (IsIso (piComparison F K))
  let e := ModuleCat.piIsoPi (fun i ↦ (K i).X r)
  apply (ModuleCat.mono_iff_injective (cmp ≫ e.hom)).1 inferInstance
  funext i
  have hi : cmp ≫ e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) = (Pi.π K i).f r := by
    rw [ModuleCat.piIsoPi_hom_ker_subtype]
    exact piComparison_comp_π F K i
  have hy' := congrArg (fun g : (∏ᶜ K).X r ⟶ (K i).X r ↦ g y) hi
  rw [map_zero, Pi.zero_apply]
  exact hy'.trans (hy i)

private theorem sec4k_rat_product_mono {ι : Type} (m : ℕ)
    (K : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    (hK : ∀ i r, Module.IsTorsionFree ℤ ((K i).X r)) :
    Mono (piComparison (ratCC m) K) := by
  apply HomologicalComplex.mono_of_mono_f
  intro r
  rw [ModuleCat.mono_iff_injective]
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  refine sec4k_rat_jointly_injective m ((∏ᶜ K).X r) (fun i ↦ (K i).X r)
    (fun i ↦ (Pi.π K i).f r) (fun i ↦ hK i r)
    (sec4k_product_degree_jointly_injective m r K) x (fun i ↦ ?_)
  have hi := HomologicalComplex.congr_hom (piComparison_comp_π (ratCC m) K i) r
  rw [HomologicalComplex.comp_f] at hi
  have hi' := congrArg (fun g : ((ratCC m).obj (∏ᶜ K)).X r ⟶ ((ratCC m).obj (K i)).X r ↦ g x) hi
  rw [ModuleCat.comp_apply, hx, map_zero] at hi'
  exact hi'.symm

end Sec4kRationalProduct

section FaceEvaluation

/- The face square is determined by its values on polynomial forms. Clear
denominators on the algebraic envelope, then compare finite residues. -/

open scoped Classical
local notation "Pₚ[" p "," e "]" => MvPolynomial (Fin e) (Sp p)

private theorem af346_inverse_rename {d e r : ℕ} (m : ℕ) (κ : Fin d ↪o Fin e)
    (J : Fin r ↪o Fin d) (x : RmLoc P[d] m) :
    taylorSetInv (Graph.identityChart e) m (J.trans κ) (rmLocMap (MvPolynomial.rename κ) m x) =
      rmLocMap (MvPolynomial.rename κ) m (taylorSetInv (Graph.identityChart d) m J x) := by
  let ρ := rmLocMap (MvPolynomial.rename κ) m
  have step (i : Fin d) (z : RmLoc P[d] m) :
      taylorChartInv (Graph.identityChart e) m (κ i) (ρ z) =
        ρ (taylorChartInv (Graph.identityChart d) m i z) := by
    have h₁ := LinearMap.congr_fun (taylorChart_inv (Graph.identityChart d) m i).1 z
    have h₂ := taylorChart_rename m κ.toEmbedding i (taylorChartInv (Graph.identityChart d) m i z)
    rw [show taylorChart (Graph.identityChart d) m i
      (taylorChartInv (Graph.identityChart d) m i z) = z from h₁] at h₂
    have h₃ := congrArg (taylorChartInv (Graph.identityChart e) m (κ i)) h₂
    exact h₃.symm.trans
      (LinearMap.congr_fun (taylorChart_inv (Graph.identityChart e) m (κ i)).2 _)
  have aux (L : List (Fin d)) (z : RmLoc P[d] m) :
      (L.map fun i ↦ taylorChartInv (Graph.identityChart e) m (κ i)).prod (ρ z) =
        ρ ((L.map fun i ↦ taylorChartInv (Graph.identityChart d) m i).prod z) := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, step]
  have key := aux (List.ofFn J) x
  simp only [List.map_ofFn] at key
  exact key

private theorem af346_polynomial_face {n n' r : ℕ} (p : Nat.Primes) (m : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (Sp p))) (ι : Fin n ↪o Fin n')
    (I' : Ideal (MvPolynomial (Fin n') (Sp p)))
    (hi : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin n) (Sp p) →ₐ[Sp p] _))
    (J : Fin r ↪o Fin n) (b : P[n]) :
    (faceHPrec p I ι I' m hi).f r (fun K ↦ if K = J then
      (rectSystem p (envelopeAlg p I) m).of (algebraMap _ (envelopeAlg p I) (toSp p n b)) else 0) =
      (fun K ↦ if K = J.trans ι then
        (rectSystem p (envelopeAlg p I') m).of
          (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b))) else 0) := by
  let pol : envelopeHPrec p I m := (rectSystem p (envelopeAlg p I) m).of
    (algebraMap (MvPolynomial (Fin n) (Sp p)) (envelopeAlg p I) (toSp p n b))
  have hcoeff : envelopeHPrecMap p I ι.toEmbedding I' hi m pol =
      (rectSystem p (envelopeAlg p I') m).of
        (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b))) := by
    apply Subtype.ext
    funext a
    change hPrecToRect p I' m a (envelopeHPrecMap p I ι.toEmbedding I' hi m pol) = _
    rw [envelopeHPrecMap_proj p I ι.toEmbedding I' hi m a pol]
    change envelopeRectMap p I ι.toEmbedding I' hi a m (toEnvelopeRect p I a m _) = _
    rw [envelopeRectMap_reduce, envelopeAlgMap_algebraMap]
    change toEnvelopeRect p I' a m (algebraMap _ (envelopeAlg p I')
      (MvPolynomial.rename ι (toSp p n b))) = toEnvelopeRect p I' a m
        (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b)))
    rw [toSp, toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_rename]
  let x : (hPrecComplex p I m).X r := fun K ↦ if K = J then pol else 0
  funext K
  change (faceHPrec p I ι I' m hi).f r x K = _
  by_cases hK : ∃ L : Fin r ↪o Fin n, K = L.trans ι
  · obtain ⟨L, rfl⟩ := hK
    rw [(faceHPrec_spec p I ι I' m hi).1 r x L]
    change envelopeHPrecMap p I ι.toEmbedding I' hi m (if L = J then pol else 0) = _
    have hL : L.trans ι = J.trans ι ↔ L = J := by
      constructor
      · intro h
        exact RelEmbedding.ext fun k ↦ ι.injective (congrArg (fun K : Fin r ↪o Fin n' ↦ K k) h)
      · rintro rfl
        rfl
    by_cases he : L = J
    · rw [ite_eq_left he, ite_eq_left (hL.mpr he)]
      exact hcoeff
    · rw [ite_eq_right he, ite_eq_right (hL.not.mpr he), map_zero]
      rfl
  · have hz (L : Fin r ↪o Fin n) : K ≠ L.trans ι := fun h ↦ hK ⟨L, h⟩
    rw [(faceHPrec_spec p I ι I' m hi).2 r x K hz, ite_eq_right (hz J)]
    rfl

variable (Ch : Choices) (p : Nat.Primes) (m : ℕ)

private theorem af346_face_poly {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) {r : ℕ}
    (b : P[vars Ch τ (specialNonempty_face ι hσ)])
    (J : Fin r ↪o Fin (vars Ch τ (specialNonempty_face ι hσ))) :
    (faceHPrecStr Ch p m ι hσ).f r (polyForm Ch p m τ (specialNonempty_face ι hσ) b J) =
      polyForm Ch p m σ hσ (MvPolynomial.rename (faceVars Ch ι hσ) b)
        (J.trans (faceVars Ch ι hσ)) := by
  exact af346_polynomial_face p m _ (faceVars Ch ι hσ) _ (idealAt_face Ch p ι hσ) J b

private theorem af346_eval_form_face {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) {r : ℕ}
    (J : Fin r ↪o Fin (vars Ch τ (specialNonempty_face ι hσ)))
    (y : Rm P[vars Ch τ (specialNonempty_face ι hσ)] m) :
    ((dFunctor m).map (last.map ι)).f r (evalForm Ch m τ (specialNonempty_face ι hσ) J y) =
      evalForm Ch m σ hσ (J.trans (faceVars Ch ι hσ))
        (rmMap (MvPolynomial.rename (faceVars Ch ι hσ)) m y) := by
  let κ := faceVars Ch ι hσ
  let hτ := specialNonempty_face ι hσ
  let f := toAlg (last.map ι)
  have hcoeff (x : Rm P[vars Ch τ hτ] m) :
      rmMap f m (rmMap (aug Ch τ hτ) m x) =
        rmMap (aug Ch σ hσ) m (rmMap (MvPolynomial.rename κ) m x) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change rmMap f m (rmMap (aug Ch τ hτ) m (rmMk _ m b)) =
      rmMap (aug Ch σ hσ) m (rmMap (MvPolynomial.rename κ) m (rmMk _ m b))
    simp only [rmMap_mk]
    exact congrArg (rmMk _ m) (AlgHom.congr_fun (aug_face Ch ι hσ) b).symm
  have he := dMap_spec m f r (rmMap (aug Ch τ hτ) m y)
    (fun j ↦ rmMap (aug Ch τ hτ) m (rmMk _ m (MvPolynomial.X (J j))))
  refine he.trans ?_
  change rmMap f m (rmMap (aug Ch τ hτ) m y) • exteriorPower.ιMulti (Rm (last.obj σ).ring m) r
    (fun j ↦ KaehlerDifferential.D (Sm m) _ (rmMap f m (rmMap (aug Ch τ hτ) m
      (rmMk _ m (MvPolynomial.X (J j)))))) =
    rmMap (aug Ch σ hσ) m (rmMap (MvPolynomial.rename κ) m y) •
    exteriorPower.ιMulti (Rm (last.obj σ).ring m) r (fun j ↦ KaehlerDifferential.D (Sm m) _
      (rmMap (aug Ch σ hσ) m (rmMk _ m (MvPolynomial.X (κ (J j))))))
  have hcoord (j : Fin r) :
      f (aug Ch τ hτ (MvPolynomial.X (J j))) = aug Ch σ hσ (MvPolynomial.X (κ (J j))) := by
    have hj := AlgHom.congr_fun (aug_face Ch ι hσ) (MvPolynomial.X (J j))
    change aug Ch σ hσ (MvPolynomial.rename κ (MvPolynomial.X (J j))) = _ at hj
    rw [MvPolynomial.rename_X] at hj
    exact hj.symm
  simp only [hcoeff, rmMap_mk, hcoord]

private theorem af346_differential_unit_face {τ σ : Str} (ι : τ ⟶ σ)
    (r : ℕ) (x : ((dFunctor m).obj (last.obj τ)).X r) (q : ℚ) :
    ((ratCC m).map ((dpFunctor m p).map (last.map ι))).f r
      ((ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj τ))).f r) (x ⊗ₜ[ℤ] q)) =
    (ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj σ))).f r)
      (((dFunctor m).map (last.map ι)).f r x ⊗ₜ[ℤ] q) := by
  change (AdicCompletion.map _ (((dFunctor m).map (last.map ι)).f r).hom
    (AdicCompletion.of _ _ x)) ⊗ₜ[ℤ] q =
    (AdicCompletion.of _ _ (((dFunctor m).map (last.map ι)).f r x)) ⊗ₜ[ℤ] q
  rw [AdicCompletion.map_of]

private theorem af346_face_eval_poly {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) {r : ℕ}
    (b : P[vars Ch τ (specialNonempty_face ι hσ)])
    (J : Fin r ↪o Fin (vars Ch τ (specialNonempty_face ι hσ))) :
    (faceHPrecStr Ch p m ι hσ ≫ evalP Ch p m σ hσ).f r
        (polyForm Ch p m τ (specialNonempty_face ι hσ) b J) =
      (evalP Ch p m τ (specialNonempty_face ι hσ) ≫
        (resC m).map ((ratCC m).map ((dpFunctor m p).map (last.map ι)))).f r
          (polyForm Ch p m τ (specialNonempty_face ι hσ) b J) := by
  let κ := faceVars Ch ι hσ
  let hτ := specialNonempty_face ι hσ
  let ren := MvPolynomial.rename (R := S) κ
  obtain ⟨y, hy⟩ := (taylorDenom_clears (Graph.identityChart (vars Ch τ hτ)) m J
    (rmMk _ m b)).2
  symm at hy
  have hy' : rmLocOf _ m (rmMap ren m y) =
      (taylorDenom m : RmLoc P[vars Ch σ hσ] m) *
        taylorSetInv (Graph.identityChart (vars Ch σ hσ)) m (J.trans κ)
          (rmLocOf _ m (rmMk _ m (ren b))) := by
    rw [← rmLocMap_of, hy, map_mul, map_natCast, ← rmMap_mk,
      ← rmLocMap_of, af346_inverse_rename]
  change (evalP Ch p m σ hσ).f r ((faceHPrecStr Ch p m ι hσ).f r
    (polyForm Ch p m τ hτ b J)) =
    ((ratCC m).map ((dpFunctor m p).map (last.map ι))).f r
      ((evalP Ch p m τ hτ).f r (polyForm Ch p m τ hτ b J))
  rw [af346_face_poly Ch p m ι hσ b J]
  change (evalP Ch p m σ hσ).f r (polyForm Ch p m σ hσ (ren b) (J.trans κ)) = _
  rw [(evalP_spec Ch p m σ hσ).1 r (ren b) (J.trans κ) (rmMap ren m y) hy',
    (evalP_spec Ch p m τ hτ).1 r b J y hy]
  exact ((af346_differential_unit_face p m ι r _ _).trans
    (congrArg (fun v ↦ (ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj σ))).f r)
      (v ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) (af346_eval_form_face Ch m ι hσ J y))).symm

private theorem af346_face_rect_zero {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) (r a : ℕ)
    (x : (primeComplex Ch p m τ (specialNonempty_face ι hσ)).X r)
    (hx : ∀ J, hPrecToRect p (idealAt Ch p τ (specialNonempty_face ι hσ)) m a (x J) = 0) :
    ∀ K, hPrecToRect p (idealAt Ch p σ hσ) m a ((faceHPrecStr Ch p m ι hσ).f r x K) = 0 := by
  let κ := faceVars Ch ι hσ
  let I := idealAt Ch p τ (specialNonempty_face ι hσ)
  let I' := idealAt Ch p σ hσ
  let hI := idealAt_face Ch p ι hσ
  have spec := faceHPrec_spec p I κ I' m hI
  intro K
  let w : (hPrecComplex p I m).X r := x
  change hPrecToRect p I' m a ((faceHPrec p I κ I' m hI).f r w K) = 0
  by_cases hK : ∃ J : Fin r ↪o Fin (vars Ch τ (specialNonempty_face ι hσ)), K = J.trans κ
  · obtain ⟨J, rfl⟩ := hK
    rw [spec.1 r w J, envelopeHPrecMap_proj]
    exact (congrArg (envelopeRectMap p I κ.toEmbedding I' hI a m) (hx J)).trans (map_zero _)
  · rw [spec.2 r w K (fun J hJ ↦ hK ⟨J, hJ⟩), map_zero]

private theorem af346_eval_face_eq {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) :
    faceHPrecStr Ch p m ι hσ ≫ evalP Ch p m σ hσ =
      evalP Ch p m τ (specialNonempty_face ι hσ) ≫
        (resC m).map ((ratCC m).map ((dpFunctor m p).map (last.map ι))) := by
  let hτ := specialNonempty_face ι hσ
  let F : primeComplex Ch p m τ hτ ⟶ primeComplex Ch p m σ hσ :=
    faceHPrecStr Ch p m ι hσ
  let D := (dpFunctor m p).map (last.map ι)
  let U := fun R ↦ (resC m).map (ratUnitC m ((dpFunctor m p).obj R))
  let L := F ≫ evalP Ch p m σ hσ
  let R := evalP Ch p m τ hτ ≫ (resC m).map ((ratCC m).map D)
  obtain ⟨_, k, _, E, hE, hEcont⟩ := evalP_spec Ch p m σ hσ
  obtain ⟨_, l, _, G, hG, hGcont⟩ := evalP_spec Ch p m τ hτ
  let Δ := ((p.val ^ l : ℕ) : ℤ) • (F ≫ E) -
    ((p.val ^ k : ℕ) : ℤ) • (G ≫ (resC m).map D)
  have hunit : (resC m).map D ≫ U (last.obj σ) =
      U (last.obj τ) ≫ (resC m).map ((ratCC m).map D) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  have hΔ : Δ ≫ U (last.obj σ) = ((p.val ^ (k + l) : ℕ) : ℤ) • (L - R) := by
    have hE' : ((p.val ^ k : ℕ) : ℤ) • evalP Ch p m σ hσ = E ≫ U (last.obj σ) := hE
    have hG' : ((p.val ^ l : ℕ) : ℤ) • evalP Ch p m τ hτ = G ≫ U (last.obj τ) := hG
    simp only [Δ, Preadditive.sub_comp, Preadditive.zsmul_comp, Category.assoc, hunit,
      ← Category.assoc (f := G) (g := U (last.obj τ)), ← hE', ← hG',
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_sub, ← mul_smul, ← Nat.cast_mul,
      ← pow_add, add_comm l k, L, R]
  have hzero : Δ = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    rw [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
    have htf : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r) :=
      sec4k_forms_torsionFree (last.obj σ) m r
    have hcTf : Module.IsTorsionFree ℤ (((dpFunctor m p).obj (last.obj σ)).X r) :=
      sec4k_completion_torsionFree p
    refine af346_continuous_eq_zero p m (idealAt Ch p τ hτ)
      (Δ.f r).hom.toAddMonoidHom ?_ ?_ x
    · intro b J
      apply sec4k_rat_unit_injective m (((dpFunctor m p).obj (last.obj σ)).X r)
      have hvalue := congrArg (fun f ↦ f.f r (polyForm Ch p m τ hτ b J)) hΔ
      change (ratUnit m).app _ (Δ.f r (polyForm Ch p m τ hτ b J)) =
        ((p.val ^ (k + l) : ℕ) : ℤ) •
          (L.f r (polyForm Ch p m τ hτ b J) - R.f r (polyForm Ch p m τ hτ b J)) at hvalue
      exact hvalue.trans (by
        rw [show L.f r (polyForm Ch p m τ hτ b J) = R.f r (polyForm Ch p m τ hτ b J) from
          af346_face_eval_poly Ch p m ι hσ b J, sub_self, smul_zero]
        rfl)
    · intro a
      obtain ⟨b, hb⟩ := hEcont a
      obtain ⟨c, hc⟩ := hGcont a
      refine ⟨max b c, fun z hz ↦ ?_⟩
      have hb' := hb r (F.f r z)
        (af346_face_rect_zero Ch p m ι hσ r b z
          (fun j ↦ af346_rect_zero_of_le p _ m (le_max_left b c) _ (hz j)))
      have hc' := hc r z (fun j ↦ af346_rect_zero_of_le p _ m (le_max_right b c) _ (hz j))
      let A := Ideal.span {((p.val : ℕ) : Sm m)}
      let C := ((dFunctor m).obj (last.obj σ)).X r
      let u : AdicCompletion A C := E.f r (F.f r z)
      let v := (((dFunctor m).map (last.map ι)).f r).hom
      let w : AdicCompletion A (((dFunctor m).obj (last.obj τ)).X r) := G.f r z
      have hw : (AdicCompletion.map A v w).val a = 0 :=
        (AdicCompletion.map_val_apply A v w).trans (by
          rw [show w.val a = 0 from hc', map_zero])
      change ((p.val ^ l : ℕ) : ℤ) • u.val a -
        ((p.val ^ k : ℕ) : ℤ) • (AdicCompletion.map A v w).val a = 0
      rw [show u.val a = 0 from hb', hw, smul_zero, smul_zero, sub_zero]
  have hscaled : ((p.val ^ (k + l) : ℕ) : ℤ) • (L - R) = 0 := by
    rw [← hΔ, hzero, zero_comp]
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  apply sec4k_tensor_zsmul_injective (((dpFunctor m p).obj (last.obj σ)).X r)
    (pow_pos p.property.pos _)
  have he := congrArg (fun f ↦ f.f r x) hscaled
  change ((p.val ^ (k + l) : ℕ) : ℤ) • (L.f r x - R.f r x) = 0 at he
  rw [smul_sub, sub_eq_zero] at he
  exact he

/-- Paper: Complete Lemma A.4.2.9, p. 514. The evaluations commute with the face inclusions of (A.4.2.5):
`e_{p,m,σ} ∘ ι_* = D_{p,m}(f_{i_a b}) ∘ e_{p,m,τ}`. -/
theorem evalP_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    faceHPrecStr Ch p m ι hσ ≫ evalP Ch p m σ hσ =
      evalP Ch p m τ (specialNonempty_face ι hσ) ≫
        (resC m).map ((ratCC m).map ((dpFunctor m p).map (last.map ι))) := by
  exact af346_eval_face_eq Ch p m ι hσ

end FaceEvaluation


section EvaluationBound

/- Fix an integral multiple pᵏe of the evaluation. For a uniform bound it
suffices to prove that p^(2m) c_m times that integral map takes values in
pᵏ times the completed forms. This divisibility can be checked on algebraic
coefficients. We work modulo (I,h)^m, since h∂ preserves that ideal power
and the augmentation kills it at precision m. In this quotient we can
test the δ-generators on a lattice containing I/p² and h/p². -/

open scoped Classical
open Masullo.ADII (qInt qInt_eq_sum)
local notation "Pₚ[" p "," e "]" => MvPolynomial (Fin e) (Sp p)

section
variable {M : Type} [AddCommGroup M]

private theorem af356_prime_to (p : Nat.Primes) (k : ℕ) (n : ℤ) (hn : ¬ (p.val : ℤ) ∣ n)
    (x y : M) (he : n • x = ((p.val ^ k : ℕ) : ℤ) • y) :
    ∃ z : M, x = ((p.val ^ k : ℕ) : ℤ) • z := by
  have hcop : IsCoprime n ((p.val ^ k : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact p.property.coprime_pow_of_not_dvd (fun h => hn (Int.natCast_dvd.mpr h))
  obtain ⟨a,b,hab⟩ := hcop
  refine ⟨a • y + b • x, ?_⟩
  calc
    x = (a * n + b * ((p.val ^ k : ℕ) : ℤ)) • x := by rw [hab, one_smul]
    _ = _ := by rw [add_smul, mul_smul, he, mul_smul, smul_comm a, smul_comm b, smul_add]

private theorem af356_zero_residue {R : Type} [CommRing R] [Module R M]
    (p : Nat.Primes) (k : ℕ)
    (x : AdicCompletion (Ideal.span {(p.val : R)}) M) (hx : x.val k = 0) :
    ∃ y, x = ((p.val ^ k : ℕ) : ℤ) • y := by
  let I := Ideal.span {(p.val : R)}
  have hm : x ∈ (I ^ k • ⊤ : Submodule R (AdicCompletion I M)) :=
    (AdicCompletion.pow_smul_top_eq_ker_eval (I := I) (M := M) (Submodule.fg_span_singleton _)).ge
      (LinearMap.mem_ker.mpr hx)
  simp only [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hm
  obtain ⟨y,hy⟩ := hm
  exact ⟨y, by rw [natCast_zsmul]; exact hy.symm⟩
end

section
variable (p : Nat.Primes) (m : ℕ) {d : ℕ} (I : Ideal Pₚ[p,d])
local notation "E" => envelopeAlg p I
local notation "H" => envelopeHPrec p I m
local notation "ρ" => System.of (rectSystem p E m)

private def af356_single {J : Type} (j : J) : E →ₗ[S] (J → H) :=
  let f : E →ₐ[S] H := { (ρ) with commutes' := fun _ => rfl }
  af356_insert f.toLinearMap j

private theorem af356_single_nil {J : Type} (j : J) (w : E) :
    h ^ m • af356_single p m I j w = 0 := by
  have hh : algebraMap S H (h ^ m) = 0 := by
    refine Subtype.ext (funext fun a ↦ ?_)
    change Ideal.Quotient.mk (rectIdeal p E a m) (algebraMap S E (h ^ m)) = 0
    rw [map_pow, Ideal.Quotient.eq_zero_iff_mem, rectIdeal]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  funext i
  rw [Pi.smul_apply, Algebra.smul_def, hh, zero_mul, Pi.zero_apply]

/-- For divisibility by pᵏ it suffices to approximate a form at the
single rectangular level given by continuity modulo pᵏ. -/
private theorem af356_density {J R M : Type} [Fintype J] [CommRing R]
    [AddCommGroup M] [Module R M] (k : ℕ)
    (F : (J → H) →+ AdicCompletion (Ideal.span {(p.val : R)}) M)
    (hc : ∃ a, ∀ x, (∀ j, hPrecToRect p I m a (x j) = 0) → (F x).val k = 0)
    (hs : ∀ j w, ∃ y, F (af356_single p m I j w) = ((p.val ^ k : ℕ) : ℤ) • y)
    (x : J → H) : ∃ y, F x = ((p.val ^ k : ℕ) : ℤ) • y := by
  obtain ⟨a,ha⟩ := hc
  choose w hw using fun j => Ideal.Quotient.mk_surjective (hPrecToRect p I m a (x j))
  let u : J → H := fun j => ρ (w j)
  obtain ⟨v,hv⟩ := af356_zero_residue p k _ (ha (x - u) fun j =>
    ((hPrecToRect p I m a).map_sub (x j) (u j)).trans (sub_eq_zero.mpr (hw j).symm))
  have hu : u = ∑ j, af356_single p m I j (w j) := af356_expand u
  choose y hy using fun j => hs j (w j)
  refine ⟨v + ∑ j, y j, ?_⟩
  rw [map_sub, sub_eq_iff_eq_add, hu, map_sum] at hv
  rw [hv, smul_add, Finset.smul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => hy j)
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str)
local notation "d[" hs "]" => vars Ch σ hs
local notation "I[" hs "]" => idealAt Ch p σ hs
local notation "E[" hs "]" => envelopeAlg p I[hs]
local notation "H[" hs "]" => envelopeHPrec p I[hs] m
local notation "K[" hs "]" => ideal Ch σ hs ⊔ hIdeal P[d[hs]]
local notation "ι[" hs "]" => RingHom.comp (algebraMap Pₚ[p,d[hs]] E[hs]) (AlgHom.toRingHom (toSp p d[hs]))

private theorem af356_single_bound (hσ : SpecialNonempty (last.obj σ)) {M J : Type} [AddCommGroup M] [Module S M]
    [Module.IsTorsionFree ℤ M] (j : J) (k : ℕ) (F : (J → H[hσ]) →ₗ[S] M)
    (hv : ∀ b ∈ (K[hσ]) ^ m, F (af356_single p m I[hσ] j (ι[hσ] b)) = 0)
    (hb : ∀ b, ∃ y, F (af356_single p m I[hσ] j (ι[hσ] b)) = ((p.val ^ k : ℕ) : ℤ) • y)
    (w : E[hσ]) : ∃ y, ((p.val ^ (2 * m) : ℕ) : ℤ) • F (af356_single p m I[hσ] j w) =
      ((p.val ^ k : ℕ) : ℤ) • y := by
  let f := F.comp (af356_single p m I[hσ] j)
  obtain ⟨n,hn,b,t,ht,c,hc,he⟩ := af356_represent Ch p σ hσ m w
  let x := (n : E[hσ]) * ((p.val : E[hσ]) ^ (2 * m) * w) - ι[hσ] b
  have hx : f x = 0 := by
    refine af356_cancel m _ ?_ t ht ?_
    · rw [LinearMap.comp_apply, ← map_smul, af356_single_nil, map_zero]
    · rw [← map_smul, Algebra.smul_def, show algebraMap S E[hσ] t * x = ι[hσ] c from he]
      exact hv c hc
  dsimp only [x] at hx
  rw [map_sub, sub_eq_zero, ← Nat.cast_pow, ← nsmul_eq_mul, ← zsmul_eq_mul,
    map_zsmul, map_nsmul, ← natCast_zsmul] at hx
  obtain ⟨y,hy⟩ := hb b
  exact af356_prime_to p k n hn _ y (hx.trans hy)
end

section
/-- Termwise division is unique in a torsion-free target, so it
preserves linearity and the cochain identity. -/
private theorem af356_lift {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (F : C ⟶ D) (a : ℤ) (ha : a ≠ 0)
    (ht : ∀ i, Module.IsTorsionFree ℤ (D.X i))
    (he : ∀ i (x : C.X i), ∃ y, F.f i x = a • y) :
    ∃ G : C ⟶ D, F = a • G := by
  choose g hg using he
  have hi (i) : Function.Injective (fun y : D.X i => a • y) := by
    have := ht i
    exact smul_right_injective _ ha
  let f (i) : C.X i ⟶ D.X i := ModuleCat.ofHom
    { toFun := g i
      map_add' := fun x y => hi i (by
        dsimp only
        rw [smul_add, ← hg, ← hg, ← hg, map_add])
      map_smul' := fun t x => hi i (by
        dsimp only
        rw [RingHom.id_apply, smul_comm a, ← hg, ← hg, map_smul]) }
  have hf (i) : F.f i = a • f i :=
    ModuleCat.hom_ext (LinearMap.ext (hg i))
  refine ⟨{ f := f, comm' := ?_ }, HomologicalComplex.hom_ext _ _ (fun i => hf i)⟩
  intro i j _
  have hc := F.comm i j
  rw [hf i, hf j, Preadditive.comp_zsmul, Preadditive.zsmul_comp] at hc
  exact ModuleCat.hom_ext (LinearMap.ext fun x => hi j (congrArg (fun v => v x) hc))
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str)
local notation "d[" hs "]" => vars Ch σ hs
local notation "I[" hs "]" => idealAt Ch p σ hs
local notation "E[" hs "]" => envelopeAlg p I[hs]
local notation "H[" hs "]" => envelopeHPrec p I[hs] m
local notation "ι[" hs "]" => RingHom.comp (algebraMap Pₚ[p,d[hs]] E[hs]) (AlgHom.toRingHom (toSp p d[hs]))
local notation "C[" hs "]" => primeComplex Ch p m σ hs
local notation "D" => Functor.obj (dpFunctor m p) (Functor.obj last σ)
local notation "T" => Functor.obj (resC m) D
local notation "U" => CategoryTheory.Functor.map (resC m) (ratUnitC m D)

private theorem af356_tf (r : ℕ) : Module.IsTorsionFree ℤ ((T).X r) := by
  have : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r) :=
    sec4k_forms_torsionFree (last.obj σ) m r
  exact sec4k_completion_torsionFree p

private theorem af356_tmul (M : ModuleCat.{0} (Sm m)) (x y : M) (l : ℤ)
    (ht : Module.IsTorsionFree ℤ M)
    (he : l • (x ⊗ₜ[ℤ] (taylorDenom m : ℚ)⁻¹) = y ⊗ₜ[ℤ] (1 : ℚ)) :
    (taylorDenom m : ℤ) • y = l • x := by
  apply sub_eq_zero.mp
  apply sec4k_rat_unit_injective m M
  rw [map_sub, map_zsmul, map_zsmul, sub_eq_zero]
  change (taylorDenom m : ℤ) • (y ⊗ₜ[ℤ] (1 : ℚ)) = l • (x ⊗ₜ[ℤ] (1 : ℚ))
  rw [← he, smul_comm, ← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (taylorDenom_witness.2 m).ne')]

private theorem af356_polynomial (hσ : SpecialNonempty (last.obj σ)) (k : ℕ) (G : C[hσ] ⟶ T)
    (hg : ((p.val ^ k : ℕ) : ℤ) • evalP Ch p m σ hσ = G ≫ U)
    {r : ℕ} (J : Fin r ↪o Fin d[hσ]) (b : P[d[hσ]]) :
    ∃ v : (T).X r, ((taylorDenom m : ℤ) • G).f r (af356_single p m I[hσ] J (ι[hσ] b)) =
        ((p.val ^ k : ℕ) : ℤ) • v ∧
      (b ∈ (ideal Ch σ hσ ⊔ hIdeal P[d[hσ]]) ^ m → v = 0) := by
  obtain ⟨y, hy⟩ := (taylorDenom_clears (Graph.identityChart d[hσ]) m J (rmMk _ m b)).2
  let u := (pUnitC m p ((dFunctor m).obj (last.obj σ))).f r
  let v := u (evalForm Ch m σ hσ J y)
  refine ⟨v, ?_, fun hb => ?_⟩
  · have hval := congrArg (fun f => f.f r (polyForm Ch p m σ hσ b J)) hg
    change ((p.val ^ k : ℕ) : ℤ) • (evalP Ch p m σ hσ).f r (polyForm Ch p m σ hσ b J) =
      (ratUnit m).app ((D).X r) (G.f r (polyForm Ch p m σ hσ b J)) at hval
    rw [(evalP_spec Ch p m σ hσ).1 r b J y hy.symm] at hval
    have hp : af356_single p m I[hσ] J (ι[hσ] b) = polyForm Ch p m σ hσ b J := by
      funext i
      exact af356_ite (i = J) ((rectSystem p E[hσ] m).of (ι[hσ] b) : H[hσ]) 0
    rw [hp]
    exact af356_tmul m ((D).X r) v (G.f r (polyForm Ch p m σ hσ b J))
      ((p.val ^ k : ℕ) : ℤ) (af356_tf p m σ r) hval
  · dsimp only [v]
    rw [af356_form_zero Ch m σ hσ J b hb y hy.symm (sec4k_forms_torsionFree (last.obj σ) m r), map_zero]
    rfl

private theorem af356_divisible (hσ : SpecialNonempty (last.obj σ)) (k : ℕ) (G : C[hσ] ⟶ T)
    (hg : ((p.val ^ k : ℕ) : ℤ) • evalP Ch p m σ hσ = G ≫ U)
    (hc : IsContinuousEval Ch p m σ hσ G) (r : ℕ) (x : (C[hσ]).X r) :
    ∃ y, (((p.val ^ (2 * m) : ℕ) : ℤ) • ((taylorDenom m : ℤ) • G)).f r x = ((p.val ^ k : ℕ) : ℤ) • y := by
  let F := (taylorDenom m : ℤ) • G
  let B := ((p.val ^ (2 * m) : ℕ) : ℤ) • F
  have htf := af356_tf p m σ r
  let M := ((dFunctor m).obj (last.obj σ)).X r
  refine af356_density p m I[hσ] (J := Fin r ↪o Fin d[hσ]) (R := Sm m) (M := M) k (B.f r).hom.toAddMonoidHom ?_ ?_ x
  · obtain ⟨l,hl⟩ := hc k
    refine ⟨l, fun z hz => ?_⟩
    let v : AdicCompletion (Ideal.span {(p.val : Sm m)}) M := G.f r z
    change ((p.val ^ (2 * m) : ℕ) : ℤ) • ((taylorDenom m : ℤ) • v.val k) = 0
    rw [show v.val k = 0 from hl r z hz, smul_zero, smul_zero]
  · intro J w
    refine af356_single_bound Ch p m σ hσ (M := (T).X r) J k (F.f r).hom ?_ ?_ w
    · intro b hb
      obtain ⟨v,hv,hz⟩ := af356_polynomial Ch p m σ hσ k G hg J b
      exact hv.trans (by rw [hz hb, smul_zero])
    · intro b
      obtain ⟨v,hv,_⟩ := af356_polynomial Ch p m σ hσ k G hg J b
      exact ⟨v,hv⟩

private theorem af356_integral (hσ : SpecialNonempty (last.obj σ)) :
    ∃ G : C[hσ] ⟶ T, ((p.val ^ (2 * m) : ℕ) : ℤ) • ((taylorDenom m : ℤ) • evalP Ch p m σ hσ) = G ≫ U := by
  obtain ⟨_, k, _, F, hg, hc⟩ := evalP_spec Ch p m σ hσ
  let l : ℤ := (p.val ^ k : ℕ)
  have hk := pow_pos p.property.pos k
  obtain ⟨G,hG⟩ := af356_lift (((p.val ^ (2 * m) : ℕ) : ℤ) • ((taylorDenom m : ℤ) • F)) l
    (Int.natCast_ne_zero.mpr hk.ne') (af356_tf p m σ)
    (af356_divisible Ch p m σ hσ k F hg hc)
  let f := ((p.val ^ (2 * m) : ℕ) : ℤ) • ((taylorDenom m : ℤ) • evalP Ch p m σ hσ)
  have he : l • f = l • (G ≫ U) := by
    dsimp only [f]
    rw [smul_comm l, smul_comm l (taylorDenom m : ℤ), show l • evalP Ch p m σ hσ = F ≫ U from hg,
      ← Preadditive.zsmul_comp, ← Preadditive.zsmul_comp, hG, Preadditive.zsmul_comp]
  refine ⟨G, ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun r => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply sec4k_tensor_zsmul_injective ((D).X r) hk
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom he r)) x
end

variable (Ch : Choices) (m : ℕ)

/-- Paper: Complete Lemma A.4.2.9, p. 514. The denominators are bounded at fixed precision `m`: one positive
integer `N`, depending only on `m`, clears the denominators of `e_{p,m,σ}` for every string and
every prime simultaneously. This is the bound needed to take the product over all primes before
tensoring with `ℚ` in (4.2.13). -/
theorem evalP_bounded : ∃ N : ℕ, 0 < N ∧ ∀ (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (p : Nat.Primes), ∃ e' : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ)),
      ((N : ℤ) • evalP Ch p m σ hσ = e' ≫ (resC m).map (ratUnitC m _)) := by
  refine ⟨m.factorial ^ (2 * m) * taylorDenom m,
    Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (taylorDenom_witness.2 m), ?_⟩
  intro σ hσ p
  rcases lt_or_ge m p.val with hp | hp
  · obtain ⟨_, k, hk, G, hg, _⟩ := evalP_spec Ch p m σ hσ
    rw [hk hp, pow_zero, Nat.cast_one, one_smul] at hg
    refine ⟨((m.factorial ^ (2 * m) * taylorDenom m : ℕ) : ℤ) • G, ?_⟩
    rw [hg, Preadditive.zsmul_comp]
  · obtain ⟨G,hg⟩ := af356_integral Ch p m σ hσ
    obtain ⟨u,hu⟩ := pow_dvd_pow_of_dvd (Nat.dvd_factorial p.property.pos hp) (2 * m)
    refine ⟨(u : ℤ) • G, ?_⟩
    rw [hu, mul_comm _ u, Nat.cast_mul, Nat.cast_mul, mul_smul, mul_smul,
      hg, Preadditive.zsmul_comp]

end EvaluationBound

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.13) on p. 48. The single evaluation
`e_σ : ∏_p E_{p,m}(σ) → W_m(R)`, `(b_p)_p ↦ (e_{p,m,σ}(b_p))_p`: it exists because one integer
clears the denominators at the finitely many `p ≤ m` (Lemma 4.2.8), and it is characterized by
its components in `∏_p (D_{p,m}(R) ⊗ ℚ)`: the comparison `(∏_p D_{p,m}(R)) ⊗ ℚ → ∏_p (D_{p,m}(R) ⊗ ℚ)`
is injective because each `D_{p,m}(R)` is `ℤ`-torsion-free. -/
theorem exists_evalProd (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! e : prodE m Ch σ hσ ⟶ wComplex m (last.obj σ),
      e ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (last.obj σ)) =
        Limits.Pi.map fun p ↦ evalSm m Ch p σ hσ := by
  obtain ⟨N, hN, hb⟩ := evalP_bounded Ch m
  choose integral hintegral using hb σ hσ
  choose t ht using fun p ↦ (sec4k_transpose_unique m _ _ (integral p)).exists
  have : (resC m).Additive := inferInstanceAs
    ((ModuleCat.restrictScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)).Additive
  have hclear (p : Nat.Primes) :
      t p ≫ ratUnitC m _ = (N : ℤ) • evalSm m Ch p σ hσ := by
    refine (sec4k_transpose_unique m _ _ ((N : ℤ) • evalP Ch p m σ hσ)).unique ?_ ?_
    · rw [Functor.map_comp, ← Category.assoc, ht p, hintegral p]
    · rw [Functor.map_zsmul, Preadditive.comp_zsmul, evalSm_spec]
  let D := fun p : Nat.Primes ↦ (dpFunctor m p).obj (last.obj σ)
  let E := fun p : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch p m σ hσ)
  let unit := sec4k_ratUnitWith m (N : ℚ)⁻¹
  let e : ∏ᶜ E ⟶ (ratCC m).obj (∏ᶜ D) :=
    Limits.Pi.map (f := E) (g := D) t ≫ unit.app (∏ᶜ D)
  have he : e ≫ piComparison (ratCC m) D =
      Limits.Pi.map (f := E) (g := fun p ↦ (ratCC m).obj (D p)) (fun p ↦ evalSm m Ch p σ hσ) := by
    apply Pi.hom_ext
    intro p
    have hnat : unit.app (∏ᶜ D) ≫ (ratCC m).map (Pi.π D p) =
        Pi.π D p ≫ unit.app (D p) := (unit.naturality (Pi.π D p)).symm
    simp only [e, Category.assoc, piComparison_comp_π, Limits.Pi.map_π, hnat, Limits.Pi.map_π_assoc]
    have hscaled : (N : ℤ) • (Pi.π E p ≫ t p ≫ unit.app (D p)) =
        (N : ℤ) • (Pi.π E p ≫ evalSm m Ch p σ hσ) := by
      calc
        _ = Pi.π E p ≫ t p ≫ ((N : ℤ) • unit.app (D p)) := by
          simp only [Preadditive.comp_zsmul]
        _ = _ := by
          rw [sec4k_clear_ratUnitWith m (D p) hN, hclear, Preadditive.comp_zsmul]
    ext r x
    apply sec4k_tensor_zsmul_injective ((D p).X r) hN
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hscaled r)) x
  have : Mono (piComparison (ratCC m) D) := sec4k_rat_product_mono m D fun p r ↦ by
    have : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r) :=
      sec4k_forms_torsionFree (last.obj σ) m r
    exact sec4k_completion_torsionFree p
  exact ⟨e, he, fun _ he' ↦ (cancel_mono (piComparison (ratCC m) D)).1 (he'.trans he.symm)⟩

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.13) on p. 48. The product evaluation `e_σ`. -/
def evalProd (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    prodE m Ch σ hσ ⟶ wComplex m (last.obj σ) :=
  (exists_evalProd m Ch σ hσ).exists.choose

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.13) on p. 48. `e_σ` has components `e_{p,m,σ}`. -/
theorem evalProd_spec (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    evalProd m Ch σ hσ ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (last.obj σ)) =
      Limits.Pi.map fun p ↦ evalSm m Ch p σ hσ :=
  (exists_evalProd m Ch σ hσ).exists.choose_spec

/-- Paper: Complete Definition A.4.2.10, p. 516, display (ADI 4.2.14) on p. 48. The source
`(D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ)` of the arithmetic fiber. -/
@[expose] def fiberSource (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (ratCC m).obj ((dFunctor m).obj (last.obj σ)) ⊞ prodE m Ch σ hσ

/-- Paper: Complete Definition A.4.2.10, p. 516, display (ADI 4.2.14) on p. 48. The difference `diag − e_σ`. -/
@[expose] def fiberMap (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    fiberSource m Ch σ hσ ⟶ wComplex m (last.obj σ) :=
  biprod.desc (diagW m (last.obj σ)) (-evalProd m Ch σ hσ)

/-- Paper: Complete Definition A.4.2.10, p. 516, display (ADI 4.2.14) on p. 48. The arithmetic complex
`F_m(σ) = fib(diag − e_σ)`, modeled by the mapping cocone (by definition the shifted mapping cone
`cone(diag − e_σ)[−1]`). -/
@[expose] def fiber (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  CochainComplex.mappingCocone ((extZ m).map (fiberMap m Ch σ hσ))

/-- Paper: Complete Definition A.4.2.10, p. 516. The projection from the fiber to the source
`(D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ)`. -/
@[expose] def fiberToSource (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    fiber m Ch σ hσ ⟶ (extZ m).obj (fiberSource m Ch σ hσ) :=
  CochainComplex.mappingCocone.fst ((extZ m).map (fiberMap m Ch σ hσ))

section FiberWitness

open scoped Classical

private def af346_cycleMap {n : ℕ} (K : CochainComplex (ModuleCat.{0} (Sm n)) ℕ)
    (x : K.X 0) (hx : K.d 0 1 x = 0) :
    (CochainComplex.single₀ _).obj (ModuleCat.of (Sm n) (Sm n)) ⟶ K :=
  (CochainComplex.fromSingle₀Equiv K _).symm
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton (Sm n) _ x),
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
        change K.d 0 1 (s • x) = 0
        exact ((K.d 0 1).hom.map_smul s x).trans (by rw [hx, smul_zero]))⟩

@[simp] private theorem af346_cycleMap_f_one {n : ℕ}
    (K : CochainComplex (ModuleCat.{0} (Sm n)) ℕ) (x : K.X 0) (hx : K.d 0 1 x = 0) :
    (af346_cycleMap K x hx).f 0 (1 : Sm n) = x := by
  have hf : (af346_cycleMap K x hx).f 0 =
      ModuleCat.ofHom (X := ModuleCat.of (Sm n) (Sm n))
        (LinearMap.toSpanSingleton (Sm n) _ x) :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have he := congrArg
    (fun f : ModuleCat.of (Sm n) (Sm n) ⟶ K.X 0 ↦ f (1 : Sm n)) hf
  exact he.trans (one_smul (Sm n) x)

private theorem af346_fromSingle_ext {n : ℕ} {K : CochainComplex (ModuleCat.{0} (Sm n)) ℕ}
    {f g : (CochainComplex.single₀ _).obj (ModuleCat.of (Sm n) (Sm n)) ⟶ K}
    (hfg : f.f 0 (1 : Sm n) = g.f 0 (1 : Sm n)) : f = g := by
  apply (CochainComplex.fromSingle₀Equiv K _).injective
  apply Subtype.ext
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s ↦ ?_
  change f.f 0 s = g.f 0 s
  have hx : s • (1 : Sm n) = s := mul_one s
  rw [← hx, (f.f 0).hom.map_smul, (g.f 0).hom.map_smul]
  exact congrArg (s • ·) hfg

private theorem af346_homology_zero_f_zero {n : ℕ}
    {K L : CochainComplex (ModuleCat.{0} (Sm n)) ℕ} (f : K ⟶ L)
    (hf : K.d 0 1 = 0) (hQ : DerivedCategory.Q.map ((extZ n).map f) = 0) :
    f.f 0 = 0 := by
  let e := ComplexShape.embeddingUpNat
  let F := HomologicalComplex.extendMap f e
  have hH := DerivedCategory.homologyFunctorFactors_hom_naturality F 0
  have hF : DerivedCategory.Q.map F = 0 := hQ
  rw [hF, Functor.map_zero, zero_comp] at hH
  have hh : HomologicalComplex.homologyMap F 0 = 0 :=
    (cancel_epi ((DerivedCategory.homologyFunctorFactors _ 0).hom.app _)).1
      (hH.symm.trans (comp_zero).symm)
  have hn : HomologicalComplex.homologyMap F (0 : ℤ) ≫ (L.extendHomologyIso e
      (rfl : e.f 0 = 0)).hom = (K.extendHomologyIso e (rfl : e.f 0 = 0)).hom ≫
        HomologicalComplex.homologyMap f 0 :=
    HomologicalComplex.extendHomologyIso_hom_naturality f e (rfl : e.f 0 = 0)
  rw [hh, zero_comp] at hn
  have hh' : HomologicalComplex.homologyMap f 0 = 0 :=
    (cancel_epi (K.extendHomologyIso e (rfl : e.f 0 = 0)).hom).1
      (hn.symm.trans (comp_zero).symm)
  have hc := HomologicalComplex.homologyπ_naturality f 0
  rw [hh', comp_zero] at hc
  have hcycles : HomologicalComplex.cyclesMap f 0 = 0 :=
    (cancel_mono (L.homologyπ 0)).1 (hc.symm.trans (zero_comp).symm)
  have hi := HomologicalComplex.cyclesMap_i f 0
  rw [hcycles, zero_comp] at hi
  let _ : IsIso (K.iCycles 0) :=
    K.isIso_iCycles 0 1 (by simp) hf
  exact (cancel_epi (K.iCycles 0)).1 (hi.symm.trans (comp_zero).symm)

private theorem af346_prime_unit_cycle (Ch : Choices)
    (p : Nat.Primes) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (primeComplex Ch p 1 σ hσ).d 0 1
      (polyForm Ch p 1 σ hσ 1 OrderEmbedding.ofIsEmpty) = 0 := by
  let d := vars Ch σ hσ
  let Pp := MvPolynomial (Fin d) (Sp p)
  let I := idealAt Ch p σ hσ
  have hs : primeToDenoms p ≤ nonZeroDivisors S := by
    intro s hmem
    obtain ⟨z, hz, rfl⟩ := (mem_primeToDenoms p s).mp hmem
    exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr (fun he ↦ hz (he ▸ dvd_zero _)))
  let _ : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors (Sp p) hs
  have h₀ (i : Fin d) : polyJackson p i (1 : Pp) = 0 := by
    have hh : algebraMap S Pp h ≠ 0 := by
      rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero]
      exact fun he ↦ Polynomial.X_sub_C_ne_zero (1 : ℤ)
        ((IsLocalization.injective (Sp p) hs) (he.trans (map_zero _).symm))
    have he := polyJackson_spec p i (1 : Pp)
    have hsc : scaling p i (1 : Pp) = 1 := map_one (scaling p i)
    exact (mul_eq_zero.mp (he.trans (sub_eq_zero.mpr hsc))).resolve_left
      (mul_ne_zero hh (MvPolynomial.X_ne_zero i))
  have hone (i : Fin d) : jacksonHPrec p I 1 i 1 = 0 := by
    refine Subtype.ext (funext fun a ↦ ?_)
    rw [jacksonHPrec_spec p I 1 i 1 a 1 rfl, ← (algebraMap Pp (envelopeAlg p I)).map_one,
      jackson_algebraMap, h₀, map_zero, map_zero]
    rfl
  let z : (primeComplex Ch p 1 σ hσ).X 0 := fun _ ↦ 1
  have hx : polyForm Ch p 1 σ hσ 1 OrderEmbedding.ofIsEmpty = z := by
    funext J
    have hJ : J = OrderEmbedding.ofIsEmpty := RelEmbedding.ext fun i ↦ Fin.elim0 i
    let h := (rectSystem p (envelopeAlg p I) 1).of
    let j := algebraMap Pp (envelopeAlg p I)
    have ht : (h (j (toSp p d (1 : P[d]))) : envelopeHPrec p I 1) = 1 :=
      ((h.comp j).comp (toSp p d).toRingHom).map_one
    change (if J = OrderEmbedding.ofIsEmpty then
      (h (j (toSp p d (1 : P[d]))) : envelopeHPrec p I 1) else 0) = 1
    exact (ite_eq_left hJ).trans ht
  have hd : (primeComplex Ch p 1 σ hσ).d 0 1 =
      ModuleCat.ofHom (Masullo.ADII.jacksonDifferential (jacksonHPrec p I 1) 0) :=
    CochainComplex.of_d
      (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin d) → envelopeHPrec p I 1))
      (fun b ↦ ModuleCat.ofHom (Masullo.ADII.jacksonDifferential (jacksonHPrec p I 1) b)) 0
  have he := congrArg (fun f : (primeComplex Ch p 1 σ hσ).X 0 ⟶
    (primeComplex Ch p 1 σ hσ).X 1 ↦ f z) hd
  rw [hx]
  refine he.trans (funext fun J ↦ ?_)
  change Masullo.ADII.jacksonDifferential (jacksonHPrec p I 1) 0 (fun _ ↦ 1) J = 0
  simp only [Masullo.ADII.jacksonDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply,
    hone, smul_zero, Finset.sum_const_zero]

/-- Verify equality in the rationalized product by its prime components. -/
private theorem af346_product_constant {K D : CochainComplex (ModuleCat (Sm 1)) ℕ}
    {E Dp : Nat.Primes → CochainComplex (ModuleCat (Sm 1)) ℕ}
    (a : K ⟶ (ratCC 1).obj D) (ap : ∀ p, K ⟶ E p)
    (u : ∀ p, D ⟶ Dp p) (e : ∏ᶜ E ⟶ (ratCC 1).obj (∏ᶜ Dp))
    (ep : ∀ p, E p ⟶ (ratCC 1).obj (Dp p))
    (he : e ≫ piComparison (ratCC 1) Dp = Limits.Pi.map ep)
    [Mono (piComparison (ratCC 1) Dp)]
    (ha : ∀ p, ap p ≫ ep p = a ≫ (ratCC 1).map (u p)) :
    Pi.lift ap ≫ e = a ≫ (ratCC 1).map (Pi.lift u) := by
  apply (cancel_mono (piComparison (ratCC 1) Dp)).1
  refine Pi.hom_ext _ _ fun p ↦ ?_
  have hg : e ≫ (ratCC 1).map (Pi.π Dp p) = Pi.π E p ≫ ep p := by
    rw [← piComparison_comp_π, ← Category.assoc, he, Limits.Pi.map_π]
  have hd : (ratCC 1).map (Pi.lift u) ≫ (ratCC 1).map (Pi.π Dp p) = (ratCC 1).map (u p) := by
    rw [← Functor.map_comp, Pi.lift_comp_π]
  simp only [Category.assoc, piComparison_comp_π, hg, hd, Pi.lift_comp_π_assoc, ha]

/-- A cycle in the source in the kernel of the fibre map lifts to the cocone.
Its projection can detect the lifted class on degree-zero homology. -/
private theorem af346_cocone_detect {n : ℕ}
    {K B T C : CochainComplex (ModuleCat (Sm n)) ℕ} (F : B ⟶ T) (v : K ⟶ B) (π : B ⟶ C)
    (hv : v ≫ F = 0) (hK : K.d 0 1 = 0) (h : (v ≫ π).f 0 ≠ 0) :
    ¬ IsZero (DerivedCategory.Q.obj (CochainComplex.mappingCocone ((extZ n).map F))) := by
  let φ := (extZ n).map F
  let w := CochainComplex.mappingCocone.lift φ ((extZ n).map v) 0 (by
    have hcomp : (extZ n).map v ≫ φ = 0 :=
      ((extZ n).map_comp v F).symm.trans (by rw [hv, Functor.map_zero])
    rw [CochainComplex.HomComplex.δ_zero, zero_add, hcomp,
      CochainComplex.HomComplex.Cochain.ofHom_zero])
  intro hz
  have hw : DerivedCategory.Q.map w = 0 := hz.eq_of_tgt _ _
  have hfst : w ≫ CochainComplex.mappingCocone.fst φ = (extZ n).map v :=
    CochainComplex.mappingCocone.lift_fst _ _ _ _
  have hproj : (extZ n).map (v ≫ π) =
      w ≫ CochainComplex.mappingCocone.fst φ ≫ (extZ n).map π := by
    rw [← Category.assoc, hfst, Functor.map_comp]
  have hQ : DerivedCategory.Q.map ((extZ n).map (v ≫ π)) = 0 := by
    rw [hproj, Functor.map_comp, hw, zero_comp]
  exact h (af346_homology_zero_f_zero _ hK hQ)

private theorem af346_eval_constant (Ch : Choices) (p : Nat.Primes)
    (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (evalP Ch p 1 σ hσ).f 0 (polyForm Ch p 1 σ hσ 1 OrderEmbedding.ofIsEmpty) =
      (ratC 1).map ((pUnitC 1 p ((dFunctor 1).obj (last.obj σ))).f 0)
        (exteriorPower.ιMulti (Rm (last.obj σ).ring 1) 0 (fun _ ↦ 0) ⊗ₜ[ℤ] (1 : ℚ)) := by
  let J : Fin 0 ↪o Fin (vars Ch σ hσ) := OrderEmbedding.ofIsEmpty
  have hy : rmLocOf _ 1 (1 : Rm P[vars Ch σ hσ] 1) =
      (taylorDenom 1 : RmLoc P[vars Ch σ hσ] 1) *
        taylorSetInv (Graph.identityChart (vars Ch σ hσ)) 1 J (rmLocOf _ 1 (rmMk _ 1 1)) := by
    simp [taylorDenom, taylorSetInv]
  have hq : ((taylorDenom 1 : ℕ) : ℚ)⁻¹ = 1 := by simp [taylorDenom]
  let A := Rm (last.obj σ).ring 1
  have hv : evalForm Ch 1 σ hσ J 1 = exteriorPower.ιMulti A 0 (fun _ ↦ 0) := by
    let wedge := exteriorPower.ιMulti A 0 fun j ↦
      KaehlerDifferential.D (Sm 1) A (rmMap (aug Ch σ hσ) 1 (rmMk _ 1 (MvPolynomial.X (J j))))
    let coeff := (show A from rmMap (aug Ch σ hσ) 1 1)
    have hcoeff : coeff = 1 := (rmMap (aug Ch σ hσ) 1).map_one
    change LinearMap.toSpanSingleton A _ wedge coeff = _
    rw [hcoeff, LinearMap.toSpanSingleton_apply_one]
    exact congrArg (exteriorPower.ιMulti A 0 : (Fin 0 → Ω[A⁄Sm 1]) → _) (funext fun j ↦ Fin.elim0 j)
  change (evalP Ch p 1 σ hσ).f 0 (polyForm Ch p 1 σ hσ 1 J) = _
  rw [(evalP_spec Ch p 1 σ hσ).1 0 1 J 1 hy, hv, hq]

end FiberWitness

/-- Paper: Complete Definition A.4.2.10, p. 516. Non-vacuity: for the singleton string of the polynomial line
the arithmetic fiber at precision `h` is not acyclic (it computes `L₁ = q-Ω/h`). -/
theorem fiber_witness : ∃ (R : AffObj) (hR : SpecialNonempty (last.obj (singleton R))),
    ¬ IsZero (DerivedCategory.Q.obj (fiber 1 Ch (singleton R) hR)) := by
  let R : AffObj := ⟨CommAlgCat.of S P[1], ⟨1, ⟨Graph.identityChart 1⟩⟩⟩
  let σ := singleton R
  have hσ : SpecialNonempty (last.obj σ) := sec4k_line_special
  refine ⟨R, hσ, ?_⟩
  let D := (dFunctor 1).obj (last.obj σ)
  let ΩR := Ω[Rm P[1] 1⁄Sm 1]
  let ω : D.X 0 := (exteriorPower.ιMulti (Rm P[1] 1) 0 (fun _ ↦ (0 : ΩR)) :
    ⋀[Rm P[1] 1]^0 ΩR)
  have hω : D.d 0 1 ω = 0 := by
    have hd := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D
      (A := Sm 1) (B := Rm P[1] 1) 0 (fun _ : Fin 1 ↦ 1)
    simp only [one_smul, Derivation.map_one_eq_zero] at hd
    have hz : (exteriorPower.ιMulti (Rm P[1] 1) 1 fun _ ↦ (0 : ΩR)) = 0 :=
      (exteriorPower.ιMulti (Rm P[1] 1) 1).map_coord_zero (i := 0) rfl
    exact hd.trans hz
  let K := (CochainComplex.single₀ _).obj (ModuleCat.of (Sm 1) (Sm 1))
  let a : K ⟶ (ratCC 1).obj D := af346_cycleMap D ω hω ≫ ratUnitC 1 D
  let B := fun p : Nat.Primes ↦ primeComplex Ch p 1 σ hσ
  let E := fun p ↦ (toSmC 1).obj (B p)
  let Dp := fun p : Nat.Primes ↦ ((pCompletion 1 p).mapHomologicalComplex (.up ℕ)).obj D
  let b (p : Nat.Primes) : (B p).X 0 := polyForm Ch p 1 σ hσ 1 OrderEmbedding.ofIsEmpty
  let u := fun p : Nat.Primes ↦ toSmUnitC 1 (B p)
  have hc (p : Nat.Primes) : (E p).d 0 1 ((u p).f 0 (b p)) = 0 := by
    have hx := congrArg (fun f : (B p).X 0 ⟶ ((resC 1).obj (E p)).X 1 ↦ f (b p))
      ((u p).comm 0 1)
    change (u p).f 1 ((B p).d 0 1 (b p)) = _ at hx
    rw [af346_prime_unit_cycle Ch p σ hσ, map_zero] at hx
    exact hx.symm
  let ap (p : Nat.Primes) : K ⟶ E p := af346_cycleMap (E p) ((u p).f 0 (b p)) (hc p)
  let aE : K ⟶ ∏ᶜ E := Pi.lift ap
  let eProd : ∏ᶜ E ⟶ (ratCC 1).obj (∏ᶜ Dp) := evalProd 1 Ch σ hσ
  let diag : (ratCC 1).obj D ⟶ (ratCC 1).obj (∏ᶜ Dp) := diagW 1 (last.obj σ)
  have ha (p : Nat.Primes) : ap p ≫ evalSm 1 Ch p σ hσ =
      a ≫ (ratCC 1).map (pUnitC 1 p D) := by
    apply af346_fromSingle_ext
    have he := congrArg (fun f ↦ f.f 0 (b p)) (evalSm_spec 1 Ch p σ hσ)
    change (evalSm 1 Ch p σ hσ).f 0 ((u p).f 0 (b p)) = _ at he
    change (evalSm 1 Ch p σ hσ).f 0 ((ap p).f 0 (1 : Sm 1)) = _
    rw [show (ap p).f 0 (1 : Sm 1) = (u p).f 0 (b p) from af346_cycleMap_f_one _ _ _]
    refine he.trans ?_
    change (evalP Ch p 1 σ hσ).f 0 (polyForm Ch p 1 σ hσ 1 OrderEmbedding.ofIsEmpty) =
      (ratC 1).map ((pUnitC 1 p D).f 0) ((af346_cycleMap D ω hω).f 0 (1 : Sm 1) ⊗ₜ[ℤ] (1 : ℚ))
    rw [af346_eval_constant, af346_cycleMap_f_one]
    rfl
  let hmono : Mono (piComparison (ratCC 1) Dp) :=
    sec4k_rat_product_mono 1 _ fun p r ↦ by
      have : Module.IsTorsionFree ℤ (D.X r) := sec4k_forms_torsionFree (last.obj σ) 1 r
      exact sec4k_completion_torsionFree p
  have hdiag : aE ≫ eProd = a ≫ diag :=
    @af346_product_constant _ _ E Dp a ap (fun p ↦ pUnitC 1 p D) eProd
      (fun p ↦ evalSm 1 Ch p σ hσ) (evalProd_spec 1 Ch σ hσ) hmono ha
  let v : K ⟶ fiberSource 1 Ch σ hσ := biprod.lift a aE
  have hv : v ≫ fiberMap 1 Ch σ hσ = 0 := by
    change biprod.lift a aE ≫ biprod.desc diag (-eProd) = 0
    rw [biprod.lift_desc, Preadditive.comp_neg, hdiag, add_neg_cancel]
  let π : fiberSource 1 Ch σ hσ ⟶ (ratCC 1).obj D := biprod.fst
  have hproj : v ≫ π = a := biprod.lift_fst _ _
  refine af346_cocone_detect (fiberMap 1 Ch σ hσ) v π hv
    (HomologicalComplex.single_obj_d _ _ _ 0 1) ?_
  rw [hproj]
  intro hzero
  have hωrat : (ratUnit 1).app (D.X 0) ω = 0 := by
    have he := congrArg (fun f : K.X 0 ⟶ ((ratCC 1).obj D).X 0 ↦ f (1 : Sm 1)) hzero
    change (ratUnit 1).app (D.X 0) ((af346_cycleMap D ω hω).f 0 (1 : Sm 1)) = 0 at he
    exact (congrArg ((ratUnit 1).app (D.X 0)) (af346_cycleMap_f_one D ω hω).symm).trans he
  have : Module.IsTorsionFree ℤ (D.X 0) := sec4k_forms_torsionFree (last.obj σ) 1 0
  have hωzero := sec4k_rat_unit_injective 1 (D.X 0) ω hωrat
  obtain ⟨lam, hlam⟩ := sec4k_line_lam
  exact one_ne_zero ((hlam _).symm.trans ((congrArg lam hωzero).trans lam.map_zero))

end Fiber

/-! ### Lemma 4.2.10: strict maps of arithmetic fibers -/

section Strict

variable (m : ℕ) (Ch : Choices)

/-- Paper: Complete Lemma A.4.2.11, p. 516. A face inclusion `ι : τ ↪ σ` acts on the source of the fiber by
ordinary pullback along the map of last algebras on the rational entry and by the maps of
primewise graphs on the primewise entries. -/
@[expose] def faceSource {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    fiberSource m Ch τ (specialNonempty_face ι hσ) ⟶ fiberSource m Ch σ hσ :=
  biprod.map ((ratCC m).map ((dFunctor m).map (last.map ι)))
    (Limits.Pi.map fun p ↦ (toSmC m).map (faceHPrecStr Ch p m ι hσ))

/-- Paper: Complete Lemma A.4.2.11, p. 516. A face inclusion acts on the common target `W_m` by the map of
last algebras. -/
@[expose] def faceW {τ σ : Str} (ι : τ ⟶ σ) :
    wComplex m (last.obj τ) ⟶ wComplex m (last.obj σ) :=
  (ratCC m).map (Limits.Pi.map fun p ↦ (dpFunctor m p).map (last.map ι))

section Sec4kFiberMapFace

private theorem sec4k_pUnitC_naturality (m : ℕ) (p : Nat.Primes)
    {K L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : K ⟶ L) :
    pUnitC m p K ≫ ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map φ = φ ≫ pUnitC m p L := by
  ext r : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ AdicCompletion.map_of _ _ x)

private theorem sec4k_lift_map {m : ℕ} {X Y : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    {A B : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (u : ∀ p, A ⟶ X p) (v : ∀ p, B ⟶ Y p)
    (g : ∀ p, X p ⟶ Y p) (φ : A ⟶ B) (h : ∀ p, u p ≫ g p = φ ≫ v p) :
    (ratCC m).map (Pi.lift u) ≫ (ratCC m).map (Limits.Pi.map g) =
      (ratCC m).map φ ≫ (ratCC m).map (Pi.lift v) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  refine Pi.hom_ext _ _ fun p ↦ ?_
  simp [h]

private theorem sec4k_transpose_natural (m : ℕ) {K K' : CochainComplex (ModuleCat.{0} S) ℕ}
    {L L' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : K ⟶ K') (ψ : L ⟶ L')
    (e : (toSmC m).obj K ⟶ L) (e' : (toSmC m).obj K' ⟶ L') (g : K ⟶ (resC m).obj L)
    (g' : K' ⟶ (resC m).obj L') (he : toSmUnitC m K ≫ (resC m).map e = g)
    (he' : toSmUnitC m K' ≫ (resC m).map e' = g') (hg : φ ≫ g' = g ≫ (resC m).map ψ) :
    (toSmC m).map φ ≫ e' = e ≫ ψ := by
  have hnat : toSmUnitC m K ≫ (resC m).map ((toSmC m).map φ) = φ ≫ toSmUnitC m K' := by
    ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.naturality
      (φ.f r)).symm
  refine (sec4k_transpose_unique m _ _ (φ ≫ g')).unique ?_ ?_
  · rw [Functor.map_comp, ← Category.assoc, hnat, Category.assoc, he']
  · rw [Functor.map_comp, ← Category.assoc, he, hg]

private theorem sec4k_prod_cancel {m : ℕ}
    {X Y E E' : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (e : ∏ᶜ E ⟶ (ratCC m).obj (∏ᶜ X)) (e' : ∏ᶜ E' ⟶ (ratCC m).obj (∏ᶜ Y))
    (g : ∀ p, X p ⟶ Y p) (b : ∀ p, E p ⟶ E' p) (s : ∀ p, E p ⟶ (ratCC m).obj (X p))
    (s' : ∀ p, E' p ⟶ (ratCC m).obj (Y p))
    (he : e ≫ piComparison (ratCC m) X = Limits.Pi.map s)
    (he' : e' ≫ piComparison (ratCC m) Y = Limits.Pi.map s')
    (hs : ∀ p, b p ≫ s' p = s p ≫ (ratCC m).map (g p))
    (hmono : Mono (piComparison (ratCC m) Y)) :
    e ≫ (ratCC m).map (Limits.Pi.map g) = Limits.Pi.map b ≫ e' := by
  have hnat : (ratCC m).map (Limits.Pi.map g) ≫ piComparison (ratCC m) Y =
      piComparison (ratCC m) X ≫ Limits.Pi.map fun p ↦ (ratCC m).map (g p) := by
    refine Pi.hom_ext _ _ fun p ↦ ?_
    simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π, piComparison_comp_π_assoc,
      ← Functor.map_comp]
  rw [← cancel_mono (piComparison (ratCC m) Y), Category.assoc, Category.assoc, hnat, he',
    ← Category.assoc, he, Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
  exact congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ (hs p).symm)

private theorem sec4k_biprod_square {m : ℕ} {A A' E E' W W' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (d : A ⟶ W) (d' : A' ⟶ W') (e : E ⟶ W) (e' : E' ⟶ W') (a : A ⟶ A') (b : E ⟶ E') (w : W ⟶ W')
    (h1 : d ≫ w = a ≫ d') (h2 : e ≫ w = b ≫ e') :
    (extZ m).map (biprod.desc d (-e)) ≫ (extZ m).map w =
      (extZ m).map (biprod.map a b) ≫ (extZ m).map (biprod.desc d' (-e')) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply biprod.hom_ext' <;>
    simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_map_assoc,
      biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc, Preadditive.neg_comp,
      Preadditive.comp_neg, h1, h2]

/-- Compiled reduction of `fiberMap_face` (Lemma 4.2.10) to injectivity of the comparison
`(∏_p D_{p,m}(R)) ⊗ ℚ → ∏_p (D_{p,m}(R) ⊗ ℚ)` at the last algebra of `σ`. -/
private theorem sec4k_fiberMap_face_of_mono (m : ℕ) (Ch : Choices) {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ))
    (hmono : Mono (piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (last.obj σ)))) :
    (extZ m).map (fiberMap m Ch τ (specialNonempty_face ι hσ)) ≫ (extZ m).map (faceW m ι) =
      (extZ m).map (faceSource m Ch ι hσ) ≫ (extZ m).map (fiberMap m Ch σ hσ) :=
  sec4k_biprod_square _ _ _ _ _ _ _
    (sec4k_lift_map _ _ _ _ fun p ↦
      sec4k_pUnitC_naturality m p ((dFunctor m).map (last.map ι)))
    (sec4k_prod_cancel _ _ _ _ _ _ (evalProd_spec m Ch τ (specialNonempty_face ι hσ))
      (evalProd_spec m Ch σ hσ)
      (fun p ↦ sec4k_transpose_natural m (faceHPrecStr Ch p m ι hσ)
        ((ratCC m).map ((dpFunctor m p).map (last.map ι)))
        (evalSm m Ch p τ (specialNonempty_face ι hσ)) (evalSm m Ch p σ hσ) _ _
        (evalSm_spec m Ch p τ (specialNonempty_face ι hσ)) (evalSm_spec m Ch p σ hσ)
        (evalP_face Ch p m ι hσ))
      hmono)

end Sec4kFiberMapFace

/-- Paper: Complete Lemma A.4.2.11, p. 516. Each face inclusion commutes strictly with the two arrows into
`W_m`, using Lemma 4.2.8 (`evalP_face`). -/
theorem fiberMap_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    (extZ m).map (fiberMap m Ch τ (specialNonempty_face ι hσ)) ≫ (extZ m).map (faceW m ι) =
      (extZ m).map (faceSource m Ch ι hσ) ≫ (extZ m).map (fiberMap m Ch σ hσ) := by
  refine sec4k_fiberMap_face_of_mono m Ch ι hσ (sec4k_rat_product_mono m _ ?_)
  intro p r
  have : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r) :=
    sec4k_forms_torsionFree (last.obj σ) m r
  exact sec4k_completion_torsionFree p

/-- Paper: Complete Lemma A.4.2.11, p. 516. The cochain map of fibers `F_m(τ) → F_m(σ)` induced by a face
inclusion, by taking the shifted cone of the commutative square. -/
@[expose] def faceFiber {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    fiber m Ch τ (specialNonempty_face ι hσ) ⟶ fiber m Ch σ hσ :=
  (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map _ _
    ((extZ m).map (faceSource m Ch ι hσ)) ((extZ m).map (faceW m ι)) (fiberMap_face m Ch ι hσ))

section Sec4kFaceFiber

private theorem sec4k_cone_map_congr {m : ℕ} {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₁ ≫ b' = a' ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b comm =
      CochainComplex.mappingCone.map φ₁ φ₂ a' b' comm' := by
  subst ha hb
  rfl

private theorem sec4k_biprod_map_id {m : ℕ} (X Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) :
    biprod.map (𝟙 X) (𝟙 Y) = 𝟙 (X ⊞ Y) := by
  apply biprod.hom_ext' <;> simp

private theorem sec4k_biprod_map_comp {m : ℕ} {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    biprod.map (f ≫ f') (g ≫ g') = biprod.map f g ≫ biprod.map f' g' := by
  apply biprod.hom_ext' <;> simp

private theorem sec4k_faceSource_id (m : ℕ) (Ch : Choices) (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) : faceSource m Ch (𝟙 σ) hσ = 𝟙 _ := by
  have h1 : (ratCC m).map ((dFunctor m).map (last.map (𝟙 σ))) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have h2 : (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (faceHPrecStr Ch p m (𝟙 σ) hσ)) =
      𝟙 (prodE m Ch σ hσ) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦
      (congrArg (toSmC m).map (faceHPrecStr_id Ch p m σ hσ)).trans ((toSmC m).map_id _))).trans
      Limits.Pi.map_id
  exact (congrArg₂ biprod.map h1 h2).trans (sec4k_biprod_map_id _ _)

private theorem sec4k_faceW_id (m : ℕ) (σ : Str) : faceW m (𝟙 σ) = 𝟙 _ := by
  have h : (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (last.map (𝟙 σ))) =
      𝟙 (prodD m (last.obj σ)) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])).trans Limits.Pi.map_id
  exact (congrArg (ratCC m).map h).trans ((ratCC m).map_id _)

private theorem sec4k_faceSource_comp (m : ℕ) (Ch : Choices) {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) :
    faceSource m Ch (ι ≫ κ) hσ =
      faceSource m Ch ι (specialNonempty_face κ hσ) ≫ faceSource m Ch κ hσ := by
  have h1 : (ratCC m).map ((dFunctor m).map (last.map (ι ≫ κ))) =
      (ratCC m).map ((dFunctor m).map (last.map ι)) ≫
        (ratCC m).map ((dFunctor m).map (last.map κ)) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
  have h2 : (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (faceHPrecStr Ch p m (ι ≫ κ) hσ)) =
      (Limits.Pi.map fun p : Nat.Primes ↦
        (toSmC m).map (faceHPrecStr Ch p m ι (specialNonempty_face κ hσ))) ≫
      (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (faceHPrecStr Ch p m κ hσ)) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦
      (congrArg (toSmC m).map (faceHPrecStr_comp Ch p m ι κ hσ)).trans
        ((toSmC m).map_comp _ _))).trans (Limits.Pi.map_comp_map _ _).symm
  exact (congrArg₂ biprod.map h1 h2).trans (sec4k_biprod_map_comp _ _ _ _)

private theorem sec4k_faceW_comp (m : ℕ) {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ) :
    faceW m (ι ≫ κ) = faceW m ι ≫ faceW m κ := by
  have h : (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (last.map (ι ≫ κ))) =
      (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (last.map ι)) ≫
        (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (last.map κ)) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp])).trans
      (Limits.Pi.map_comp_map _ _).symm
  exact (congrArg (ratCC m).map h).trans ((ratCC m).map_comp _ _)

end Sec4kFaceFiber

/-- Paper: Complete Lemma A.4.2.11, p. 516. The face maps of fibers respect composition on cochains. -/
theorem faceFiber_comp {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    faceFiber m Ch (ι ≫ κ) hσ = faceFiber m Ch ι (specialNonempty_face κ hσ) ≫ faceFiber m Ch κ hσ := by
  have ha : (extZ m).map (faceSource m Ch (ι ≫ κ) hσ) =
      (extZ m).map (faceSource m Ch ι (specialNonempty_face κ hσ)) ≫
        (extZ m).map (faceSource m Ch κ hσ) :=
    (congrArg (extZ m).map (sec4k_faceSource_comp m Ch ι κ hσ)).trans ((extZ m).map_comp _ _)
  have hb : (extZ m).map (faceW m (ι ≫ κ)) = (extZ m).map (faceW m ι) ≫ (extZ m).map (faceW m κ) :=
    (congrArg (extZ m).map (sec4k_faceW_comp m ι κ)).trans ((extZ m).map_comp _ _)
  have h := CochainComplex.mappingCone.map_comp _ _ _ _ _
    (fiberMap_face m Ch ι (specialNonempty_face κ hσ)) _ _ (fiberMap_face m Ch κ hσ)
  exact (congrArg (shiftFunctor _ (-1 : ℤ)).map
    ((sec4k_cone_map_congr _ _ ha hb _ _).trans h)).trans ((shiftFunctor _ (-1 : ℤ)).map_comp _ _)

/-- Paper: Complete Lemma A.4.2.11, p. 516. The identity face acts by the identity. -/
theorem faceFiber_id (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    faceFiber m Ch (𝟙 σ) hσ = 𝟙 _ := by
  have ha : (extZ m).map (faceSource m Ch (𝟙 σ) hσ) = 𝟙 _ :=
    (congrArg (extZ m).map (sec4k_faceSource_id m Ch σ hσ)).trans ((extZ m).map_id _)
  have hb : (extZ m).map (faceW m (𝟙 σ)) = 𝟙 _ :=
    (congrArg (extZ m).map (sec4k_faceW_id m σ)).trans ((extZ m).map_id _)
  have h := CochainComplex.mappingCone.map_id ((extZ m).map (fiberMap m Ch σ hσ))
  exact (congrArg (shiftFunctor _ (-1 : ℤ)).map
    ((sec4k_cone_map_congr _ _ ha hb _ _).trans h)).trans ((shiftFunctor _ (-1 : ℤ)).map_id _)

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (A.4.2.15). The assignment `σ ↦ F_m(σ)`, with the zero
complex on strings whose last special fiber is empty (Lemma 4.2.4), is a functor
`𝒟 → Ch(S_m)` whose face maps are `faceFiber`. -/
theorem exists_fiberFunctor : ∃ (F : Str ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ)
    (hobj : ∀ σ (hσ : SpecialNonempty (last.obj σ)), F.obj σ = fiber m Ch σ hσ),
    (∀ σ, ¬ SpecialNonempty (last.obj σ) → IsZero (F.obj σ)) ∧
      ∀ {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)),
        F.map ι = eqToHom (hobj τ (specialNonempty_face ι hσ)) ≫ faceFiber m Ch ι hσ ≫
          eqToHom (hobj σ hσ).symm := by
  classical
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := CochainComplex (ModuleCat.{0} (Sm m)) ℤ)
  let obj : Str → CochainComplex (ModuleCat.{0} (Sm m)) ℤ := fun σ ↦
    if hσ : SpecialNonempty (last.obj σ) then fiber m Ch σ hσ else Z
  have hobj : ∀ σ (hσ : SpecialNonempty (last.obj σ)), obj σ = fiber m Ch σ hσ :=
    fun σ hσ ↦ by simp only [obj, hσ, ↓reduceDIte]
  have hzero : ∀ σ, ¬ SpecialNonempty (last.obj σ) → IsZero (obj σ) := fun σ hσ ↦ by
    have h0 : obj σ = Z := by simp only [obj, hσ, ↓reduceDIte]
    rw [h0]
    exact hZ
  let map : ∀ {τ σ : Str} (ι : τ ⟶ σ), obj τ ⟶ obj σ := fun {τ σ} ι ↦
    if hσ : SpecialNonempty (last.obj σ) then
      eqToHom (hobj τ (specialNonempty_face ι hσ)) ≫ faceFiber m Ch ι hσ ≫
        eqToHom (hobj σ hσ).symm
    else 0
  have hmap : ∀ {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)),
      map ι = eqToHom (hobj τ (specialNonempty_face ι hσ)) ≫ faceFiber m Ch ι hσ ≫
        eqToHom (hobj σ hσ).symm := fun ι hσ ↦ by simp only [map, hσ, ↓reduceDIte]
  refine ⟨{ obj := obj, map := map, map_id := ?_, map_comp := ?_ }, hobj, hzero, hmap⟩
  · intro σ
    by_cases hσ : SpecialNonempty (last.obj σ)
    · rw [hmap (𝟙 σ) hσ, faceFiber_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · exact (hzero σ hσ).eq_of_src _ _
  · intro ρ τ σ ι κ
    by_cases hσ : SpecialNonempty (last.obj σ)
    · rw [hmap (ι ≫ κ) hσ, hmap κ hσ, hmap ι (specialNonempty_face κ hσ),
        faceFiber_comp m Ch ι κ hσ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · exact (hzero σ hσ).eq_of_tgt _ _

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (A.4.2.15). The strict diagram `𝒟 → Ch(S_m)`. -/
def fiberFunctor : Str ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  (exists_fiberFunctor m Ch).choose

/-- Paper: Complete Lemma A.4.2.11, p. 516. `fiberFunctor` takes the value `F_m(σ)` on every string with
nonempty last special fiber. -/
theorem fiberFunctor_obj (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (fiberFunctor m Ch).obj σ = fiber m Ch σ hσ :=
  (exists_fiberFunctor m Ch).choose_spec.choose σ hσ

/-- Paper: Complete Lemma A.4.2.11, p. 516, with Lemma 4.2.4. `fiberFunctor` vanishes on strings with empty
last special fiber. -/
theorem isZero_fiberFunctor (σ : Str) (hσ : ¬ SpecialNonempty (last.obj σ)) :
    IsZero ((fiberFunctor m Ch).obj σ) :=
  (exists_fiberFunctor m Ch).choose_spec.choose_spec.1 σ hσ

/-- Paper: Complete Lemma A.4.2.11, p. 516. The maps of `fiberFunctor` are the face maps of fibers. -/
theorem fiberFunctor_map {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    (fiberFunctor m Ch).map ι =
      eqToHom (fiberFunctor_obj m Ch τ (specialNonempty_face ι hσ)) ≫ faceFiber m Ch ι hσ ≫
        eqToHom (fiberFunctor_obj m Ch σ hσ).symm :=
  (exists_fiberFunctor m Ch).choose_spec.choose_spec.2 ι hσ

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (A.4.2.15). The composite with localization,
`𝒟 → Ch(S_m) → D(S_m)`.
Deviation: the printed target is the derived `∞`-category `D_∞(S_m)` reached through nerves; we
record the image in the derived category (see the file header). -/
@[expose] def arithDiagram : Str ⥤ DerivedCategory (ModuleCat.{0} (Sm m)) :=
  fiberFunctor m Ch ⋙ DerivedCategory.Q

-- Lemma 4.2.10 also asserts compatibility with reduction from `m + 1` to `m`; the transition
-- `fiberStep : fiberFunctor (m + 1) ⟶ fiberFunctor m ⋙ resStepZ m` is constructed in `Sec4l` at
-- the cochain level, from the reductions of the three entries of the fiber (4.2.14).

end Strict

end Masullo.ADI.AffineDiagram
