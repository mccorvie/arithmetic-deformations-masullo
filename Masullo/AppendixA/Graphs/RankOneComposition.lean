module

public import Masullo.AppendixA.Graphs.JacksonMaps
import Masullo.AppendixA.Graphs.RankOneComposition_Imports

/-! Complete, Appendix A.

ADI v1, §3.3. The translated third edge and rank-one graph comparisons. -/

public section
noncomputable section
namespace Masullo.ADI.Graph
open CategoryTheory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {d e k : ℕ} (a : Fin e → MvPolynomial (Fin d) (Polynomial ℤ))

section

variable {K L M : CochainComplex (ModuleCat.{0} S) ℕ}

/-- `Q ∘ extend` inverts quasi-isomorphisms of ℕ-indexed complexes. -/
private theorem isIso_Q_extendMap (φ : K ⟶ L) [QuasiIso φ] :
    IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)) := by
  have : QuasiIso (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff φ _).mpr inferInstance
  infer_instance

/-- `Q ∘ extend` is functorial. -/
private theorem Q_extendMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    DerivedCategory.Q.map (HomologicalComplex.extendMap (φ ≫ ψ) ComplexShape.embeddingUpNat) =
      DerivedCategory.Q.map (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat) ≫
        DerivedCategory.Q.map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat) := by
  rw [HomologicalComplex.extendMap_comp, Functor.map_comp]

end

section

/-- The h-adic ideal of the polynomial line is proper (specialize `q ↦ 1`, `X ↦ 0`). -/
private theorem hIdeal_line_ne_top : hIdeal P[1] ≠ ⊤ := by
  intro htop
  let φ : P[1] →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  have hφ : φ (algebraMap S P[1] Masullo.ADII.h) = 0 := by
    simp [φ, Masullo.ADII.h]
  have h1 : (1 : P[1]) ∈ hIdeal P[1] := htop ▸ Submodule.mem_top
  rw [hIdeal, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg φ hc
  rw [map_mul, hφ, zero_mul, map_one] at this
  exact one_ne_zero this

/-- The h-adic completion of the polynomial line is nonzero. -/
private theorem completion_line_one_ne_zero : (1 : AdicCompletion (hIdeal P[1]) P[1]) ≠ 0 := by
  intro h1
  have := congrArg (AdicCompletion.evalOneₐ (hIdeal P[1])) h1
  rw [map_one, map_zero] at this
  exact hIdeal_line_ne_top (Ideal.Quotient.zero_eq_one_iff.mp this.symm)

/-- A Jackson derivative kills the constant `1`. -/
private theorem chart_jackson_one {C B : Type*} [CommRing C] [Algebra S C] [CommRing B]
    [Algebra C B] [Algebra S B] {d : ℕ} (g : Chart C B d) (i : Fin d) : g.jackson i 1 = 0 := by
  have := g.jackson_mul i 1 1
  rw [mul_one, map_one (g.scaling i), mul_one, one_mul] at this
  exact left_eq_add.mp this

/-- The constant `1` is a nonzero degree-zero cocycle, so the line complex is not zero in `D(S)`. -/
private theorem not_isZero_Q_identityChart_one :
    ¬ Limits.IsZero (DerivedCategory.Q.obj
      ((identityChart 1).complex.extend ComplexShape.embeddingUpNat)) := by
  intro hz
  let K := (identityChart 1).complex
  have h1 : Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} S) 0).obj
      (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))) :=
    Functor.map_isZero _ hz
  have h2 : Limits.IsZero ((K.extend ComplexShape.embeddingUpNat).homology 0) :=
    h1.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} S) 0).app _).symm
  have h3 : Limits.IsZero (K.homology 0) :=
    h2.of_iso (K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).symm
  have h4 : (K.sc' 0 0 1).Exact :=
    (K.exactAt_iff' 0 0 1 CochainComplex.prev_nat_zero (by simp)).mp
      ((K.exactAt_iff_isZero_homology 0).mpr h3)
  rw [ShortComplex.moduleCat_exact_iff] at h4
  have hd : ∀ ω, (ConcreteCategory.hom (K.d 0 1)) ω = (identityChart 1).differential 0 ω :=
    fun ω ↦ rfl
  have hf : K.d 0 0 = 0 := K.shape 0 0 (by simp)
  obtain ⟨x, hx⟩ := h4 (fun _ ↦ 1) ((hd (fun _ ↦ 1)).trans (funext fun J ↦ by
    rw [Chart.differential_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [chart_jackson_one, smul_zero]))
  have hx' : (ConcreteCategory.hom (K.d 0 0)) x = fun _ ↦ 1 := hx
  rw [hf] at hx'
  exact completion_line_one_ne_zero (congrFun hx' (OrderEmbedding.ofIsEmpty)).symm

end

/-- Paper: Complete Lemma A.3.2.4, p. 470. The derived graph morphism composed with the base
inclusion gives the other factor inclusion. -/
theorem pullback_spec :
    let Q := DerivedCategory.Q (C := ModuleCat.{0} S)
    let emb := ComplexShape.embeddingUpNat
    pullback a ≫ Q.map (HomologicalComplex.extendMap (iX a) emb) =
      Q.map (HomologicalComplex.extendMap (iY a) emb) :=
  pullback_comp_iX a

-- The forward-dependent Lemma 3.3.20 is in the unimported leaf Sec3w.

section

open TauCeti
open Masullo.ADII (h qInt)

local notation "L[" A "]" => Localization (scalarDenoms A)

private theorem roc349_denoms {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (φ : A →ₐ[S] B) :
    scalarDenoms A ≤ (scalarDenoms B).comap φ.toRingHom := by
  rw [scalarDenoms]
  apply Submonoid.closure_le.mpr
  rintro _ ⟨i, rfl⟩
  exact show φ (algebraMap S A (qInt (i + 1))) ∈ scalarDenoms B from
    φ.commutes (qInt (i + 1)) ▸ (Submonoid.subset_closure (Set.mem_range_self i))

private def roc349_loc {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (φ : A →ₐ[S] B) : L[A] →+* L[B] :=
  IsLocalization.map L[B] φ.toRingHom (roc349_denoms φ)

private theorem roc349_loc_alg {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (φ : A →ₐ[S] B) (x : A) :
    roc349_loc φ (algebraMap A L[A] x) = algebraMap B L[B] (φ x) :=
  IsLocalization.map_eq _ _

private theorem roc349_line_power_map {A B R T : Type*} [CommRing A] [CommRing B]
    [CommRing R] [CommRing T] [Algebra S A] [Algebra S B] [Algebra S R] [Algebra S T]
    (U : Presentation A R) (V : Presentation B T) (φ : A →ₐ[S] B) (x y : A)
    (hx : U.lambda.IsLine x) (hy : U.lambda.IsLine y)
    (hx' : V.lambda.IsLine (φ x)) (hy' : V.lambda.IsLine (φ y)) (n : ℕ) :
    roc349_loc φ (U.power n (algebraMap A L[A] (y - x))) =
      V.power n (algebraMap B L[B] (φ y - φ x)) := by
  apply (factorial_unit B n).mul_left_cancel
  have hU := congrArg (roc349_loc φ) (U.power_sub_lines x y hx hy n)
  rw [V.power_sub_lines _ _ hx' hy']
  simpa only [map_mul, map_prod, roc349_loc_alg, map_sub, map_pow, AlgHom.commutes] using hU

private theorem roc349_line_product {A R : Type*} [CommRing A] [CommRing R]
    [Algebra S A] [Algebra S R] (U : Presentation A R) (x y : A)
    (hx : U.lambda.IsLine x) (hy : U.lambda.IsLine y) (i j : ℕ) :
    let E := fun n ↦ U.power n (algebraMap A L[A] (y - x))
    E i * E j = ∑ l ∈ Finset.range (min i j + 1),
      algebraMap A L[A] ((algebraMap S A h * x) ^ l *
        algebraMap S A (Polynomial.X ^ (l.choose 2) * gaussian (i+j-l) l *
          gaussian (i+j-2*l) (i-l))) * E (i+j-l) := by
  intro E
  let t : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0
  let φ : P[2] →ₐ[S] A := MvPolynomial.aeval ![x, y]
  have hφx : φ (MvPolynomial.X 0) = x := by
    simp only [φ, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  have hφy : φ (MvPolynomial.X 1) = y := by
    simp only [φ, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hp (n : ℕ) : roc349_loc φ ((presentation t).power n
      (algebraMap P[2] L[P[2]] (MvPolynomial.X 1 - MvPolynomial.X 0))) = E n := by
    rw [roc349_line_power_map _ U _ _ _ ((presentation_spec t).2.2 0)
      ((presentation_spec t).2.2 1) (hφx.symm ▸ hx) (hφy.symm ▸ hy), hφx, hφy]
  simp only [t] at hp
  have hprod := congrArg (roc349_loc φ) (Hyperbola.difference_product i j)
  simpa only [map_mul, map_sum, hp, roc349_loc_alg, map_pow, hφx,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes] using hprod

/-- The corrected powers of each difference generate an algebra when both terms are line elements. -/
private theorem roc349_span_mul {d e : ℕ} (a : Fin e → P[d])
    (ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i)))
    {z w : L[P[d+e]]} (hz : z ∈ span a) (hw : w ∈ span a) :
    z * w ∈ span a := by
  refine Submodule.span_induction₂ (p := fun z w _ _ ↦ z * w ∈ span a) ?_
    (fun w _ ↦ by rw [zero_mul]; exact zero_mem _)
    (fun z _ ↦ by rw [mul_zero]; exact zero_mem _)
    (fun x y z _ _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
    (fun x y z _ _ _ hy hz ↦ by rw [mul_add]; exact add_mem hy hz)
    (fun r x y _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h)
    (fun r x y _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h) hz hw
  rintro _ _ ⟨μ, rfl⟩ ⟨ν, rfl⟩
  let C (i : Fin e) (l : ℕ) : P[d+e] :=
    (algebraMap S P[d+e] h * left d e (a i)) ^ l *
      algebraMap S P[d+e] (Polynomial.X ^ (l.choose 2) *
        gaussian (μ i + ν i - l) l * gaussian (μ i + ν i - 2*l) (μ i - l))
  have hs (i : Fin e) : symbol a i (μ i) * symbol a i (ν i) =
      ∑ l ∈ Finset.range (min (μ i) (ν i) + 1),
        algebraMap P[d+e] L[P[d+e]] (C i l) * symbol a i (μ i + ν i - l) :=
    roc349_line_product (presentation a) _ _ (ha i) ((presentation_spec a).2.2 _) _ _
  rw [mixed, mixed, ← Finset.prod_mul_distrib]
  simp only [hs, Finset.prod_sum]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def]
  apply Submodule.smul_mem
  let l (i : Fin e) := μ i + ν i - q i (Finset.mem_univ i)
  have hprod : ∏ i ∈ (Finset.univ : Finset (Fin e)).attach, symbol a i (l i) = mixed a l := by
    exact Finset.prod_attach _ (fun i ↦ symbol a i (l i))
  rw [hprod]
  exact Submodule.subset_span ⟨l, rfl⟩

private def roc349_graphAlgebra {d e : ℕ} (a : Fin e → P[d])
    (ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i))) :
    Subalgebra P[d+e] L[P[d+e]] where
  carrier := span a
  algebraMap_mem' := polynomial_mem a
  add_mem' := (span a).add_mem
  zero_mem' := (span a).zero_mem
  one_mem' := by rw [← map_one (algebraMap P[d+e] L[P[d+e]])]; exact polynomial_mem a 1
  mul_mem' := roc349_span_mul a ha

/-- Correction powers of all elements in the graph ideal lie in the graph span. -/
private theorem roc349_ideal_powers {d e : ℕ} (a : Fin e → P[d])
    (ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i)))
    (x : P[d+e]) (hx : x ∈ RingHom.ker (augment a).toRingHom) (n : ℕ) :
    (presentation a).power n (algebraMap P[d+e] L[P[d+e]] x) ∈ span a := by
  let U := presentation a
  let ι := algebraMap P[d+e] L[P[d+e]]
  let Q := roc349_graphAlgebra a ha
  have hker : RingHom.ker U.ε.toRingHom = Ideal.span (Set.range (equation a)) := by
    rw [show U.ε = augment a from (presentation_spec a).1, ker_augment]
  rw [ker_augment] at hx
  induction hx using Submodule.span_induction generalizing n with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    let ν (j : Fin e) := if j = i then n else 0
    have hm : mixed a ν = symbol a i n := by
      rw [mixed, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [ν, ite_true]
      · intro j _ hj
        rw [show ν j = 0 from ite_eq_right hj]
        exact U.power_zero _
    rw [← show symbol a i n = U.power n (ι (equation a i)) from rfl, ← hm]
    exact Submodule.subset_span ⟨ν, rfl⟩
  | zero =>
    rw [map_zero]
    cases n with
    | zero => rw [U.power_zero, ← map_one ι]; exact polynomial_mem a 1
    | succ n =>
      have hz := U.power_rec 0 (zero_mem _) (Nat.succ_pos n)
      rw [map_zero, Finset.sum_eq_zero (fun j hj ↦ by
        have h₁ := (Finset.mem_Icc.mp hj).1
        rw [TauCeti.PreLambdaStructure.lambda_apply_zero_of_ne_zero _ (by omega),
          mul_zero, map_zero, zero_mul])] at hz
      have hunit := IsLocalization.map_units L[P[d+e]]
        (⟨_, Submonoid.subset_closure (Set.mem_range_self n)⟩ : scalarDenoms P[d+e])
      have hp : (presentation a).power (n+1) (0 : L[P[d+e]]) = 0 :=
        hunit.mul_right_eq_zero.mp hz
      rw [hp]
      exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [U.power_add x y (hker.symm ▸ hx) (hker.symm ▸ hy)]
    exact Submodule.sum_mem _ fun i _ ↦ roc349_span_mul a ha (ihx _) (ihy _)
  | smul r x hx ih =>
    rw [smul_eq_mul, U.power_scalar x (hker.symm ▸ hx)]
    let g := Sum.elim (fun i : ℕ ↦ ι (U.lambda.lambda (i + 1) r))
      (fun i : ℕ ↦ U.power (i + 1) (ι x))
    have hg (i : ℕ ⊕ ℕ) : g i ∈ span a := by
      rcases i with i | i
      · exact polynomial_mem a _
      · exact ih _
    show MvPolynomial.aeval g (TauCeti.lambdaProductPoly n) ∈ span a
    generalize TauCeti.lambdaProductPoly n = p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      have hcast : (algebraMap ℤ L[P[d+e]]) = Int.castRingHom L[P[d+e]] :=
        RingHom.ext_int _ _
      rw [hcast]
      exact Q.intCast_mem c
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact roc349_span_mul a ha hp (hg i)

private theorem roc349_power_map {A B R T : Type*} [CommRing A] [CommRing B]
    [CommRing R] [CommRing T] [Algebra S A] [Algebra S B] [Algebra S R] [Algebra S T]
    (U : Presentation A R) (V : Presentation B T) (φ : A →ₐ[S] B)
    (hφ : ∀ n z, φ (U.lambda.lambda n z) = V.lambda.lambda n (φ z))
    (x : A) (hx : x ∈ RingHom.ker U.ε.toRingHom)
    (hx' : φ x ∈ RingHom.ker V.ε.toRingHom) (n : ℕ) :
    roc349_loc φ (U.power n (algebraMap A L[A] x)) =
      V.power n (algebraMap B L[B] (φ x)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · rw [U.power_zero, V.power_zero, map_one]
    have hunit : IsUnit (algebraMap B L[B] (algebraMap S B (qInt n))) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact IsLocalization.map_units L[B]
        (⟨_, Submonoid.subset_closure (Set.mem_range_self k)⟩ : scalarDenoms B)
    apply hunit.mul_left_cancel
    have hU := congrArg (roc349_loc φ) (U.power_rec x hx hn)
    simp only [map_mul, map_sum, roc349_loc_alg, map_pow, AlgHom.commutes, hφ] at hU
    rw [hU, V.power_rec _ hx' hn]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [ih (n - j) (by omega), map_mul, map_pow]

private theorem roc349_span_map {d e n m : ℕ} (a : Fin e → P[d]) (c : Fin m → P[n])
    (hc : ∀ i, (presentation c).lambda.IsLine (left n m (c i)))
    (φ : P[d+e] →ₐ[S] P[n+m])
    (hφ : ∀ n z, φ ((presentation a).lambda.lambda n z) =
      (presentation c).lambda.lambda n (φ z))
    (he : ∀ i, φ (equation a i) ∈ RingHom.ker (augment c).toRingHom)
    {z : L[P[d+e]]} (hz : z ∈ span a) : roc349_loc φ z ∈ span c := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ν, rfl⟩ := hz
    rw [mixed, map_prod]
    let Q := roc349_graphAlgebra c hc
    apply Q.prod_mem
    intro i _
    have hi : equation a i ∈ RingHom.ker (presentation a).ε.toRingHom := by
      rw [(presentation_spec a).1, ker_augment]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hi' : φ (equation a i) ∈ RingHom.ker (presentation c).ε.toRingHom := by
      rw [(presentation_spec c).1]
      exact he i
    rw [symbol, roc349_power_map _ _ _ hφ _ hi hi']
    exact roc349_ideal_powers c hc _ (he i) _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | smul r x _ ih =>
    rw [Algebra.smul_def, map_mul, roc349_loc_alg, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ ih

/-- The toric operations are determined by the line elements given by the variables and `q`. -/
private theorem roc349_toric_map {d e n m : ℕ} (a : Fin e → P[d]) (c : Fin m → P[n])
    (φ : P[d+e] →ₐ[S] P[n+m])
    (hφ : ∀ i, (presentation c).lambda.IsLine (φ (MvPolynomial.X i)))
    (j : ℕ) (x : P[d+e]) :
    φ ((presentation a).lambda.lambda j x) = (presentation c).lambda.lambda j (φ x) := by
  let U := presentation a
  let V := presentation c
  let M : Submonoid P[d+e] :=
    { carrier := {x | U.lambda.IsLine x ∧ V.lambda.IsLine (φ x)}
      one_mem' := ⟨U.special.isLine_one, by rw [map_one]; exact V.special.isLine_one⟩
      mul_mem' := fun hx hy ↦
        ⟨hx.1.mul U.special hy.1, by rw [map_mul]; exact hx.2.mul V.special hy.2⟩ }
  let q : P[d+e] := algebraMap S P[d+e] Polynomial.X
  have hq : q ∈ M := ⟨U.isLine_q, by
    show V.lambda.IsLine (φ (algebraMap S P[d+e] Polynomial.X))
    rw [AlgHom.commutes]
    exact V.isLine_q⟩
  have hX (i : Fin (d+e)) : MvPolynomial.X i ∈ M := ⟨(presentation_spec a).2.2 _, hφ i⟩
  have hcl : AddSubgroup.closure (M : Set P[d+e]) = ⊤ := by
    rw [eq_top_iff]
    intro y hyTop
    clear hyTop
    let D := Subring.closure (M : Set P[d+e])
    have hy : y ∈ D := by
      induction y using MvPolynomial.induction_on with
      | C r =>
        induction r using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | monomial i z =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          have hC : MvPolynomial.C (Polynomial.C z : S) ∈ D := by
            rw [← MvPolynomial.algebraMap_eq]
            have hC' : (algebraMap S P[d+e]).comp Polynomial.C = Int.castRingHom P[d+e] :=
              RingHom.ext_int _ _
            exact (RingHom.congr_fun hC' z).symm ▸ intCast_mem D z
          exact mul_mem hC (pow_mem (Subring.subset_closure hq) i)
      | add p q hp hq => exact add_mem hp hq
      | mul_X p i hp => exact mul_mem hp (Subring.subset_closure (hX i))
    exact AddSubgroup.closure_mono (Submonoid.closure_le.mpr le_rfl)
      (Subring.mem_closure_iff.mp hy)
  let ψ : PreLambdaHom U.lambda V.lambda := PreLambdaHom.ofClosure φ.toRingHom hcl
    (fun y hy ↦ by
      obtain ⟨hy₁, hy₂⟩ := show U.lambda.IsLine y ∧ V.lambda.IsLine (φ y) from hy
      rw [hy₁.totalSeries_eq, map_add, map_mul, map_one, PowerSeries.map_C,
        PowerSeries.map_X]
      exact hy₂.totalSeries_eq.symm)
  simpa only [ψ, PreLambdaHom.coe_ofClosure, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] using ψ.map_lambda j x

private theorem roc349_span_rename {d e n m : ℕ} (a : Fin e → P[d]) (c : Fin m → P[n])
    (hc : ∀ i, (presentation c).lambda.IsLine (left n m (c i))) (v : Fin (d+e) → Fin (n+m))
    (he : ∀ i, augment c (MvPolynomial.rename v (equation a i)) = 0)
    {z : L[P[d+e]]} (hz : z ∈ span a) : roc349_loc (MvPolynomial.rename v) z ∈ span c := by
  apply roc349_span_map a c hc (MvPolynomial.rename v) _ _ hz
  · apply roc349_toric_map a c
    intro i
    rw [MvPolynomial.rename_X]
    exact (presentation_spec c).2.2 (v i)
  · exact fun i ↦ RingHom.mem_ker.mpr (he i)

private theorem roc349_triple_lines {d e k : ℕ} (a : Fin e → P[d]) (b : Fin k → P[e])
    (ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i)))
    (hb : ∀ j, (presentation b).lambda.IsLine (left e k (b j))) :
    let c : Fin (e+k) → P[d] := Fin.addCases a (fun j ↦ substitution a (b j))
    ∀ i, (presentation c).lambda.IsLine (left d (e+k) (c i)) := by
  intro c i
  let ρ : P[d+e] →ₐ[S] P[d+(e+k)] := MvPolynomial.rename (Fin.castLE (by omega))
  have hρ : ρ.comp (left d e) = left d (e+k) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [ρ, AlgHom.comp_apply, left, MvPolynomial.rename_X]
    rfl
  have hleft (i : Fin e) : (presentation c).lambda.IsLine (left d (e+k) (a i)) := by
    have hh := DFunLike.congr_fun hρ (a i)
    rw [← hh]
    refine (PreLambdaStructure.isLine_iff _).mpr fun n hn ↦ ?_
    rw [AlgHom.comp_apply, ← roc349_toric_map a c ρ (fun j ↦ by
      simp only [ρ, MvPolynomial.rename_X]
      exact (presentation_spec c).2.2 _), (ha i).lambda_eq_zero hn, map_zero]
  let ψ : P[e+k] →ₐ[S] P[d+(e+k)] := MvPolynomial.aeval
    (Fin.addCases (fun i ↦ left d (e+k) (a i))
      (fun j ↦ MvPolynomial.X (Fin.natAdd d (Fin.natAdd e j))))
  have hψ : ψ.comp (left e k) = (left d (e+k)).comp (substitution a) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [ψ, AlgHom.comp_apply, left, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      Fin.addCases_left, substitution]
  have hψX (j : Fin (e+k)) : (presentation c).lambda.IsLine (ψ (MvPolynomial.X j)) := by
    rw [show ψ (MvPolynomial.X j) = Fin.addCases (fun i ↦ left d (e+k) (a i))
        (fun j ↦ MvPolynomial.X (Fin.natAdd d (Fin.natAdd e j))) j from MvPolynomial.aeval_X _ _]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) j
    · rw [Fin.addCases_left]; exact hleft i
    · rw [Fin.addCases_right]; exact (presentation_spec c).2.2 _
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simpa only [c, Fin.addCases_left] using hleft i
  · have hh := DFunLike.congr_fun hψ (b j)
    have h' : left d (e+k) (c (Fin.natAdd e j)) = ψ (left e k (b j)) := by
      simpa only [c, Fin.addCases_right, AlgHom.comp_apply] using hh.symm
    rw [h']
    refine (PreLambdaStructure.isLine_iff _).mpr fun n hn ↦ ?_
    rw [← roc349_toric_map b c ψ hψX, (hb j).lambda_eq_zero hn, map_zero]

end

section AdicHelpers

open scoped Pointwise
variable {R T M : Type*} [CommRing R] [CommRing T] [Algebra T R] [AddCommGroup M] [Module R M]
  [Module T M] [IsScalarTower T R M]

private theorem roc349_adic_mem_pow (r : R) (n : ℕ) {N : Type*} [AddCommGroup N] [Module R N] (x : N) :
    x ∈ (Ideal.span {r} : Ideal R) ^ n • (⊤ : Submodule R N) ↔ ∃ y : N, x = r ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

private theorem roc349_adic_ext (t : T) (I : Ideal R) (hIt : I = Ideal.span {algebraMap T R t})
    {R' N : Type*} [CommRing R'] [Algebra T R'] [AddCommGroup N] [Module R' N] [Module T N]
    [IsScalarTower T R' N] (I' : Ideal R') (hIt' : I' = Ideal.span {algebraMap T R' t})
    (D₁ D₂ : AdicCompletion I M →ₗ[T] AdicCompletion I' N)
    (h : ∀ z, D₁ (AdicCompletion.of I M z) = D₂ (AdicCompletion.of I M z)) : D₁ = D₂ := by
  subst hIt hIt'
  have hI : (Ideal.span {algebraMap T R t}).FG := ⟨{algebraMap T R t}, by rw [Finset.coe_singleton]⟩
  refine LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval _ M n x)
  have hmem : x - AdicCompletion.of _ M z ∈
      (Ideal.span {algebraMap T R t}) ^ n • (⊤ : Submodule R (AdicCompletion _ M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, hz, sub_self]
  obtain ⟨y, hy⟩ := (roc349_adic_mem_pow _ n _).mp hmem
  have hx : x = AdicCompletion.of _ M z + t ^ n • y := by
    rw [← algebraMap_smul R (t ^ n) y, map_pow, ← hy, add_sub_cancel]
  have hw : (D₁ - D₂) x = algebraMap T R' t ^ n • (D₁ - D₂) y := by
    rw [hx, map_add, map_smul, LinearMap.sub_apply, h, sub_self, zero_add,
      ← map_pow, algebraMap_smul]
  have h0 : AdicCompletion.eval _ N n ((D₁ - D₂) x) = 0 := by
    rw [← LinearMap.mem_ker]
    exact AdicCompletion.pow_smul_top_le_ker_eval _ n ((roc349_adic_mem_pow _ n _).mpr ⟨_, hw⟩)
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero, AdicCompletion.eval_apply,
    AdicCompletion.eval_apply] at h0
  exact h0

/-- A `T`-linear map induces a `T`-linear map on each adic level, for ideals generated by the
image of the same element of `T`. -/
private def roc349_adicLevel {R' M' : Type*} [CommRing R'] [Algebra T R'] [AddCommGroup M'] [Module R' M']
    [Module T M'] [IsScalarTower T R' M'] (t : T) (I : Ideal R)
    (hIt : I = Ideal.span {algebraMap T R t}) (I' : Ideal R')
    (hIt' : I' = Ideal.span {algebraMap T R' t}) (D₀ : M →ₗ[T] M') (n : ℕ) :
    M ⧸ (I ^ n • ⊤ : Submodule R M) →ₗ[T] M' ⧸ (I' ^ n • ⊤ : Submodule R' M') :=
  (Submodule.Quotient.restrictScalarsEquiv T (I' ^ n • ⊤ : Submodule R' M')).toLinearMap ∘ₗ
    ((I ^ n • ⊤ : Submodule R M).restrictScalars T).mapQ
      ((I' ^ n • ⊤ : Submodule R' M').restrictScalars T) D₀ (fun x hx ↦ by
        subst hIt hIt'
        obtain ⟨y, rfl⟩ := (roc349_adic_mem_pow _ n x).mp hx
        have hy : (algebraMap T R t) ^ n • y = t ^ n • y := by rw [← map_pow, algebraMap_smul]
        rw [Submodule.mem_comap, hy, map_smul, ← algebraMap_smul R' (t ^ n), map_pow]
        exact (Submodule.restrictScalars_mem T _ _).mpr ((roc349_adic_mem_pow _ n _).mpr ⟨_, rfl⟩)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv T (I ^ n • ⊤ : Submodule R M)).symm.toLinearMap

private theorem roc349_adicLevel_mk {R' M' : Type*} [CommRing R'] [Algebra T R'] [AddCommGroup M']
    [Module R' M'] [Module T M'] [IsScalarTower T R' M'] (t : T) (I : Ideal R)
    (hIt : I = Ideal.span {algebraMap T R t}) (I' : Ideal R')
    (hIt' : I' = Ideal.span {algebraMap T R' t}) (D₀ : M →ₗ[T] M') (n : ℕ) (y : M) :
    roc349_adicLevel t I hIt I' hIt' D₀ n (Submodule.Quotient.mk y) = Submodule.Quotient.mk (D₀ y) := rfl

/-- A `T`-linear map extends to the adic completions for ideals generated by one element of `T`. -/
private theorem roc349_adic_extend {R' M' : Type*} [CommRing R'] [Algebra T R'] [AddCommGroup M']
    [Module R' M'] [Module T M'] [IsScalarTower T R' M'] (t : T) (I : Ideal R)
    (hIt : I = Ideal.span {algebraMap T R t}) (I' : Ideal R')
    (hIt' : I' = Ideal.span {algebraMap T R' t}) (D₀ : M →ₗ[T] M') :
    ∃ D : AdicCompletion I M →ₗ[T] AdicCompletion I' M',
      ∀ z, D (AdicCompletion.of I M z) = AdicCompletion.of I' M' (D₀ z) := by
  have hcompat (x : AdicCompletion I M) {m n : ℕ} (hmn : m ≤ n) :
      AdicCompletion.transitionMap I' M' hmn (roc349_adicLevel t I hIt I' hIt' D₀ n (x.val n)) =
        roc349_adicLevel t I hIt I' hIt' D₀ m (x.val m) := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have ht (k l : ℕ) (h : k ≤ l) (w : M') : AdicCompletion.transitionMap I' M' h
        (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl
    have ht' (k l : ℕ) (h : k ≤ l) (w : M) : AdicCompletion.transitionMap I M h
        (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl
    rw [← x.property hmn, ← hy, roc349_adicLevel_mk, ht, ht', roc349_adicLevel_mk]
  refine ⟨{
    toFun := fun x ↦ ⟨fun n ↦ roc349_adicLevel t I hIt I' hIt' D₀ n (x.val n), fun hmn ↦ hcompat x hmn⟩
    map_add' := fun x y ↦ AdicCompletion.ext fun n ↦
      map_add (roc349_adicLevel t I hIt I' hIt' D₀ n) (x.val n) (y.val n)
    map_smul' := fun c x ↦ AdicCompletion.ext fun n ↦
      map_smul (roc349_adicLevel t I hIt I' hIt' D₀ n) c (x.val n) }, fun z ↦ ?_⟩
  refine AdicCompletion.ext fun n ↦ ?_
  simp only [LinearMap.coe_mk, AdicCompletion.of_apply, Submodule.mkQ_apply]
  exact roc349_adicLevel_mk t I hIt I' hIt' D₀ n z

end AdicHelpers

section
open Masullo.ADII (h jacksonShift jacksonPolynomial)
variable {N : ℕ}

private theorem roc349_shift_X (j k : Fin N) :
    jacksonShift j (MvPolynomial.X k : P[N]) =
      if k = j then MvPolynomial.C Polynomial.X * MvPolynomial.X k else MvPolynomial.X k :=
  MvPolynomial.aeval_X _ _

private theorem roc349_jackson_of_difference (k : Fin N) (b c : P[N])
    (hb : MvPolynomial.C h * MvPolynomial.X k * c = jacksonShift k b - b) :
    jacksonPolynomial k b = c := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hne : MvPolynomial.C h * (MvPolynomial.X k : P[N]) ≠ 0 :=
    mul_ne_zero (fun he ↦ hh ((MvPolynomial.C_injective _ _) (he.trans (map_zero _).symm)))
      (MvPolynomial.X_ne_zero k)
  exact mul_left_cancel₀ hne ((Masullo.ADII.jacksonPolynomial_difference k b).trans hb.symm)


private theorem roc349_shift_rename {n m : ℕ} (v : Fin n → Fin m) (hv : Function.Injective v)
    (i : Fin n) : (jacksonShift (v i)).comp (MvPolynomial.rename v) =
      (MvPolynomial.rename v).comp (jacksonShift i) := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, roc349_shift_X, hv.eq_iff]
  split_ifs
  · rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
  · rw [MvPolynomial.rename_X]

private theorem roc349_shift_rename_off {n m : ℕ} (v : Fin n → Fin m) (w : Fin m)
    (hw : w ∉ Set.range v) : (jacksonShift w).comp (MvPolynomial.rename v) =
      MvPolynomial.rename v := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, roc349_shift_X,
    show v k ≠ w from fun he ↦ hw ⟨k, he⟩, ↓reduceIte]

private theorem roc349_jackson_rename {n m : ℕ} (v : Fin n → Fin m) (hv : Function.Injective v)
    (i : Fin n) (p : P[n]) :
    jacksonPolynomial (v i) (MvPolynomial.rename v p) =
      MvPolynomial.rename v (jacksonPolynomial i p) := by
  apply roc349_jackson_of_difference
  have hl := AlgHom.congr_fun (roc349_shift_rename v hv i) p
  simp only [AlgHom.comp_apply] at hl
  rw [hl, ← map_sub, ← Masullo.ADII.jacksonPolynomial_difference, map_mul, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_X]

private theorem roc349_jackson_rename_off {n m : ℕ} (v : Fin n → Fin m) (w : Fin m)
    (hw : w ∉ Set.range v) (p : P[n]) :
    jacksonPolynomial w (MvPolynomial.rename v p) = 0 := by
  apply roc349_jackson_of_difference
  have hl := AlgHom.congr_fun (roc349_shift_rename_off v w hw) p
  simp only [AlgHom.comp_apply] at hl
  rw [hl, sub_self, mul_zero]

end

section

variable {B C : Type} [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
  {n m : ℕ} {δ' : Fin m → C →ₗ[S] C} {hδ' : ∀ i j, Function.Commute (δ' i) (δ' j)}

/-- Degree `r` component of the cochain map induced by a block inclusion. -/
private def roc349_factorLevel (v : Fin n ↪o Fin m) (D : B →ₗ[S] C)
    (r : ℕ) : ((Fin r ↪o Fin n) → B) →ₗ[S] ((Fin r ↪o Fin m) → C) :=
  LinearMap.pi fun I ↦ if hI : ∃ K : Fin r ↪o Fin n, I = K.trans v then
    D.comp (LinearMap.proj hI.choose) else 0

private theorem roc349_factorLevel_apply (v : Fin n ↪o Fin m)
    (D : B →ₗ[S] C) (r : ℕ)
    (ω : (Fin r ↪o Fin n) → B) (I : Fin r ↪o Fin m) :
    roc349_factorLevel v D r ω I =
      if hI : ∃ K : Fin r ↪o Fin n, I = K.trans v then D (ω hI.choose) else 0 := by
  simp only [roc349_factorLevel, LinearMap.pi_apply]
  split_ifs <;> rfl

private theorem roc349_trans_injective {r m : ℕ} (v : Fin n ↪o Fin m) {K K' : Fin r ↪o Fin n}
    (hK : K.trans v = K'.trans v) : K = K' :=
  DFunLike.ext _ _ fun k ↦ v.injective (DFunLike.congr_fun hK k)

private theorem roc349_factorLevel_trans (v : Fin n ↪o Fin m)
    (D : B →ₗ[S] C) (r : ℕ)
    (ω : (Fin r ↪o Fin n) → B) (K : Fin r ↪o Fin n) :
    roc349_factorLevel v D r ω (K.trans v) = D (ω K) := by
  have hI : ∃ K' : Fin r ↪o Fin n, K.trans v = K'.trans v := ⟨K, rfl⟩
  rw [roc349_factorLevel_apply, dite_eq_left_of_eq_true (eq_true hI), ← roc349_trans_injective v hI.choose_spec]

private theorem roc349_factorLevel_off (v : Fin n ↪o Fin m)
    (D : B →ₗ[S] C) (r : ℕ)
    (ω : (Fin r ↪o Fin n) → B) (I : Fin r ↪o Fin m)
    (hI : ¬ ∃ K : Fin r ↪o Fin n, I = K.trans v) : roc349_factorLevel v D r ω I = 0 := by
  rw [roc349_factorLevel_apply, dite_eq_right_of_eq_false (eq_false hI)]

private theorem roc349_exists_lift {r m : ℕ} (v : Fin n ↪o Fin m) (I : Fin r ↪o Fin m)
    (hI : ∀ k, I k ∈ Set.range v) : ∃ K : Fin r ↪o Fin n, I = K.trans v := by
  choose K hK using hI
  refine ⟨OrderEmbedding.ofStrictMono K fun x y hxy ↦ ?_, DFunLike.ext _ _ fun k ↦ (hK k).symm⟩
  rw [← v.lt_iff_lt, hK, hK]
  exact I.strictMono hxy

private theorem roc349_factorLevel_comm (δ : Fin n → B →ₗ[S] B) (v : Fin n ↪o Fin m)
    (D : B →ₗ[S] C)
    (hon : ∀ i, (δ' (v i)).comp D = D.comp (δ i))
    (hoff : ∀ w ∉ Set.range v, (δ' w).comp D = 0) (r : ℕ) :
    (Masullo.ADII.jacksonDifferential (δ') r).comp (roc349_factorLevel v D r) =
      (roc349_factorLevel v D (r+1)).comp (Masullo.ADII.jacksonDifferential δ r) := by
  refine LinearMap.ext fun ω ↦ funext fun I ↦ ?_
  simp only [LinearMap.comp_apply, Masullo.ADII.jacksonDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
  by_cases hI : ∃ K : Fin (r+1) ↪o Fin n, I = K.trans v
  · obtain ⟨K, rfl⟩ := hI
    rw [roc349_factorLevel_trans]
    simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc := LinearMap.congr_fun (hon (K j)) (ω (j.succAboveOrderEmb.trans K))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
    rw [show j.succAboveOrderEmb.trans (K.trans v) = (j.succAboveOrderEmb.trans K).trans v
        from rfl, roc349_factorLevel_trans, map_zsmul, LinearMap.comp_apply, LinearMap.proj_apply]
    exact congrArg (fun x : C ↦ ((-1 : ℤ) ^ j.val) • x) hc
  · rw [roc349_factorLevel_off v D _ _ _ hI]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : ∃ K : Fin r ↪o Fin n, j.succAboveOrderEmb.trans I = K.trans v
    · obtain ⟨K, hK⟩ := hj
      have hw : I j ∉ Set.range v := by
        intro hw
        refine hI (roc349_exists_lift v I fun k ↦ ?_)
        by_cases hk : k = j
        · rw [hk]; exact hw
        · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
          exact ⟨K k', (DFunLike.congr_fun hK k').symm⟩
      have hz := LinearMap.congr_fun (hoff _ hw) (ω K)
      rw [LinearMap.comp_apply, LinearMap.zero_apply] at hz
      rw [hK, roc349_factorLevel_trans, hz, smul_zero]
    · rw [roc349_factorLevel_off v D _ _ _ hj, map_zero, smul_zero]

/-- The cochain map induced by a block inclusion and a compatible coefficient map. -/
private def roc349_factorMap (δ : Fin n → B →ₗ[S] B)
    (hδ : ∀ i j, Function.Commute (δ i) (δ j)) (v : Fin n ↪o Fin m) (D : B →ₗ[S] C)
    (hon : ∀ i, (δ' (v i)).comp D = D.comp (δ i))
    (hoff : ∀ w ∉ Set.range v, (δ' w).comp D = 0) :
    Masullo.ADII.jacksonComplex δ hδ ⟶ Masullo.ADII.jacksonComplex δ' hδ' :=
  CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (roc349_factorLevel v D r))
    (fun r ↦ by
      rw [show (Masullo.ADII.jacksonComplex δ hδ).d r (r+1) =
            ModuleCat.ofHom (Masullo.ADII.jacksonDifferential δ r) from
        CochainComplex.of_d _ (fun s ↦ ModuleCat.ofHom (Masullo.ADII.jacksonDifferential δ s)) r,
        show (Masullo.ADII.jacksonComplex δ' hδ').d r (r+1) =
            ModuleCat.ofHom (Masullo.ADII.jacksonDifferential δ' r) from
        CochainComplex.of_d _ (fun s ↦ ModuleCat.ofHom (Masullo.ADII.jacksonDifferential δ' s)) r]
      exact ModuleCat.hom_ext (roc349_factorLevel_comm δ v D hon hoff r).symm)

private theorem roc349_factorMap_basic (δ : Fin n → B →ₗ[S] B)
    (hδ : ∀ i j, Function.Commute (δ i) (δ j)) (v : Fin n ↪o Fin m) (D : B →ₗ[S] C)
    (hon : ∀ i, (δ' (v i)).comp D = D.comp (δ i))
    (hoff : ∀ w ∉ Set.range v, (δ' w).comp D = 0) (r : ℕ) (J : Fin r ↪o Fin n)
    (x : B) :
    (roc349_factorMap (hδ' := hδ') δ hδ v D hon hoff).f r (fun I ↦ if I = J then x else 0) =
      fun I ↦ if I = J.trans v then D x else 0 := by
  have hf : ∀ ω : (Fin r ↪o Fin n) → B,
      (roc349_factorMap (hδ' := hδ') δ hδ v D hon hoff).f r ω = roc349_factorLevel v D r ω := fun _ ↦ rfl
  rw [hf]
  funext I
  by_cases hI : ∃ K : Fin r ↪o Fin n, I = K.trans v
  · obtain ⟨K, rfl⟩ := hI
    rw [roc349_factorLevel_trans]
    by_cases hK : K = J
    · subst hK
      simp only [↓reduceIte]
    · have hne : K.trans v ≠ J.trans v := fun he ↦ hK (roc349_trans_injective v he)
      simp only [hK, hne, ↓reduceIte, map_zero]
  · have hne : I ≠ J.trans v := fun he ↦ hI ⟨J, he⟩
    rw [roc349_factorLevel_off v D _ _ _ hI]
    simp only [hne, ↓reduceIte]

end

section
open Masullo.ADII (h jacksonPolynomial)

variable {d₁ e₁ d₂ e₂ : ℕ} (a₁ : Fin e₁ → P[d₁]) (a₂ : Fin e₂ → P[d₂])
local notation "A₁" => P[d₁+e₁]
local notation "A₂" => P[d₂+e₂]
local notation "H₁" => AdicCompletion (hIdeal A₁) (span a₁)
local notation "H₂" => AdicCompletion (hIdeal A₂) (span a₂)

private theorem roc349_local_on (v : Fin (d₁+e₁) ↪o Fin (d₂+e₂))
    (i : Fin (d₁+e₁)) (x : Localization (scalarDenoms A₁)) :
    localPartial (v i) (roc349_loc (MvPolynomial.rename v) x) =
      roc349_loc (MvPolynomial.rename v) (localPartial i x) := by
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq (scalarDenoms A₁) x
  simp only [roc349_loc, IsLocalization.map_mk', localPartial_fraction,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, roc349_jackson_rename v v.injective]

private theorem roc349_local_off (v : Fin (d₁+e₁) ↪o Fin (d₂+e₂))
    (i : Fin (d₂+e₂)) (hi : i ∉ Set.range v) (x : Localization (scalarDenoms A₁)) :
    localPartial i (roc349_loc (MvPolynomial.rename v) x) = 0 := by
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq (scalarDenoms A₁) x
  simp only [roc349_loc, IsLocalization.map_mk', localPartial_fraction,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, roc349_jackson_rename_off v i hi, IsLocalization.mk'_zero]

/-- An edge map inserts variables and wedges on polynomial cochains. -/
private def roc349_IsEdge (v : Fin (d₁+e₁) ↪o Fin (d₂+e₂)) (f : complex a₁ ⟶ complex a₂) : Prop :=
  ∀ r (J : Fin r ↪o Fin (d₁+e₁)) (p : A₁),
    f.f r (fun I ↦ if I = J then AdicCompletion.of (hIdeal A₁) _ (polynomial a₁ p) else 0) =
      fun I ↦ if I = J.trans v then
        AdicCompletion.of (hIdeal A₂) _ (polynomial a₂ (MvPolynomial.rename v p)) else 0

private theorem roc349_exists_edge (v : Fin (d₁+e₁) ↪o Fin (d₂+e₂))
    (hc : ∀ i, (presentation a₂).lambda.IsLine (left d₂ e₂ (a₂ i)))
    (he : ∀ i, augment a₂ (MvPolynomial.rename v (equation a₁ i)) = 0) :
    ∃ f, roc349_IsEdge a₁ a₂ v f := by
  let ρ := roc349_loc (MvPolynomial.rename (R := S) v)
  have hρ (s : S) : ρ (algebraMap S (Localization (scalarDenoms A₁)) s) =
      algebraMap S (Localization (scalarDenoms A₂)) s := by
    rw [IsScalarTower.algebraMap_apply S A₁ (Localization (scalarDenoms A₁)),
      IsScalarTower.algebraMap_apply S A₂ (Localization (scalarDenoms A₂)),
      roc349_loc_alg, AlgHom.commutes]
  let F : span a₁ →ₗ[S] span a₂ :=
    { toFun := fun z ↦ ⟨ρ z.val, roc349_span_rename a₁ a₂ hc v he z.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ρ x.val y.val)
      map_smul' := fun s x ↦ Subtype.ext (by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul, hρ]) }
  obtain ⟨D, hD⟩ := roc349_adic_extend h (hIdeal A₁) rfl (hIdeal A₂) rfl F
  have hon (i : Fin (d₁+e₁)) : (partialOp a₂ (v i)).comp D = D.comp (partialOp a₁ i) := by
    refine roc349_adic_ext h (hIdeal A₁) rfl (hIdeal A₂) rfl _ _ fun z ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, partialOp_of a₁, hD, hD, partialOp_of a₂]
    exact congrArg _ (Subtype.ext (roc349_local_on v i z.val))
  have hoff (i : Fin (d₂+e₂)) (hi : i ∉ Set.range v) : (partialOp a₂ i).comp D = 0 := by
    refine roc349_adic_ext h (hIdeal A₁) rfl (hIdeal A₂) rfl _ _ fun z ↦ ?_
    rw [LinearMap.comp_apply, hD, partialOp_of a₂, LinearMap.zero_apply,
      ← map_zero (AdicCompletion.of (hIdeal A₂) (span a₂))]
    exact congrArg _ (Subtype.ext (roc349_local_off v i hi z.val))
  let f : complex a₁ ⟶ complex a₂ :=
    roc349_factorMap (hδ' := partial_commute a₂) (partialOp a₁) (partial_commute a₁) v D hon hoff
  refine ⟨f, fun r J p ↦ ?_⟩
  have hF : F (polynomial a₁ p) = polynomial a₂ (MvPolynomial.rename v p) :=
    Subtype.ext (roc349_loc_alg _ p)
  have hf := roc349_factorMap_basic (hδ' := partial_commute a₂) (partialOp a₁)
    (partial_commute a₁) v D hon hoff r J (AdicCompletion.of (hIdeal A₁) _ (polynomial a₁ p))
  rw [hD, hF] at hf
  exact hf

end

section

private def roc349_xz (d e k : ℕ) : Fin (d + k) ↪o Fin (d + (e + k)) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨if i.val < d then i.val else i.val + e, by split <;> omega⟩)
    (by
      intro i j hij
      simp only [Fin.lt_def] at hij ⊢
      split <;> split <;> omega)

/-- A renaming compatible with augmentation carries the source equations into the target ideal. -/
private theorem roc349_augment_rename {d e n m : ℕ} (a : Fin e → P[d])
    (c : Fin m → P[n]) (v : Fin (d+e) ↪o Fin (n+m)) (φ : P[d] →ₐ[S] P[n])
    (hL : ∀ i : Fin d, augment c (MvPolynomial.X (v (Fin.castAdd e i))) = φ (MvPolynomial.X i))
    (hR : ∀ j : Fin e, augment c (MvPolynomial.X (v (Fin.natAdd d j))) = φ (a j)) :
    ∀ j, augment c (MvPolynomial.rename v (equation a j)) = 0 := by
  have he : (augment c).comp (MvPolynomial.rename v) = φ.comp (augment a) := by
    apply MvPolynomial.algHom_ext
    intro t
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
    · simpa only [augment, MvPolynomial.aeval_X, Fin.addCases_left] using hL i
    · simpa only [augment, MvPolynomial.aeval_X, Fin.addCases_right] using hR j
  intro j
  have hz : augment a (equation a j) = 0 :=
    RingHom.mem_ker.mp (ker_augment a ▸ Ideal.subset_span ⟨j, rfl⟩)
  exact (AlgHom.congr_fun he (equation a j)).trans (by rw [AlgHom.comp_apply, hz, map_zero])

private theorem roc349_triple_edges {d e k : ℕ} (a : Fin e → P[d]) (b : Fin k → P[e])
    (ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i)))
    (hb : ∀ j, (presentation b).lambda.IsLine (left e k (b j))) :
    let ba := fun j ↦ substitution a (b j)
    let c : Fin (e+k) → P[d] := Fin.addCases a ba
    (∃ f, roc349_IsEdge a c (Fin.castLEOrderEmb (by omega)) f) ∧
    (∃ g, roc349_IsEdge b c (Fin.natAddOrderEmb d) g) ∧
    (∃ u, roc349_IsEdge ba c (roc349_xz d e k) u) := by
  intro ba c
  have hc : ∀ i, (presentation c).lambda.IsLine (left d (e+k) (c i)) :=
    roc349_triple_lines a b ha hb
  refine ⟨roc349_exists_edge a c _ hc ?_, roc349_exists_edge b c _ hc ?_,
    roc349_exists_edge ba c _ hc ?_⟩
  · apply roc349_augment_rename a c _ (AlgHom.id S _)
    · intro i
      have hv : (Fin.castLEOrderEmb (by omega : d+e ≤ d+(e+k))) (Fin.castAdd e i) =
          Fin.castAdd (e+k) i := by rfl
      simp only [hv, augment, MvPolynomial.aeval_X, Fin.addCases_left, AlgHom.id_apply]
    · intro j
      have hv : (Fin.castLEOrderEmb (by omega : d+e ≤ d+(e+k))) (Fin.natAdd d j) =
          Fin.natAdd d (Fin.castAdd k j) := by rfl
      simp only [hv, augment, MvPolynomial.aeval_X, Fin.addCases_right, c, Fin.addCases_left,
        AlgHom.id_apply]
  · apply roc349_augment_rename b c _ (substitution a)
    · intro i
      change augment c (MvPolynomial.X (Fin.natAdd d (Fin.castAdd k i))) = _
      simp only [augment, MvPolynomial.aeval_X, Fin.addCases_right, c, Fin.addCases_left,
        substitution]
    · intro j
      change augment c (MvPolynomial.X (Fin.natAdd d (Fin.natAdd e j))) = _
      simp only [augment, MvPolynomial.aeval_X, Fin.addCases_right, c, ba]
  · apply roc349_augment_rename ba c _ (AlgHom.id S _)
    · intro i
      have hv : roc349_xz d e k (Fin.castAdd k i) = Fin.castAdd (e+k) i := by
        apply Fin.ext
        exact ite_eq_left i.isLt
      simp only [hv, augment, MvPolynomial.aeval_X, Fin.addCases_left, AlgHom.id_apply]
    · intro j
      have hv : roc349_xz d e k (Fin.natAdd d j) = Fin.natAdd d (Fin.natAdd e j) := by
        apply Fin.ext
        change (if d + j.val < d then d + j.val else d + j.val + e) = d + (e + j.val)
        rw [ite_eq_right (by omega)]
        omega
      simp only [hv, augment, MvPolynomial.aeval_X, Fin.addCases_right, c, AlgHom.id_apply]

end

section

local notation "H" n => AdicCompletion (hIdeal P[n]) P[n]

/-- Maps from a polynomial factor agree if they agree on polynomial wedges. -/
private theorem roc349_ext {n d e : ℕ} (a : Fin e → P[d])
    (f g : (identityChart n).complex ⟶ complex a)
    (hfg : ∀ r (J : Fin r ↪o Fin n) (p : P[n]),
      f.f r (Pi.single J (algebraMap P[n] _ p)) =
        g.f r (Pi.single J (algebraMap P[n] _ p))) : f = g := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  refine LinearMap.pi_ext' fun J ↦ LinearMap.ext fun x ↦ funext fun I ↦ ?_
  let F : ((Fin r ↪o Fin n) → H n) →ₗ[S]
    ((Fin r ↪o Fin (d+e)) → AdicCompletion (hIdeal P[d+e]) (span a)) := (f.f r).hom
  let G : ((Fin r ↪o Fin n) → H n) →ₗ[S]
    ((Fin r ↪o Fin (d+e)) → AdicCompletion (hIdeal P[d+e]) (span a)) := (g.f r).hom
  let ι := LinearMap.single S (fun _ : Fin r ↪o Fin n ↦ H n) J
  let π := LinearMap.proj (R := S) (φ := fun _ : Fin r ↪o Fin (d+e) ↦
    AdicCompletion (hIdeal P[d+e]) (span a)) I
  have he : π.comp (F.comp ι) = π.comp (G.comp ι) := by
    refine roc349_adic_ext Masullo.ADII.h (hIdeal P[n]) rfl (hIdeal P[d+e]) rfl _ _ fun p ↦ ?_
    have hp : AdicCompletion.of (hIdeal P[n]) P[n] p = algebraMap P[n] (H n) p := by rfl
    rw [hp]
    exact congrFun (hfg r J p) I
  exact LinearMap.congr_fun he x

private theorem roc349_comp_factor {n d₁ e₁ d₂ e₂ : ℕ}
    {a₁ : Fin e₁ → P[d₁]} {a₂ : Fin e₂ → P[d₂]}
    {u : Fin n ↪o Fin (d₁+e₁)} {v : Fin (d₁+e₁) ↪o Fin (d₂+e₂)}
    {f : (identityChart n).complex ⟶ complex a₁} {g : complex a₁ ⟶ complex a₂}
    (hf : IsFactor a₁ u f) (hg : roc349_IsEdge a₁ a₂ v g) :
    IsFactor a₂ (u.trans v) (f ≫ g) := by
  classical
  intro r J p
  simp only [HomologicalComplex.comp_f]
  let x : (identityChart n).complex.X r := fun (I : Fin r ↪o Fin n) ↦
    @ite (H n) (I = J) (Classical.propDecidable _) (algebraMap P[n] _ p) 0
  refine (ModuleCat.comp_apply (f.f r) (g.f r) x).trans ?_
  refine (congrArg (fun x : (complex a₁).X r ↦ g.f r x) (hf r J p)).trans ?_
  exact (hg r (J.trans u) (MvPolynomial.rename u p)).trans (by rw [MvPolynomial.rename_rename]; rfl)

private theorem roc349_factor_eq {n d e : ℕ} {a : Fin e → P[d]}
    {v : Fin n ↪o Fin (d+e)} {f g : (identityChart n).complex ⟶ complex a}
    (hf : IsFactor a v f) (hg : IsFactor a v g) : f = g := by
  classical
  apply roc349_ext a
  intro r J p
  have hp : Pi.single J (algebraMap P[n] (H n) p) =
      fun (I : Fin r ↪o Fin n) ↦
        @ite (H n) (I = J) (Classical.propDecidable _) (algebraMap P[n] _ p) 0 :=
    funext fun I ↦ by
      by_cases h : I = J
      · subst I; rw [Pi.single_eq_same, ite_eq_left rfl]
      · rw [Pi.single_eq_of_ne h, ite_eq_right h]
  exact (congrArg (fun x : (identityChart n).complex.X r ↦ f.f r x) hp).trans
    ((hf r J p).trans ((hg r J p).symm.trans
      (congrArg (fun x : (identityChart n).complex.X r ↦ g.f r x) hp.symm)))

/-- Agreement on the polynomial factors supplies all four triangles and the quasi-isomorphisms. -/
private theorem roc349_from_inclusions {d e k : ℕ} (a : Fin e → P[d]) (b : Fin k → P[e]) :
    let ba := fun j ↦ substitution a (b j)
    let c : Fin (e+k) → P[d] := Fin.addCases a ba
    ∀ (f : complex a ⟶ complex c) (g : complex b ⟶ complex c)
      (u : complex ba ⟶ complex c),
      roc349_IsEdge a c (Fin.castLEOrderEmb (by omega)) f →
      roc349_IsEdge b c (Fin.natAddOrderEmb d) g →
      roc349_IsEdge ba c (roc349_xz d e k) u →
      iX a ≫ f = iX c ∧ iX ba ≫ u = iX c ∧ iY a ≫ f = iX b ≫ g ∧ iY b ≫ g = iY ba ≫ u ∧
      QuasiIso f ∧ QuasiIso u ∧ (IsChange a → IsChange b → QuasiIso g) := by
  intro ba c f g u hf hg hu
  have hvX : (Fin.castAddOrderEmb e).trans
      (Fin.castLEOrderEmb (by omega : d + e ≤ d + (e+k))) = Fin.castAddOrderEmb (e+k) := by
    apply DFunLike.ext
    intro i
    rfl
  have hwX : (Fin.castAddOrderEmb k).trans (roc349_xz d e k) =
      Fin.castAddOrderEmb (e+k) := by
    apply DFunLike.ext
    intro i
    apply Fin.ext
    exact ite_eq_left i.isLt
  have hvY : (Fin.natAddOrderEmb d : Fin e ↪o Fin (d+e)).trans
      (Fin.castLEOrderEmb (by omega : d + e ≤ d + (e+k))) =
      (Fin.castAddOrderEmb k).trans (Fin.natAddOrderEmb d) := by
    apply DFunLike.ext
    intro i
    rfl
  have hvZ : (Fin.natAddOrderEmb e : Fin k ↪o Fin (e+k)).trans (Fin.natAddOrderEmb d) =
      (Fin.natAddOrderEmb d).trans (roc349_xz d e k) := by
    apply DFunLike.ext
    intro i
    apply Fin.ext
    show d + (e + i.val) = if d + i.val < d then d + i.val else d + i.val + e
    rw [ite_eq_right (by omega)]
    omega
  have hfX := roc349_comp_factor (factors_spec a).1 hf
  have huX := roc349_comp_factor (factors_spec ba).1 hu
  have hfY := roc349_comp_factor (factors_spec a).2 hf
  have hgY := roc349_comp_factor (factors_spec b).1 hg
  have hgZ := roc349_comp_factor (factors_spec b).2 hg
  have huZ := roc349_comp_factor (factors_spec ba).2 hu
  rw [hvX] at hfX
  rw [hwX] at huX
  rw [hvY] at hfY
  rw [hvZ] at hgZ
  have h₁ := roc349_factor_eq hfX (factors_spec c).1
  have h₂ := roc349_factor_eq huX (factors_spec c).1
  have h₃ := roc349_factor_eq hfY hgY
  have h₄ := roc349_factor_eq hgZ huZ
  have := quasiIso_iX a
  have := quasiIso_iX ba
  have := quasiIso_iX b
  have hqf : QuasiIso f := (quasiIso_iff_comp_left (iX a) f).mp (h₁.symm ▸ quasiIso_iX c)
  have hqu : QuasiIso u := (quasiIso_iff_comp_left (iX ba) u).mp (h₂.symm ▸ quasiIso_iX c)
  refine ⟨h₁, h₂, h₃, h₄, hqf, hqu, fun ha _ ↦ ?_⟩
  have := quasiIso_iY a ha
  exact (quasiIso_iff_comp_left (iX b) g).mp (h₃ ▸ quasiIso_comp (iY a) f)

end

/-- Paper: Complete Lemma A.3.3.24, p. 483. The three edge complexes map into the actual graph
on Y and Z based at X. The edges on X agree on X, and the two images of each of the
Y and Z factors agree before localization. Their quasi-isomorphisms implement the
composition of graph pullbacks. -/
theorem rank_one_edges (b : Fin k → P[e])
    (_ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i)))
    (_hb : ∀ j, (presentation b).lambda.IsLine (left e k (b j))) :
    let ba := fun j ↦ substitution a (b j)
    let c : Fin (e+k) → P[d] := Fin.addCases a ba
    ∃ (f : complex a ⟶ complex c) (g : complex b ⟶ complex c) (u : complex ba ⟶ complex c),
      iX a ≫ f = iX c ∧ iX ba ≫ u = iX c ∧ iY a ≫ f = iX b ≫ g ∧ iY b ≫ g = iY ba ≫ u ∧
      QuasiIso f ∧ QuasiIso u ∧ (IsChange a → IsChange b → QuasiIso g) := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩, ⟨u, hu⟩⟩ := roc349_triple_edges a b _ha _hb
  exact ⟨f, g, u, roc349_from_inclusions a b f g u hf hg hu⟩

/-- Paper: Complete Lemma A.3.3.24, p. 483. Rank-one polynomial substitutions, allowing zero,
compose under the derived graph pullbacks. -/
theorem pullback_rank_one (b : Fin k → P[e])
    (_ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i)))
    (_hb : ∀ j, (presentation b).lambda.IsLine (left e k (b j))) :
    pullback b ≫ pullback a = pullback (fun j ↦ substitution a (b j)) := by
  obtain ⟨f, g, u, h₁, h₂, h₃, h₄, -, hu, -⟩ := rank_one_edges a b _ha _hb
  have := hu
  have := isIso_Q_extendMap u
  have e₁ := Q_extendMap_comp (iX a) f
  have e₂ := Q_extendMap_comp (iX (fun j ↦ substitution a (b j))) u
  have e₃ := Q_extendMap_comp (iY a) f
  have e₄ := Q_extendMap_comp (iY b) g
  have e₅ := Q_extendMap_comp (iX b) g
  have e₆ := Q_extendMap_comp (iY (fun j ↦ substitution a (b j))) u
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃, e₅] at e₃
  rw [h₄, e₆] at e₄
  refine (existsUnique_pullback (fun j ↦ substitution a (b j))).unique ?_
    (pullback_spec (fun j ↦ substitution a (b j)))
  rw [← cancel_mono (DerivedCategory.Q.map (HomologicalComplex.extendMap u _)), Category.assoc,
    Category.assoc, ← e₂, e₁, ← Category.assoc (pullback a), pullback_spec a, ← e₃,
    ← Category.assoc, pullback_spec b, ← e₄]

/-- Paper: Complete Lemma A.3.3.25, p. 483. Two spans respecting the same polynomial section
give direct transport from the first graph to the third via that section. -/
theorem common_section {k' : ℕ} (b : Fin k → P[d]) (c : Fin k' → P[d]) :
    let Q := DerivedCategory.Q (C := ModuleCat.{0} S)
    let emb := ComplexShape.embeddingUpNat
    let s₁ := Q.map (HomologicalComplex.extendMap (iX a) emb)
    let s₂ := Q.map (HomologicalComplex.extendMap (iX b) emb)
    let s₃ := Q.map (HomologicalComplex.extendMap (iX c) emb)
    ∀ f g, s₁ ≫ f = s₂ → s₂ ≫ g = s₃ → s₁ ≫ (f ≫ g) = s₃ ∧ ∀ t, s₁ ≫ t = s₃ → t = f ≫ g := by
  intro Q emb s₁ s₂ s₃ f g h₁ h₂
  have := quasiIso_iX a
  have : IsIso s₁ := isIso_Q_extendMap (iX a)
  refine ⟨by rw [← Category.assoc, h₁, h₂], fun t ht ↦ ?_⟩
  rw [← cancel_epi s₁, ht, ← Category.assoc, h₁, h₂]

/-- Paper: Complete Lemma A.3.3.24, p. 483. The polynomial identity gives a nonconstant
rank-one substitution and nonzero graph transport. -/
theorem rank_one_witness :
    let a : Fin 1 → P[1] := MvPolynomial.X
    (∀ i, (presentation a).lambda.IsLine (left 1 1 (a i))) ∧ IsChange a ∧
      pullback a = 𝟙 _ ∧ pullback a ≠ 0 := by
  intro a
  have hline : ∀ i, (presentation a).lambda.IsLine (left 1 1 (a i)) := fun i ↦ by
    simpa only [a, left, MvPolynomial.rename_X] using (presentation_spec a).2.2 (Fin.castAdd 1 i)
  have hsub : substitution a = AlgHom.id S P[1] := MvPolynomial.aeval_X_left
  have hchange : IsChange a := ⟨rfl, by rw [hsub]; exact Function.bijective_id⟩
  have hcomp := pullback_rank_one a a hline hline
  have haa : (fun j ↦ substitution a (a j)) = a := by
    funext j; rw [hsub, AlgHom.id_apply]
  rw [haa] at hcomp
  have := quasiIso_iX a
  have := quasiIso_iY a hchange
  have := isIso_Q_extendMap (iX a)
  have := isIso_Q_extendMap (iY a)
  have hiso : IsIso (pullback a) := by
    have : IsIso (pullback a ≫ DerivedCategory.Q.map
        (HomologicalComplex.extendMap (iX a) ComplexShape.embeddingUpNat)) := by
      rw [pullback_spec a]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (DerivedCategory.Q.map (HomologicalComplex.extendMap (iX a) ComplexShape.embeddingUpNat))
  have hid : pullback a = 𝟙 _ := by
    rw [← cancel_epi (pullback a), hcomp, Category.comp_id]
  refine ⟨hline, hchange, hid, fun h0 ↦ not_isZero_Q_identityChart_one ?_⟩
  rw [Limits.IsZero.iff_id_eq_zero, ← hid, h0]

end Masullo.ADI.Graph
