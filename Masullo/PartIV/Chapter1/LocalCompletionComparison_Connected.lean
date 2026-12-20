module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
import Masullo.PartIV.Chapter1.LocalCompletionComparison_Connected_Imports

/-! Connectedness of mixed annuli after finite extension of coefficients. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {v : ChartPlace H}

open LocalChart

section

local notation "K" => v.w.adicCompletion H

private theorem finite_coeff (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : ∃ B : CoeffField v, Nonempty (L ≃ₐ[K] B.L) := by
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let top := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  let _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  let _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  let w := ValuativeRel.valuation L
  let _ := w.isEquiv_discreteNormalization.compatible
  let hg : @IsTopologicalAddGroup L top _ := inferInstance
  let _ := @IsTopologicalAddGroup.rightUniformSpace L _ top hg
  let _ := @isUniformAddGroup_of_addCommGroup L _ top hg
  let _ : Valued L (WithZero (Multiplicative ℤ)) :=
    Valued.mk w.discreteNormalization w.discreteNormalization.mem_nhds_zero_iff
  obtain ⟨t, ht⟩ := w.discreteNormalization_surjective (WithZero.exp (-1 : ℤ))
  have h (x : K) : Valued.v (algebraMap K L x) = Valued.v x ^ ramificationIndex K L := by
    apply inv_injective
    rw [← inv_pow, ← v.w.normalizedValuationWithZero_adicCompletion,
      ← normalizedValuationWithZero_algebraMap,
      normalizedValuationWithZero_eq_inv_discreteNormalization_valuation]
    rfl
  let B : CoeffField v := {
    L := L
    e := ⟨ramificationIndex K L, ramificationIndex_pos⟩
    extends_val := h
    uniformizer := t
    normalized := ht }
  exact ⟨B, ⟨AlgEquiv.refl⟩⟩

end

-- The coefficient and convolution arguments for mixed annuli specialize
-- the constructions in LocalChartResidue to the ground embedding K → L.
section

private theorem mixedConstant_exists {D : CoeffField v} {a b : ℚ}
    {ha : 0 < a} {hab : a < b} (A : LaurentChart D (.mixed a b ha hab)) (x : D.L) :
    ∃ y, ∀ i, A.coeff y i = if i.val = 0 then x else 0 := by
  let f : exponents v.p → D.L := fun i ↦ if i.val = 0 then x else 0
  have hc (r : ℚ) : Converges D r f := by
    intro c
    apply (Set.finite_singleton (0 : exponents v.p)).subset
    intro i hi
    exact Subtype.ext (Classical.byContradiction (fun h ↦ hi.1 (ite_eq_right h)))
  obtain ⟨y, hy⟩ := (A.range f).mpr ⟨hc _, hc _⟩
  exact ⟨y, congrFun hy⟩

private theorem constant_mul_coeff {D : CoeffField v} {B : Band} (A : LaurentChart D B)
    {x : D.L} {z : A.test.carrier} (hz : ∀ i, A.coeff z i = if i.val = 0 then x else 0)
    (y : A.test.carrier) (i : exponents v.p) : A.coeff (z * y) i = x * A.coeff y i := by
  have hs (j : exponents v.p) (hj : j ≠ 0) : A.coeff z j * A.coeff y (i - j) = 0 := by
    have hj' : j.val ≠ 0 := fun h ↦ hj (Subtype.ext h)
    rw [hz, ite_eq_right hj', zero_mul]
  rw [(A.convolution z y i).unique (hasSum_single 0 hs), sub_zero, hz,
    ite_eq_left (show (0 : exponents v.p).val = 0 from rfl)]

private def mixedConstant {D : CoeffField v} {a b : ℚ}
    {ha : 0 < a} {hab : a < b} (A : LaurentChart D (.mixed a b ha hab)) :
    D.L →+* A.test.carrier := by
  let f x := (mixedConstant_exists A x).choose
  have hf (x : D.L) (i : exponents v.p) :
      A.coeff (f x) i = if i.val = 0 then x else 0 := (mixedConstant_exists A x).choose_spec i
  exact {
    toFun := f
    map_one' := A.ext (fun i ↦ (hf 1 i).trans (A.one i).symm)
    map_zero' := A.ext (fun i ↦ by rw [hf, map_zero, Pi.zero_apply, ite_self])
    map_mul' := fun x y ↦ A.ext fun i ↦ by
      rw [hf, constant_mul_coeff A (hf x), hf, mul_ite, mul_zero]
    map_add' := fun x y ↦ A.ext fun i ↦ by
      rw [hf, map_add, Pi.add_apply, hf, hf]
      split <;> simp only [add_zero] }

private theorem mixedConstant_coeff {D : CoeffField v} {a b : ℚ}
    {ha : 0 < a} {hab : a < b} (A : LaurentChart D (.mixed a b ha hab))
    (x : D.L) (i : exponents v.p) :
    A.coeff (mixedConstant A x) i = if i.val = 0 then x else 0 :=
  (mixedConstant_exists A x).choose_spec i

private theorem valuationBall_mem_nhds {K : Type u} [Field K]
    [Valued K (WithZero (Multiplicative ℤ))] {x : K} (hx : x ≠ 0) :
    {y : K | Valued.v y < Valued.v x} ∈ 𝓝 0 := by
  have he : {y : K | Valued.v y < Valued.v x} =
      {y : K | Valued.v.restrict y < Valued.v.restrict x} :=
    Set.ext (fun y ↦ by
      change Valued.v y < Valued.v x ↔ Valued.v.restrict y < Valued.v.restrict x
      exact (Valuation.restrict_lt_iff Valued.v).symm)
  rw [he]
  exact (Valued.isOpen_ball K _).mem_nhds (by
    simpa only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff, map_zero] using
      (pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr hx)))

private theorem coeffField_algebraMap_continuous (D : CoeffField v) :
    Continuous (algebraMap (v.w.adicCompletion H) D.L) := by
  apply continuous_of_continuousAt_zero (algebraMap (v.w.adicCompletion H) D.L)
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero D.L _).tendsto_right_iff]
  intro γ _
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt
    (x := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) ((map_ne_zero _).mpr γ.ne_zero)
  have hπ : (v.π : v.w.adicCompletion H) ≠ 0 :=
    Valued.v.ne_zero_iff.mp (by rw [v.uniformizer]; exact WithZero.exp_ne_zero)
  apply Filter.mem_of_superset (valuationBall_mem_nhds (pow_ne_zero n hπ))
  intro x hx
  change Valued.v.restrict (algebraMap (v.w.adicCompletion H) D.L x) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, D.extends_val]
  have hv : Valued.v x ≤ WithZero.exp (-(n : ℤ)) := le_of_lt (by
    simpa only [Set.mem_ofPred_eq, map_pow, v.uniformizer, ← WithZero.exp_nsmul,
      nsmul_eq_mul, mul_neg_one] using hx)
  have h1 : Valued.v x ≤ 1 := hv.trans (WithZero.exp_le_one_iff.mpr (by omega))
  have hp := pow_le_pow_of_le_one zero_le h1 D.e.pos
  rw [pow_one] at hp
  exact hp.trans_lt (hv.trans_lt hn)

private theorem ground_ord (D : CoeffField v) (x : v.w.adicCompletion H) :
    ord D (algebraMap (v.w.adicCompletion H) D.L x) = ord (baseField v) x := by
  have he : (D.e : ℚ) ≠ 0 := by exact_mod_cast D.e.ne_zero
  have h₁ : ((baseField v).e : ℕ) = 1 := rfl
  simp only [ord, D.extends_val, WithZero.log_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    h₁, Nat.cast_one, div_one]
  rw [← mul_neg, mul_div_cancel_left₀ _ he]
  rfl

variable {a b : ℚ} {ha : 0 < a} {hab : a < b}

private theorem map_series {C D : CoeffField v}
    (A : LaurentChart C (.mixed a b ha hab)) (Z : LaurentChart D (.mixed a b ha hab))
    (τ : C.L →+* D.L) (ho : ∀ t, ord D (τ t) = ord C t) (ht : Continuous τ) :
    ∃ f : A.test.carrier →+* Z.test.carrier, ∀ x i, Z.coeff (f x) i = τ (A.coeff x i) := by
  have hc (x : A.test.carrier) (r : ℚ) (h : Converges C r (A.coeff x)) :
      Converges D r (τ ∘ A.coeff x) := by
    intro c
    refine (h c).subset fun i hi ↦ ⟨fun hz ↦ hi.1 (by rw [Function.comp_apply, hz, map_zero]), ?_⟩
    simpa only [weight, Function.comp_apply, ho] using hi.2
  choose g hg using fun x ↦ (Z.range (τ ∘ A.coeff x)).mpr
    ⟨hc x _ (A.expands x).1, hc x _ (A.expands x).2⟩
  let f : A.test.carrier →+* Z.test.carrier := {
    toFun := g
    map_zero' := Z.ext fun i ↦ by simp only [hg, map_zero, Pi.zero_apply, Function.comp_apply]
    map_one' := Z.ext fun i ↦ by
      rw [hg, Function.comp_apply, A.one, Z.one]
      split <;> simp only [map_one, map_zero]
    map_add' := fun x y ↦ Z.ext fun i ↦ by
      simp only [hg, map_add, Function.comp_apply, Pi.add_apply]
    map_mul' := fun x y ↦ Z.ext fun i ↦ by
      rw [hg, Function.comp_apply]
      have h := (A.convolution x y i).map τ ht
      apply HasSum.unique h
      simpa only [hg, Function.comp_def, map_mul] using Z.convolution (g x) (g y) i }

  exact ⟨f, fun x ↦ congrFun (hg x)⟩

end

section

variable {K L R Z : Type u} {I : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [CommRing R] [Algebra K R] [CommRing Z]

private theorem expand_basis {ι : Type u} [Fintype ι] (b : Module.Basis ι K L)
    (z : R ⊗[K] L) : ∃ f : ι → R, z = ∑ i, f i ⊗ₜ[K] b i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨fun i ↦ (b.repr y i) • x, ?_⟩
    simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, b.sum_repr]
  | add _ _ hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨fun i ↦ f i + g i, by rw [← Finset.sum_add_distrib]; simp only [TensorProduct.add_tmul]⟩

private theorem injective_tensor (a : R →+ (I → K)) (ha : Function.Injective a)
    (d : Z →+ (I → L)) (f : (R ⊗[K] L) →+* Z)
    (hf : ∀ x y i, d (f (x ⊗ₜ[K] y)) i = a x i • y) : Function.Injective f := by
  classical
  let b := Module.Free.chooseBasis K L
  apply (injective_iff_map_eq_zero f).mpr
  intro z hz
  obtain ⟨g, rfl⟩ := expand_basis b z
  have h (i : I) : ∑ j, a (g j) i • b j = 0 := by
    have e := congrFun (congrArg d hz) i
    simpa only [map_sum, Finset.sum_apply, hf, map_zero, Pi.zero_apply] using e
  have hg (j) : g j = 0 := by
    apply ha
    rw [map_zero]
    exact funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndependent _ (h i) j
  simp only [hg, TensorProduct.zero_tmul, Finset.sum_const_zero]

end

section

open Algebra.TensorProduct

variable {a b : ℚ} {ha : 0 < a} {hab : a < b}
local notation "K" => v.w.adicCompletion H
local notation "V" => v.w.adicCompletionIntegers H

private theorem mixed_connected {T : TowerParameter v M}
    {A : LaurentChart (baseField v) (.mixed a b ha hab)} (x : ChartPoint T A)
    (D : CoeffField v) (j : K →+* A.test.carrier)
    (hj : j.comp (v.w.adicCompletionIntegers H).subtype = x.toV) :
    letI := j.toAlgebra
    ∀ z : A.test.carrier ⊗[K] D.L, IsIdempotentElem z → z = 0 ∨ z = 1 := by
  let _ := j.toAlgebra
  obtain ⟨Z⟩ := laurentChart_nonempty D (.mixed a b ha hab)
  let _ := Z.domain
  let τ := algebraMap K D.L
  obtain ⟨f, hf⟩ := map_series A Z τ (ground_ord D) (coeffField_algebraMap_continuous D)
  have hfj : f.comp j = (mixedConstant Z).comp τ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors V)
    have hj' : j.comp (algebraMap V K) = x.toV := hj
    rw [RingHom.comp_assoc, hj']
    apply RingHom.ext
    intro u
    apply Z.ext
    intro i
    rw [RingHom.comp_apply, hf, x.constants, RingHom.comp_apply, RingHom.comp_apply,
      mixedConstant_coeff]
    split
    · rfl
    exact map_zero _
  let _ := ((mixedConstant Z).comp τ).toAlgebra
  let g : A.test.carrier →ₐ[K] Z.test.carrier := { toRingHom := f, commutes' := RingHom.congr_fun hfj }
  let c : D.L →ₐ[K] Z.test.carrier := { toRingHom := mixedConstant Z, commutes' := fun _ ↦ rfl }
  let m := lift g c (fun _ _ ↦ .all _ _)
  let ac : A.test.carrier →+ (exponents v.p → K) := A.coeff
  have he (r : A.test.carrier) (t : D.L) (i) :
      Z.coeff (m (r ⊗ₜ[K] t)) i = ac r i • t := by
    dsimp only [m]
    rw [lift_tmul, mul_comm, Algebra.smul_def, mul_comm (algebraMap K D.L _)]
    exact (constant_mul_coeff Z (mixedConstant_coeff Z t) (f r) i).trans
      (congrArg (t * ·) (hf r i))
  have hi := injective_tensor ac A.unique Z.coeff m.toRingHom he
  intro z hz
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hz.map m) with h|h
  · exact Or.inl (hi (h.trans (map_zero _).symm))
  · exact Or.inr (hi (h.trans (map_one _).symm))

end

section

variable {D : Place g}
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H

private def ConnectedOver (L : IntermediateField K (AlgebraicClosure K))
    (W : IntegralLocalTest M D.w.w) : Prop :=
  ∀ j : K →+* W.test.carrier, j.comp (D.w.w.adicCompletionIntegers H).subtype = W.toV →
    letI := j.toAlgebra
    ∀ z : W.test.carrier ⊗[K] L, IsIdempotentElem z → z = 0 ∨ z = 1

private theorem mixed_connected_over (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] {T : TowerParameter D.w M} {a b : ℚ} {ha : 0 < a} {hab : a < b}
    {A : LaurentChart (baseField D.w) (.mixed a b ha hab)} (x : ChartPoint T A) :
    ConnectedOver L x.testOverV := by
  obtain ⟨B, ⟨e⟩⟩ := finite_coeff L
  intro j hj
  let _ := j.toAlgebra
  intro z hz
  let d := Algebra.TensorProduct.congr (AlgEquiv.refl : x.testOverV.test.carrier ≃ₐ[K]
    x.testOverV.test.carrier) e
  rcases mixed_connected x B j hj (d z) (hz.map d) with h|h
  · exact Or.inl (d.injective (h.trans (map_zero _).symm))
  · exact Or.inr (d.injective (h.trans (map_one _).symm))

private theorem mixed_ratio {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a b : S.carrier) (ha : IsTopologicallyNilpotent a) (hb : IsUnit b) :
    ∀ᶠ n : ℕ in atTop, ∃ c ∈ S.plus, a ^ n = b * c := by
  obtain ⟨u, hu⟩ := hb.exists_right_inv
  have h : Tendsto (fun n : ℕ ↦ u * a ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using! (tendsto_const_nhds (x := u)).mul ha
  filter_upwards [h.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with n hn
  exact ⟨_, hn, by rw [← mul_assoc, hu, one_mul]⟩

private theorem mixed_factors (T : TowerParameter D.w M) (U : X M (generic D)) :
    ∃ (a b : ℚ) (ha : 0 < a) (hab : a < b), Factors T U.toIntegralLocalTest (.mixed a b ha hab) := by
  have hp := (generic_iff (D := D) U.toIntegralLocalTest).mp ⟨U, rfl⟩
  have hπ : IsTopologicallyNilpotent (U.toV D.w.π) := by
    rw [← RingHom.congr_fun U.comm D.w.π]
    have hn : IsTopologicallyNilpotent (D.w.π : K) :=
      Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le
    let j : K →+* U.test.carrier := U.coeff
    exact hn.map (show Continuous j from U.cont)
  have ht := T.punctured U.toIntegralLocalTest
  obtain ⟨n, hn, h₁, h₂⟩ := ((eventually_gt_atTop 1).and
    ((mixed_ratio U.test _ _ hπ ht.isUnit).and
      (mixed_ratio U.test _ _ ht.isTopologicallyNilpotent hp))).exists
  have h : (1 : ℚ) < n := by exact_mod_cast hn
  refine ⟨(n : ℚ)⁻¹, n, inv_pos.mpr (zero_lt_one.trans h), (inv_lt_one_of_one_lt₀ h).trans h, ?_⟩
  have hn' := Nat.zero_lt_of_lt hn
  simp only [Factors, Rat.inv_natCast_num_of_pos hn', Rat.inv_natCast_den_of_pos hn',
    Int.toNat_one, Rat.den_natCast, Rat.num_natCast, Int.toNat_natCast, pow_one]
  exact ⟨hp, h₁, h₂⟩

private theorem generic_arrow (W U : X M (generic D))
    (f : IntegralLocalTest.Hom W.toIntegralLocalTest U.toIntegralLocalTest) :
    Nonempty (Arrow (Zη D) W U) := by
  obtain ⟨a, -, hφ⟩ := (arrow_laws (Q := Zη D) U).1
  refine ⟨⟨a.a, a.allowed, f.hom, ?_, ?_⟩⟩
  · let w : K →+* W.test.carrier := W.coeff
    let u : K →+* U.test.carrier := U.coeff
    show f.hom.toRingHom.comp w = u
    apply IsLocalization.ringHom_ext (nonZeroDivisors V)
    have hW : w.comp (algebraMap V K) = W.toV := W.comm
    have hU : u.comp (algebraMap V K) = U.toV := U.comm
    rw [RingHom.comp_assoc, hW, hU]
    exact f.comm_toV
  · have h := a.point
    rw [hφ, PuncturedTowerPoint.map_id] at h
    exact f.map_pt.trans h

/-- Paper: Complete IV.1.6.3, pp. 391–392. A mixed annulus through any
generic test remains connected after a given finite extension of the
coefficient field. This uses the Laurent coordinates of IV.1.4.2. -/
theorem connected_generic_chart (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] (U : X M (Zη D).base) :
    ∃ W : X M (Zη D).base, Nonempty (Arrow (Zη D) W U) ∧
      letI := (W.coeff.comp (RingHom.id K)).toAlgebra
      ∀ z : W.test.carrier ⊗[K] L, IsIdempotentElem z → z = 0 ∨ z = 1 := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨a, b, ha, hab, h⟩ := mixed_factors T U
  obtain ⟨A⟩ := laurentChart_nonempty (baseField D.w) (.mixed a b ha hab)
  obtain ⟨x⟩ := chartPoint_nonempty T A
  obtain ⟨P, hP, -⟩ := x.mixed
  let W : X M (generic D) := ⟨P.integral, P.toK, P.continuous_toK, P.toK_map_plus, rfl⟩
  have hf : Nonempty (IntegralLocalTest.Hom P.integral U.toIntegralLocalTest) := by
    rw [hP]
    exact (x.factor_iff _).mp h
  have hc : ConnectedOver L P.integral := by rw [hP]; exact mixed_connected_over L x
  exact ⟨W, generic_arrow W U hf.some, hc P.toK rfl⟩

end

end Masullo.PartIV.Chapter1.LocalCompletion
