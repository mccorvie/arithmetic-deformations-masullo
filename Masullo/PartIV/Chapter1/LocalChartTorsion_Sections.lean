module

public import Masullo.PartIV.Chapter1.PerfectedDisc
import Masullo.PartIV.Chapter1.LocalChartTorsion_Sections_Imports

/-! Complete IV.1.4.2.1, pp. 386–387. Recover a section when its clopen
graph has been identified only over a nonempty part of the base.
We adapt the private Laurent approximation argument of PerfectedDisc
directly on the compact normalized spectrum, without passing through Spa. -/

public section
noncomputable section
namespace Masullo.PartIV.Chapter1.Torsion
open TauCeti RankOneSpectrum Filter Topology
open scoped TensorProduct nonZeroDivisors

universe u

variable {B : Type u} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier} {ρ : ℝ}

/-- Restriction of a normalized seminorm along the structure map. -/
@[expose] def basePoint {B : Type u} [CommRing B]
    {S : UniformTateTest B} {ϖ : S.carrier} {E : Type u} [CommRing E]
    [Algebra S.carrier E] (z : RankOneSpectrumOver S ϖ ρ E) : RankOneSpectrum S ϖ ρ where
  seminorm :=
    { toFun := fun a ↦ z.seminorm (algebraMap S.carrier E a)
      map_zero' := by simp only [map_zero]
      add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add _ _ _
      neg' := fun a ↦ by rw [map_neg]; exact map_neg_eq_map _ _
      map_one' := by simp only [map_one]
      map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
  continuous_seminorm := z.continuous_comap
  le_one_on_plus := z.le_one_on_plus
  normalized := z.normalized

section

open Polynomial in
/-- A monic relation bounds the value of an integral element by the values of its coefficients. -/
private theorem integral_seminorm_bound {A E : Type*} [CommRing A] [CommRing E] [Algebra A E]
    (p : A[X]) (hp : p.Monic) {a : E} (ha : aeval a p = 0) (q : MulRingSeminorm E) :
    q a ≤ max 1 (∑ i ∈ Finset.range p.natDegree, q (algebraMap A E (p.coeff i))) := by
  by_cases hle : q a ≤ 1
  · exact hle.trans (le_max_left _ _)
  have hpos : 1 < q a := lt_of_not_ge hle
  have hsum := ha
  rw [aeval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, hp, one_smul,
    add_eq_zero_iff_eq_neg] at hsum
  simp only [Algebra.smul_def] at hsum
  have hterm (i : ℕ) (hi : i ∈ Finset.range p.natDegree) :
      q (algebraMap A E (p.coeff i) * a ^ i) ≤
        q (algebraMap A E (p.coeff i)) * q a ^ (p.natDegree - 1) := by
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hpos.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
      (apply_nonneg q _)
  have hbound := (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q)
    (Finset.range p.natDegree) (fun i ↦ algebraMap A E (p.coeff i) * a ^ i)).trans
    (Finset.sum_le_sum hterm)
  rw [hsum, map_neg_eq_map, map_pow, ← Finset.sum_mul] at hbound
  by_cases hd : p.natDegree = 0
  · rw [hd, pow_zero, Finset.range_zero, Finset.sum_empty, zero_mul] at hbound
    exact (one_pos.not_ge hbound).elim
  · have hs : p.natDegree = p.natDegree - 1 + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)).symm
    conv_lhs at hbound => rw [hs, pow_succ, mul_comm]
    exact (le_of_mul_le_mul_right hbound (pow_pos (zero_lt_one.trans hpos) _)).trans
      (le_max_right _ _)

/-- Compactness follows from the closed seminorm equations and coordinatewise integral bounds. -/
theorem compactSpace_spectrumOver {B E : Type u} [CommRing B] [CommRing E]
    {S : UniformTateTest B} [Algebra S.carrier E] [Module.Finite S.carrier E]
    {ϖ : S.carrier} [CompactSpace (RankOneSpectrum S ϖ ρ)] :
    CompactSpace (RankOneSpectrumOver S ϖ ρ E) := by
  let e : RankOneSpectrumOver S ϖ ρ E → E → ℝ := fun x a ↦ x.seminorm a
  let b : RankOneSpectrum S ϖ ρ → S.carrier → ℝ := fun x a ↦ x.seminorm a
  let restrict : (E → ℝ) → (S.carrier → ℝ) := fun f a ↦ f (algebraMap S.carrier E a)
  have he : Topology.IsInducing e := ⟨rfl⟩
  have hb : IsCompact (Set.range b) := isCompact_range continuous_induced_dom
  have hrange : Set.range e = {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ a c, f (a * c) = f a * f c) ∧
      (∀ a c, f (a + c) ≤ f a + f c) ∧ (∀ a, f (-a) = f a) ∧ restrict f ∈ Set.range b} := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨map_zero x.seminorm, map_one x.seminorm, map_mul x.seminorm,
        map_add_le_add x.seminorm, map_neg_eq_map x.seminorm, (basePoint x), rfl⟩
    · rintro ⟨h0, h1, hm, ha, hn, x, hx⟩
      let q : MulRingSeminorm E :=
        { toFun := f, map_zero' := h0, add_le' := ha, neg' := hn, map_one' := h1, map_mul' := hm }
      have hq : (fun a ↦ q (algebraMap S.carrier E a)) = fun a ↦ x.seminorm a := hx.symm
      exact ⟨⟨q, hq.symm ▸ x.continuous_seminorm, fun a ha ↦
        (congrFun hq a).trans_le (x.le_one_on_plus a ha),
        (congrFun hq ϖ).trans x.normalized⟩, rfl⟩
  have hclosed : IsClosed (Set.range e) := by
    rw [hrange]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    have hc (a : E) : Continuous fun f : E → ℝ ↦ f a := continuous_apply a
    refine (isClosed_eq (hc 0) continuous_const).inter <|
      (isClosed_eq (hc 1) continuous_const).inter <| IsClosed.inter ?_ <|
      IsClosed.inter ?_ <| IsClosed.inter ?_ (hb.isClosed.preimage (continuous_pi fun _ ↦ hc _))
    · exact isClosed_iInter fun a ↦ isClosed_iInter fun c ↦ isClosed_eq (hc _) ((hc a).mul (hc c))
    · exact isClosed_iInter fun a ↦ isClosed_iInter fun c ↦ isClosed_le (hc _) ((hc a).add (hc c))
    · exact isClosed_iInter fun a ↦ isClosed_eq (hc _) (hc a)
  have hbdd (a : S.carrier) : ∃ C : ℝ, ∀ x : RankOneSpectrum S ϖ ρ, x.seminorm a ≤ C := by
    have h : Continuous fun x : RankOneSpectrum S ϖ ρ ↦ x.seminorm a :=
      (continuous_apply a).comp continuous_induced_dom
    obtain ⟨C, hC⟩ := (isCompact_range h).bddAbove
    exact ⟨C, fun x ↦ hC (Set.mem_range_self x)⟩
  choose C hC using hbdd
  have hcoord (a : E) : ∃ c : ℝ, ∀ x : RankOneSpectrumOver S ϖ ρ E, x.seminorm a ≤ c := by
    obtain ⟨p, hp, ha⟩ := Algebra.IsIntegral.isIntegral (R := S.carrier) a
    refine ⟨max 1 (∑ i ∈ Finset.range p.natDegree, C (p.coeff i)), fun x ↦ ?_⟩
    exact (integral_seminorm_bound p hp ha x.seminorm).trans <|
      max_le_max le_rfl (Finset.sum_le_sum fun i _ ↦ hC (p.coeff i) (basePoint x))
  choose c hc using hcoord
  have hsub : Set.range e ⊆ Set.univ.pi fun a ↦ Set.Icc 0 (c a) := by
    rintro _ ⟨x, rfl⟩ a -
    exact ⟨apply_nonneg x.seminorm a, hc a x⟩
  rw [← isCompact_univ_iff, he.isCompact_iff, Set.image_univ]
  exact (isCompact_univ_pi fun a ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

end

section
private theorem pdr_continuous (hϖ : Huber.IsPseudoUniformizer ϖ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (q : MulRingSeminorm S.carrier) (hq : ∀ a ∈ S.plus, q a ≤ 1) (hqϖ : q ϖ = ρ) :
    Continuous q := by
  obtain ⟨w, hw⟩ := hϖ.isUnit
  refine continuous_iff_continuousAt.mpr fun a ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ₁
  have hc : Continuous fun b : S.carrier ↦ ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hmem : ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (a - a) ∈ (S.plus : Set S.carrier) := by
    rw [sub_self, mul_zero]; exact S.plus.zero_mem
  filter_upwards [hc.continuousAt.preimage_mem_nhds (S.isOpen_plus.mem_nhds hmem)] with b hb
  have hb' : ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a) ∈ S.plus := hb
  have h1 : b - a = ϖ ^ n * (((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a)) := by
    rw [← mul_assoc, ← hw, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
      mul_inv_cancel, one_pow, Units.val_one, one_mul]
  have h2 : q (b - a) ≤ ρ ^ n := by
    rw [h1, map_mul, map_pow, hqϖ]
    exact mul_le_of_le_one_right (pow_nonneg hρ₀.le n) (hq _ hb')
  rw [Real.dist_eq]
  exact ((abs_sub_map_le_sub q b a).trans h2).trans_lt hn

end

section PddAbs

private theorem pdd_seminorm_eq_of_sub {A : Type*} [CommRing A] (p : MulRingSeminorm A) {a b : A}
    (h : p (a - b) = 0) : p a = p b := by
  have h' : p (b - a) = 0 := by rw [← neg_sub, map_neg_eq_map, h]
  refine le_antisymm ?_ ?_
  · have h1 := map_add_le_add p (a - b) b
    rwa [sub_add_cancel, h, zero_add] at h1
  · have h1 := map_add_le_add p (b - a) a
    rwa [sub_add_cancel, h', zero_add] at h1

private theorem pdd_exists_abs {A K : Type*} [CommRing A] [Field K] (ι : A →+* K)
    (p : MulRingSeminorm A) (h0 : ∀ a, ι a = 0 ↔ p a = 0)
    (hs : ∀ q : K, ∃ a b, ι b ≠ 0 ∧ q = ι a / ι b) :
    ∃ v : AbsoluteValue K ℝ, ∀ a, v (ι a) = p a := by
  have hwd : ∀ a b c d : A, ι b ≠ 0 → ι d ≠ 0 → ι a / ι b = ι c / ι d → p a / p b = p c / p d := by
    intro a b c d hb hd h
    rw [div_eq_div_iff hb hd, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, h0] at h
    have h1 := pdd_seminorm_eq_of_sub p h
    rw [map_mul, map_mul] at h1
    rw [div_eq_div_iff (fun hh ↦ hb ((h0 _).2 hh)) (fun hh ↦ hd ((h0 _).2 hh)), h1]
  choose n d hd hq using hs
  have hv : ∀ a b : A, ι b ≠ 0 → p (n (ι a / ι b)) / p (d (ι a / ι b)) = p a / p b :=
    fun a b hb ↦ hwd _ _ _ _ (hd _) hb (hq _).symm
  have hone : ∀ a : A, p (n (ι a)) / p (d (ι a)) = p a := fun a ↦ by
    have h := hv a 1 (by rw [map_one]; exact one_ne_zero)
    rwa [map_one, div_one, map_one, div_one] at h
  refine ⟨{ toFun := fun q ↦ p (n q) / p (d q)
            map_mul' := fun q r ↦ ?_
            nonneg' := fun q ↦ div_nonneg (apply_nonneg p _) (apply_nonneg p _)
            eq_zero' := fun q ↦ ?_
            add_le' := fun q r ↦ ?_ }, hone⟩
  · have h : q * r = ι (n q * n r) / ι (d q * d r) := by
      rw [map_mul, map_mul, mul_div_mul_comm, ← hq q, ← hq r]
    rw [h, hv _ _ (by rw [map_mul]; exact mul_ne_zero (hd q) (hd r)), map_mul, map_mul,
      mul_div_mul_comm]
  · have hdq : p (d q) ≠ 0 := fun hh ↦ hd q ((h0 _).2 hh)
    change p (n q) / p (d q) = 0 ↔ q = 0
    rw [div_eq_zero_iff, or_iff_left hdq, ← h0]
    constructor
    · intro h
      rw [hq q, h, zero_div]
    · intro h
      have h2 := hq q
      rw [h, eq_comm, div_eq_zero_iff, or_iff_left (h ▸ hd q)] at h2
      rw [h, h2]
  · have hdq : 0 < p (d q) := lt_of_le_of_ne (apply_nonneg p _)
      (fun hh ↦ hd q ((h0 _).2 hh.symm))
    have hdr : 0 < p (d r) := lt_of_le_of_ne (apply_nonneg p _)
      (fun hh ↦ hd r ((h0 _).2 hh.symm))
    have h : q + r = ι (n q * d r + d q * n r) / ι (d q * d r) := by
      rw [map_mul, map_add, map_mul, map_mul, ← div_add_div _ _ (hd q) (hd r), ← hq q, ← hq r]
    change p (n (q + r)) / p (d (q + r)) ≤ p (n q) / p (d q) + p (n r) / p (d r)
    rw [h, hv _ _ (by rw [map_mul]; exact mul_ne_zero (hd q) (hd r)),
      div_add_div _ _ hdq.ne' hdr.ne', map_mul]
    gcongr
    refine (map_add_le_add p _ _).trans ?_
    rw [map_mul, map_mul]

private theorem pdd_fraction_surj {A : Type*} [CommRing A] (I : Ideal A) [IsDomain (A ⧸ I)]
    (q : FractionRing (A ⧸ I)) : ∃ a b : A,
      ((algebraMap (A ⧸ I) (FractionRing (A ⧸ I))).comp (Ideal.Quotient.mk I)) b ≠ 0 ∧
      q = ((algebraMap (A ⧸ I) (FractionRing (A ⧸ I))).comp (Ideal.Quotient.mk I)) a /
        ((algebraMap (A ⧸ I) (FractionRing (A ⧸ I))).comp (Ideal.Quotient.mk I)) b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ I) q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := A ⧸ I) hb, rfl⟩

private theorem pdd_fraction_zero {A : Type*} [CommRing A] (I : Ideal A) [IsDomain (A ⧸ I)]
    (a : A) : ((algebraMap (A ⧸ I) (FractionRing (A ⧸ I))).comp (Ideal.Quotient.mk I)) a = 0 ↔
      a ∈ I := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- A normed field realizing a multiplicative seminorm. -/
theorem realize {E : Type u} [CommRing E] (p : MulRingSeminorm E) :
    ∃ (K : Type u) (_ : NormedField K) (f : E →+* K), ∀ a, ‖f a‖ = p a := by
  let I : Ideal E :=
    { carrier := {a | p a = 0}
      add_mem' := fun {a b} (ha : p a = 0) (hb : p b = 0) ↦
        le_antisymm ((map_add_le_add p a b).trans (by rw [ha, hb, add_zero])) (apply_nonneg p _)
      zero_mem' := map_zero p
      smul_mem' := fun r {a} (ha : p a = 0) ↦ by
        change p (r * a) = 0
        rw [map_mul, ha, mul_zero] }
  have hI : ∀ a, a ∈ I ↔ p a = 0 := fun _ ↦ Iff.rfl
  have hprime : I.IsPrime := by
    refine ⟨fun h ↦ ?_, fun {a b} h ↦ ?_⟩
    · have h1 := (hI 1).1 (h ▸ Submodule.mem_top)
      rw [map_one] at h1
      exact one_ne_zero h1
    · rw [hI, map_mul, mul_eq_zero] at h
      exact h
  have : IsDomain (E ⧸ I) := Ideal.Quotient.isDomain I
  obtain ⟨v, hv⟩ := pdd_exists_abs _ p
    (fun a ↦ (pdd_fraction_zero I a).trans (hI a)) (pdd_fraction_surj I)
  let j := (algebraMap (E ⧸ I) (FractionRing (E ⧸ I))).comp (Ideal.Quotient.mk I)
  let f := (WithAbs.equiv v).symm.toRingHom.comp j
  exact ⟨_, inferInstance, f, fun a ↦ (WithAbs.norm_toAbs_eq v (j a)).trans (hv a)⟩

private theorem pdd_isNonarchimedean {A : Type u} [CommRing A] (p : MulRingSeminorm A)
    (hn : ∀ n : ℕ, p n ≤ 1) : IsNonarchimedean p := by
  obtain ⟨K, _, f, h⟩ := realize p
  have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
    fun n ↦ by rw [← map_natCast f, h]; exact hn n
  intro a b
  rw [← h, ← h, ← h, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _
end PddAbs

section

open RingSeminorm in
/-- BGR Theorem 1.3.2/3 -/
private theorem pdr_zorn {R : Type*} [CommRing R] {σ : RingSeminorm R}
    (hpm : IsPowMul σ) {c : R} (hc : σ c ≠ 0) :
    ∃ α : MulRingSeminorm R, (∀ x, α x ≤ σ x) ∧ α c = σ c := by
  let P : (R → ℝ) → Prop := fun f ↦ ∃ τ : RingSeminorm R, ⇑τ = f ∧ IsPowMul τ ∧ τ 1 = 1 ∧
    τ c = σ c
  have hσ1 : σ 1 = 1 := (σ.seminorm_one_eq_one_iff_ne_zero hpm.map_one_le_one).2
    (RingSeminorm.ne_zero_iff.2 ⟨c, hc⟩)
  obtain ⟨m, hm_le, hm⟩ := zorn_ge_nonempty₀ {f | P f} (by
    intro C hCs hC y₀ hy₀
    have : Nonempty C := ⟨⟨y₀, hy₀⟩⟩
    choose p hp hppm hp1 hpc using fun z : C ↦ hCs z.property
    have hdir : Directed (· ≥ ·) (fun z : C ↦ (p z : R → ℝ)) := by
      simp only [hp]; exact hC.directedOn.directed_val
    refine ⟨iInfOfDirected p hdir, ⟨iInfOfDirected p hdir, rfl,
      isPowMul_iInfOfDirected p hdir hppm, ?_, ?_⟩, fun z hz a ↦ ?_⟩
    · rw [iInfOfDirected_apply]; simp only [hp1, ciInf_const]
    · rw [iInfOfDirected_apply]; simp only [hpc, ciInf_const]
    · exact (iInfOfDirected_le p hdir ⟨z, hz⟩ a).trans_eq (congrFun (hp ⟨z, hz⟩) a))
    (⇑σ) ⟨σ, rfl, hpm, hσ1, rfl⟩
  obtain ⟨τ, rfl, hτpm, hτ1, hτc⟩ := hm.prop
  -- minimality forces multiplicativity
  have hcmul (y : R) : τ (c * y) = τ c * τ y := by
    have hc0 : τ c ≠ 0 := hτc ▸ hc
    have hmem : P (seminormFromConst c τ) := ⟨_, rfl, seminormFromConst_isPowMul hτpm,
      seminormFromConst_one hc0 hτpm, (seminormFromConst_apply_c hc0 hτpm).trans hτc⟩
    have h := hm.eq_of_le hmem (fun a ↦ seminormFromConst_le_seminorm c τ a)
    rw [← h]
    exact seminormFromConst_const_mul hc0 hτpm y
  have hmul (d y : R) : τ (d * y) = τ d * τ y := by
    by_cases hd : τ d = 0
    · exact le_antisymm ((map_mul_le_mul τ d y).trans (by rw [hd])) (by
        rw [hd, zero_mul]; exact apply_nonneg τ _)
    · have hmem : P (seminormFromConst d τ) := ⟨_, rfl, seminormFromConst_isPowMul hτpm,
        seminormFromConst_one hd hτpm, (seminormFromConst_apply_of_isMul hd hτpm hcmul).trans hτc⟩
      have h := hm.eq_of_le hmem (fun a ↦ seminormFromConst_le_seminorm d τ a)
      rw [← h]
      exact seminormFromConst_const_mul hd hτpm y
  exact ⟨{ toAddGroupSeminorm := τ.toAddGroupSeminorm, map_one' := hτ1, map_mul' := hmul },
    hm_le, hτc⟩

/-- Exponents used to construct the gauge of a ring of definition. -/
private def pdr_exps {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (x : R) : Set ℤ :=
  {n | ((w⁻¹ ^ n : Rˣ) : R) * x ∈ A₀}

private theorem pdr_mem_exps {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (x : R) (n : ℤ) :
    n ∈ pdr_exps A₀ w x ↔ ((w⁻¹ ^ n : Rˣ) : R) * x ∈ A₀ := Iff.rfl

private theorem pdr_exps_anti {R : Type*} [CommRing R] {A₀ : Subring R} {w : Rˣ}
    (hw : (w : R) ∈ A₀) {x : R} {m n : ℤ} (hmn : m ≤ n) (hn : n ∈ pdr_exps A₀ w x) :
    m ∈ pdr_exps A₀ w x := by
  obtain ⟨k, rfl⟩ := Int.le.dest hmn
  have h : ((w⁻¹ ^ m : Rˣ) : R) * x = (w : R) ^ k * (((w⁻¹ ^ (m + k) : Rˣ) : R) * x) := by
    rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_add, zpow_natCast, inv_pow,
      mul_comm (w⁻¹ ^ m), mul_inv_cancel_left]
  rw [pdr_mem_exps, h]
  exact A₀.mul_mem (A₀.pow_mem hw k) hn

private noncomputable def pdr_gauge {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (ρ : ℝ)
    (x : R) : ℝ :=
  ⨅ n : pdr_exps A₀ w x, ρ ^ (n : ℤ)

variable {R : Type*} [CommRing R] {A₀ : Subring R} {w : Rˣ} {ρ : ℝ}

private theorem pdr_gauge_le (hρ₀ : 0 < ρ) {x : R} {n : ℤ} (hn : n ∈ pdr_exps A₀ w x) :
    pdr_gauge A₀ w ρ x ≤ ρ ^ n :=
  ciInf_le (f := fun n : pdr_exps A₀ w x ↦ ρ ^ (n : ℤ))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (zpow_pos hρ₀ _).le⟩ ⟨n, hn⟩

private theorem pdr_gauge_exists_lt {x : R} (hx : (pdr_exps A₀ w x).Nonempty) {r : ℝ}
    (hr : pdr_gauge A₀ w ρ x < r) : ∃ n ∈ pdr_exps A₀ w x, ρ ^ n < r := by
  have : Nonempty (pdr_exps A₀ w x) := hx.to_subtype
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨n, n.2, hn⟩

private theorem pdr_gauge_mul_le (hρ₀ : 0 < ρ) (hne : ∀ x, (pdr_exps A₀ w x).Nonempty) (x y : R) :
    pdr_gauge A₀ w ρ (x * y) ≤ pdr_gauge A₀ w ρ x * pdr_gauge A₀ w ρ y := by
  have hx : Nonempty (pdr_exps A₀ w x) := (hne x).to_subtype
  have hy : Nonempty (pdr_exps A₀ w y) := (hne y).to_subtype
  have h0 : 0 ≤ pdr_gauge A₀ w ρ y := Real.iInf_nonneg fun n ↦ (zpow_pos hρ₀ _).le
  rw [pdr_gauge.eq_def A₀ w ρ x, Real.iInf_mul_of_nonneg h0]
  refine le_ciInf fun n ↦ ?_
  rw [pdr_gauge.eq_def A₀ w ρ y, Real.mul_iInf_of_nonneg (zpow_pos hρ₀ _).le]
  refine le_ciInf fun m ↦ ?_
  rw [← zpow_add₀ hρ₀.ne']
  refine pdr_gauge_le hρ₀ ?_
  rw [pdr_mem_exps, zpow_add, Units.val_mul, mul_mul_mul_comm]
  exact A₀.mul_mem n.2 m.2

/-- The gauge bounds needed for the spectral test on a Laurent piece. -/
private theorem pdl_gaugeData (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hw : (w : R) ∈ A₀)
    (habs : ∀ x : R, ∃ n : ℕ, (w : R) ^ n * x ∈ A₀) :
    ∃ p : RingSeminorm R, IsNonarchimedean p ∧ (∀ a ∈ A₀, p a ≤ 1) ∧
      p w ≤ ρ ∧ p ((w⁻¹ : Rˣ) : R) ≤ ρ⁻¹ ∧
      ∀ a, p a < 1 → ∃ b ∈ A₀, a = w.val * b := by
  have hne (x : R) : (pdr_exps A₀ w x).Nonempty := by
    obtain ⟨n, hn⟩ := habs x
    refine ⟨-(n : ℤ), ?_⟩
    rw [pdr_mem_exps, zpow_neg, zpow_natCast, inv_pow, inv_inv, Units.val_pow_eq_pow_val]
    exact hn
  have hnn (x : R) : 0 ≤ pdr_gauge A₀ w ρ x := Real.iInf_nonneg fun n ↦ (zpow_pos hρ₀ _).le
  have hna (x y : R) : pdr_gauge A₀ w ρ (x + y) ≤ max (pdr_gauge A₀ w ρ x) (pdr_gauge A₀ w ρ y) := by
    refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨n, hn, hnr⟩ := pdr_gauge_exists_lt (hne x) ((le_max_left _ _).trans_lt hr)
    obtain ⟨m, hm, hmr⟩ := pdr_gauge_exists_lt (hne y) ((le_max_right _ _).trans_lt hr)
    have hmem : min n m ∈ pdr_exps A₀ w (x + y) := by
      rw [pdr_mem_exps, mul_add]
      exact A₀.add_mem (pdr_exps_anti hw (min_le_left n m) hn)
        (pdr_exps_anti hw (min_le_right n m) hm)
    refine (pdr_gauge_le hρ₀ hmem).trans_lt ?_
    rcases min_choice n m with h | h <;> rw [h] <;> assumption
  have hzero : pdr_gauge A₀ w ρ 0 = 0 := by
    refine le_antisymm (le_of_forall_gt fun r hr ↦ ?_) (hnn 0)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hρ₁
    refine (pdr_gauge_le hρ₀ (n := n) ?_).trans_lt (by rwa [zpow_natCast])
    rw [pdr_mem_exps, mul_zero]; exact A₀.zero_mem
  have hneg (x : R) : pdr_gauge A₀ w ρ (-x) = pdr_gauge A₀ w ρ x := by
    have h : pdr_exps A₀ w (-x) = pdr_exps A₀ w x := by
      ext n; rw [pdr_mem_exps, pdr_mem_exps, mul_neg, neg_mem_iff]
    rw [pdr_gauge, pdr_gauge, h]
  let p : RingSeminorm R :=
    { toFun := pdr_gauge A₀ w ρ
      map_zero' := hzero
      add_le' := fun x y ↦ (hna x y).trans (max_le_add_of_nonneg (hnn x) (hnn y))
      neg' := hneg
      mul_le' := pdr_gauge_mul_le hρ₀ hne }
  have hp_le (a : R) (ha : a ∈ A₀) : p a ≤ 1 := by
    refine (pdr_gauge_le hρ₀ (n := 0) ?_).trans_eq (zpow_zero ρ)
    rw [pdr_mem_exps, zpow_zero, Units.val_one, one_mul]; exact ha
  have hpw : p w ≤ ρ := by
    refine (pdr_gauge_le hρ₀ (n := 1) ?_).trans_eq (zpow_one ρ)
    rw [pdr_mem_exps, zpow_one, w.inv_mul]; exact A₀.one_mem
  have hpw' : p ((w⁻¹ : Rˣ) : R) ≤ ρ⁻¹ := by
    refine (pdr_gauge_le hρ₀ (n := -1) ?_).trans_eq (zpow_neg_one ρ)
    rw [pdr_mem_exps, zpow_neg_one, inv_inv, w.mul_inv]; exact A₀.one_mem
  refine ⟨p, hna, hp_le, hpw, hpw', fun a ha ↦ ?_⟩
  obtain ⟨m, hm, hlt⟩ := pdr_gauge_exists_lt (hne a) ha
  have hm' : 0 < m := lt_of_not_ge fun h ↦
    hlt.not_ge (one_le_zpow_of_nonpos₀ hρ₀ hρ₁.le h)
  have h := pdr_exps_anti hw (m := 1) (by omega) hm
  rw [pdr_mem_exps, zpow_one] at h
  exact ⟨_, h, by rw [← mul_assoc, w.mul_inv, one_mul]⟩

end

section Laurent

variable {R : Type u} [CommRing R] {O : Subring R} {w : Rˣ}

/-- The algebraic data needed on a Laurent piece, before any completion. -/
private structure PdlRing (O : Subring R) (w : Rˣ) : Prop where
  mem : w.val ∈ O
  absorb : ∀ x : R, ∃ n : ℕ, w.val ^ n * x ∈ O

private def PdlPoint (O : Subring R) (w : Rˣ) (ρ : ℝ) (q : MulRingSeminorm R) : Prop :=
  q w = ρ ∧ ∀ a ∈ O, q a ≤ 1

private theorem PdlPoint.ultra {q : MulRingSeminorm R} (h : PdlPoint O w ρ q) :
    IsNonarchimedean q :=
  pdd_isNonarchimedean q fun n ↦ h.2 _ (natCast_mem O n)

/-- The spectral criterion, including the case of an empty spectrum. -/
private theorem pdl_small (D : PdlRing O w) (h₀ : 0 < ρ) (h₁ : ρ < 1) {a : R}
    (ha : ∀ q, PdlPoint O w ρ q → q a < 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ b ∈ O, a ^ n = w.val * b := by
  obtain ⟨p, hna, hp, hw, hi, hd⟩ := pdl_gaugeData h₀ h₁ D.mem D.absorb
  have hp1 := hp 1 O.one_mem
  have hs : smoothingFun p a < 1 := by
    by_contra! h
    obtain ⟨q, hq, he⟩ := pdr_zorn (σ := smoothingSeminorm p hp1 hna)
      (isPowMul_smoothingFun p hp1) (c := a) (zero_lt_one.trans_le h).ne'
    have hle (b : R) := (hq b).trans (smoothingFun_le_self p b)
    have heq : q w = ρ := by
      refine le_antisymm ((hle _).trans hw) ?_
      have h' := mul_le_mul_of_nonneg_left ((hle _).trans hi) (apply_nonneg q w.val)
      rw [← map_mul, w.mul_inv, map_one, ← div_eq_mul_inv, le_div_iff₀ h₀, one_mul] at h'
      exact h'
    exact (h.trans_eq he.symm).not_gt (ha q ⟨heq, fun b hb ↦ (hle b).trans (hp _ hb)⟩)
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hs
  refine ⟨n, n.2, hd _ (lt_of_not_ge fun h ↦ hn.not_ge ?_)⟩
  exact Real.one_le_rpow h (by positivity)

open Polynomial in
private theorem pdl_integral (D : PdlRing O w) (h₀ : 0 < ρ) (h₁ : ρ < 1) {a : R}
    (ha : ∀ q, PdlPoint O w ρ q → q (a * (1 - a)) < 1) : IsIntegral O a := by
  obtain ⟨n, hn, b, hb, he⟩ := pdl_small D h₀ h₁ ha
  have ht : IsIntegral O (a * (1 - a)) := by
    apply IsIntegral.of_pow hn
    rw [he]
    exact isIntegral_algebraMap (x := (⟨_, O.mul_mem D.mem hb⟩ : O))
  nontriviality R
  have hp : (X : O[X]).degree < (X ^ 2 : O[X]).degree := by
    rw [degree_X, degree_X_pow]; norm_num
  refine IsIntegral.of_aeval_monic ((monic_X_pow 2).sub_of_left hp) ?_ ?_
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]; decide
  · rw [map_sub, map_pow, aeval_X, show a ^ 2 - a = -(a * (1 - a)) by ring]
    exact ht.neg

private theorem pdl_bound (D : PdlRing O w) {s : Set R} (hs : s.Finite)
    (hi : ∀ x ∈ s, IsIntegral O x) :
    ∃ k : ℕ, ∀ x ∈ Algebra.adjoin O s, w.val ^ k * x ∈ O := by
  classical
  obtain ⟨t, ht⟩ := fg_adjoin_of_finite hs hi
  choose m hm using D.absorb
  refine ⟨t.sup m, fun x hx ↦ ?_⟩
  have hx' : x ∈ Submodule.span O (t : Set R) := ht.symm ▸ hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := m) (show y ∈ t from hy))
    rw [hk, pow_add, mul_assoc]
    exact O.mul_mem (O.pow_mem D.mem _) (hm _)
  | zero => rw [mul_zero]; exact O.zero_mem
  | add _ _ _ _ h g => rw [mul_add]; exact O.add_mem h g
  | smul a x _ h =>
    rw [Subring.smul_def, smul_eq_mul, mul_left_comm]
    exact O.mul_mem a.property h

/-- Cubic iteration fixes both constants and squares the error at each of them. -/
private def pdl_iter (a : R) : ℕ → R
  | 0 => a
  | n + 1 => (pdl_iter a n) ^ 2 * (3 - 2 * pdl_iter a n)

private theorem pdl_compl (a : R) (n : ℕ) : 1 - pdl_iter a n = pdl_iter (1 - a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pdl_iter, pdl_iter, ← ih]; ring

private theorem pdl_map {T : Type u} [CommRing T] (i : R →+* T) (a : R) (n : ℕ) :
    i (pdl_iter a n) = pdl_iter (i a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pdl_iter, pdl_iter, map_mul, map_pow, map_sub, map_mul,
      map_ofNat, map_ofNat, ih]

private theorem pdl_iter_mem (K : Subring R) {a : R} (ha : a ∈ K) (n : ℕ) :
    pdl_iter a n ∈ K := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [pdl_iter]
    exact K.mul_mem (K.pow_mem ih _) (K.sub_mem (ofNat_mem K 3) (K.mul_mem (ofNat_mem K 2) ih))

private theorem pdl_factor (K : Subring R) {a : R} (ha : a ∈ K) (n : ℕ) :
    ∃ c ∈ K, pdl_iter a n = a ^ (n + 1) * c := by
  induction n with
  | zero => exact ⟨1, K.one_mem, by rw [pdl_iter, pow_one, mul_one]⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨a ^ n * c ^ 2 * (3 - 2 * pdl_iter a n), K.mul_mem
      (K.mul_mem (K.pow_mem ha _) (K.pow_mem hc _))
      (K.sub_mem (ofNat_mem K 3) (K.mul_mem (ofNat_mem K 2) (pdl_iter_mem K ha _))), ?_⟩
    rw [pdl_iter, h, pow_succ, pow_succ]
    ring

private theorem pdl_iter_lt {q : MulRingSeminorm R} (hq : PdlPoint O w ρ q)
    {a : R} (ha : q a < 1) (n : ℕ) : q (pdl_iter a n) < 1 := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    have h : q (3 - 2 * pdl_iter a n) ≤ 1 := by
      rw [sub_eq_add_neg]
      apply (hq.ultra _ _).trans
      rw [map_neg_eq_map, map_mul]
      exact max_le (hq.2 _ (ofNat_mem O 3)) ((mul_le_of_le_one_left
        (apply_nonneg _ _) (hq.2 _ (ofNat_mem O 2))).trans ih.le)
    rw [pdl_iter, map_mul, map_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) h).trans_lt
      (pow_lt_one₀ (apply_nonneg _ _) ih (by decide))

private def PdlNear (q : MulRingSeminorm R) (P : Prop) (a : R) : Prop :=
  (P → q (1 - a) < 1) ∧ (¬P → q a < 1)

private theorem PdlNear.iter {q : MulRingSeminorm R} {a : R} {P : Prop}
    (h : PdlNear q P a) (hq : PdlPoint O w ρ q) (n : ℕ) : PdlNear q P (pdl_iter a n) :=
  ⟨fun hp ↦ by rw [pdl_compl]; exact pdl_iter_lt hq (h.1 hp) _, fun hp ↦ pdl_iter_lt hq (h.2 hp) _⟩

private theorem PdlNear.cross {q : MulRingSeminorm R} {a b : R} {P : Prop}
    (ha : PdlNear q P a) (hb : PdlNear q P b) (hq : PdlPoint O w ρ q) :
    q (a * (1 - b)) < 1 := by
  have hc (x : R) (h : q x < 1) : q (1 - x) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (hq.ultra _ _).trans (by rw [map_one, map_neg_eq_map]; exact max_le le_rfl h.le)
  rw [map_mul]
  by_cases h : P
  · have h' := hc _ (ha.1 h)
    rw [sub_sub_cancel] at h'
    exact (mul_le_of_le_one_left (apply_nonneg _ _) h').trans_lt (hb.1 h)
  · exact (mul_le_of_le_one_right (apply_nonneg _ _) (hc _ (hb.2 h))).trans_lt (ha.2 h)

private theorem PdlNear.add {q : MulRingSeminorm R} {a b : R} {P : Prop}
    (ha : PdlNear q P a) (hq : PdlPoint O w ρ q) (hb : q b < 1) : PdlNear q P (a + b) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hq.ultra _ _).trans_lt (max_lt (ha.2 h) hb)⟩
  rw [← sub_sub, sub_eq_add_neg (1 - a)]
  exact (hq.ultra _ _).trans_lt (max_lt (ha.1 h) (by rwa [map_neg_eq_map]))

/-- Two approximations of the same characteristic function converge to orthogonal
factors after complementing one of them. All estimates are in the original subring,
even if the spectral seminorm does not induce the original topology. -/
private theorem pdl_cross (D : PdlRing O w) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    {a b : R} (h : ∀ q, PdlPoint O w ρ q → ∃ P, PdlNear q P a ∧ PdlNear q P b)
    (d : ℕ → R) (hd : ∀ n, d n ∈ Algebra.adjoin O ({a, b} : Set R)) (k : ℕ) :
    ∀ᶠ n in atTop, ∃ c ∈ O, pdl_iter a n * (1 - pdl_iter b n) * d n = w.val ^ k * c := by
  let K := (Algebra.adjoin O ({a, b} : Set R)).toSubring
  have ha : a ∈ K := Algebra.subset_adjoin (Set.mem_insert a _)
  have hb : b ∈ K := Algebra.subset_adjoin (Set.mem_insert_of_mem a rfl)
  have hO (x : R) (hx : x ∈ O) : x ∈ K :=
    (Algebra.adjoin O ({a, b} : Set R)).algebraMap_mem ⟨x, hx⟩
  obtain ⟨l, hl⟩ := pdl_bound D ((Set.finite_singleton b).insert a) (by
    intro x hx
    apply pdl_integral D h₀ h₁
    intro q hq
    obtain ⟨P, hqa, hqb⟩ := h q hq
    rcases hx with rfl | rfl
    · exact hqa.cross hqa hq
    · exact hqb.cross hqb hq)
  obtain ⟨m, -, c, hc, he⟩ := pdl_small D h₀ h₁ (a := a * (1 - b)) (by
    intro q hq
    obtain ⟨P, hqa, hqb⟩ := h q hq
    exact hqa.cross hqb hq)
  filter_upwards [eventually_ge_atTop (m * (k + l))] with n hn
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hn.trans (show n ≤ n + 1 from Nat.le_succ n))
  obtain ⟨x, hx, ex⟩ := pdl_factor K ha n
  obtain ⟨y, hy, ey⟩ := pdl_factor K (K.sub_mem K.one_mem hb) n
  let z := c ^ (k + l) * (a * (1 - b)) ^ r * (x * y) * d n
  have hz : z ∈ K := K.mul_mem (K.mul_mem (K.mul_mem (K.pow_mem (hO c hc) _)
    (K.pow_mem (K.mul_mem ha (K.sub_mem K.one_mem hb)) _)) (K.mul_mem hx hy)) (hd n)
  refine ⟨_, hl z hz, ?_⟩
  rw [pdl_compl, ex, ey, mul_mul_mul_comm, ← mul_pow, hr, pow_add, pow_mul, he, mul_pow, pow_add]
  dsimp only [z]
  ring

private theorem pdl_agree (D : PdlRing O w) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    {a b : R} (h : ∀ q, PdlPoint O w ρ q → ∃ P, PdlNear q P a ∧ PdlNear q P b) :
    ∃ n : ℕ, ∃ c ∈ O, pdl_iter a n - pdl_iter b n = w.val * c := by
  have h' : ∀ q, PdlPoint O w ρ q → ∃ P, PdlNear q P b ∧ PdlNear q P a :=
    fun q hq ↦ (h q hq).imp fun _ hx ↦ hx.symm
  obtain ⟨n, ⟨c, hc, ec⟩, ⟨d, hd, ed⟩⟩ := ((pdl_cross D h₀ h₁ h (fun _ ↦ 1)
    (fun _ ↦ one_mem _) 1).and (pdl_cross D h₀ h₁ h' (fun _ ↦ 1) (fun _ ↦ one_mem _) 1)).exists
  refine ⟨n, c - d, O.sub_mem hc hd, ?_⟩
  rw [mul_one, pow_one] at ec ed
  rw [mul_sub, ← ec, ← ed]
  ring

variable {T : Type u} [CommRing T]

private def pdl_restrict (i : R →+* T) (q : MulRingSeminorm T) : MulRingSeminorm R where
  toFun a := q (i a)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  neg' a := by rw [map_neg, map_neg_eq_map]
  map_mul' a b := by rw [map_mul, map_mul]
  add_le' a b := by rw [map_add]; exact map_add_le_add q _ _

private theorem pdl_lift [Algebra R T] (f : R) [IsLocalization.Away f T]
    {q : MulRingSeminorm R} (hf : 1 ≤ q f) :
    ∃ p : MulRingSeminorm T, pdl_restrict (algebraMap R T) p = q := by
  obtain ⟨K, _, i, hi⟩ := realize q
  have hu : IsUnit (i f) := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp
    ((hi f).symm ▸ (zero_lt_one.trans_le hf)))
  let j := IsLocalization.Away.lift (S := T) f hu
  refine ⟨{ toFun a := ‖j a‖
            map_zero' := by rw [map_zero, norm_zero]
            map_one' := by rw [map_one, norm_one]
            neg' a := by rw [map_neg, norm_neg]
            map_mul' a b := by rw [map_mul, norm_mul]
            add_le' a b := by rw [map_add]; exact norm_add_le _ _ }, ?_⟩
  refine MulRingSeminorm.ext fun x ↦ ?_
  exact (congrArg (‖·‖) (IsLocalization.Away.lift_eq (S := T) f hu x)).trans (hi x)

private theorem pdl_adjoin [Algebra R T] {p : MulRingSeminorm T} {s : Set T}
    (hp : PdlPoint O w ρ (pdl_restrict (algebraMap R T) p)) (hs : ∀ a ∈ s, p a ≤ 1) :
    PdlPoint (Algebra.adjoin O s).toSubring (Units.map (algebraMap R T) w) ρ p := by
  have hna : IsNonarchimedean p := pdd_isNonarchimedean p fun n ↦ by
    have h : p (algebraMap R T n) ≤ 1 := hp.2 _ (natCast_mem O n)
    rwa [map_natCast] at h
  refine ⟨hp.1, fun a ha ↦ ?_⟩
  replace ha : a ∈ Algebra.adjoin O s := ha
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact hs a h
  | algebraMap a => exact hp.2 _ a.property
  | add a b _ _ h g => exact (hna a b).trans (max_le h g)
  | mul a b _ _ h g =>
    rw [map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) h).trans g

private theorem pdl_away [Algebra R T] (D : PdlRing O w) (f : R) [IsLocalization.Away f T]
    {s : Set T} (hs : IsLocalization.Away.invSelf f ∈ s) :
    PdlRing (Algebra.adjoin O s).toSubring (Units.map (algebraMap R T) w) := by
  let K := Algebra.adjoin O s
  refine ⟨K.algebraMap_mem ⟨_, D.mem⟩, fun x ↦ ?_⟩
  obtain ⟨m, a, he⟩ := IsLocalization.Away.surj f x
  obtain ⟨n, hn⟩ := D.absorb a
  refine ⟨n, ?_⟩
  have h : algebraMap R T (w.val ^ n * a) ∈ K := K.algebraMap_mem ⟨_, hn⟩
  rw [map_mul, map_pow, ← he] at h
  have g := K.mul_mem h (K.pow_mem (Algebra.subset_adjoin hs) m)
  rwa [mul_assoc, mul_assoc, pow_mul_pow_eq_one m (IsLocalization.Away.mul_invSelf f), mul_one] at g

/-- Split a Laurent polynomial into its positive and negative parts, as in
TauCeti.Algebra.toSubmodule_adjoin_pair_eq_sup_of_mul_eq_one (Apache 2.0). -/
private theorem pdl_split [Algebra R T] {f : R} {g c : T} (he : algebraMap R T f * g = 1)
    (hc : c ∈ Algebra.adjoin O {algebraMap R T f, g}) :
    ∃ x ∈ Algebra.adjoin O ({f} : Set R), ∃ y ∈ Algebra.adjoin O ({g} : Set T),
      algebraMap R T x + y = c := by
  have hle : (Algebra.adjoin O {algebraMap R T f, g}).toSubmodule ≤
      (Algebra.adjoin O {algebraMap R T f}).toSubmodule ⊔ (Algebra.adjoin O {g}).toSubmodule := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro m hm
    obtain ⟨i, j, rfl⟩ := (Submonoid.mem_closure_pair _ _ m).mp hm
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := (le_total j i).imp Nat.exists_eq_add_of_le' Nat.exists_eq_add_of_le
    · rw [pow_add, mul_assoc, pow_mul_pow_eq_one j he, mul_one]
      exact Submodule.mem_sup_left (pow_mem (Algebra.self_mem_adjoin_singleton O _) k)
    · rw [pow_add, ← mul_assoc, pow_mul_pow_eq_one i he, one_mul]
      exact Submodule.mem_sup_right (pow_mem (Algebra.self_mem_adjoin_singleton O _) k)
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (hle hc)
  rw [Subalgebra.mem_toSubmodule, ← Set.image_singleton, Algebra.adjoin_algebraMap] at hx
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hx
  exact ⟨a, ha, y, hy, rfl⟩

private theorem pdl_inv_le {p : MulRingSeminorm T} {a b : T} (he : a * b = 1) (ha : 1 ≤ p a) :
    p b ≤ 1 :=
  (le_mul_of_one_le_left (apply_nonneg p b) ha).trans_eq
    (by rw [← map_mul, he, map_one])

private theorem pdl_glue [Algebra R T] (D : PdlRing O w) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (U : MulRingSeminorm R → Prop) (f : R) [IsLocalization.Away f T] (a : R) (b : T)
    (ha : ∀ q, PdlPoint O w ρ q → q f ≤ 1 → PdlNear q (U q) a)
    (hb : ∀ p, PdlPoint O w ρ (pdl_restrict (algebraMap R T) p) →
      1 ≤ p (algebraMap R T f) → PdlNear p (U (pdl_restrict (algebraMap R T) p)) b) :
    ∃ x, ∀ q, PdlPoint O w ρ q → PdlNear q (U q) x := by
  let i := algebraMap R T
  let g : T := IsLocalization.Away.invSelf f
  have hg : i f * g = 1 := IsLocalization.Away.mul_invSelf f
  let K := Algebra.adjoin O {i f, g}
  have hK : PdlRing K.toSubring (Units.map i w) :=
    pdl_away D f (Set.mem_insert_of_mem _ rfl)
  obtain ⟨n, c, hc, he⟩ := pdl_agree hK h₀ h₁ (a := i a) (b := b) (by
    intro p hp
    let q := pdl_restrict i p
    have hq : PdlPoint O w ρ q := ⟨hp.1, fun x hx ↦ hp.2 _ (K.algebraMap_mem ⟨x, hx⟩)⟩
    have hl : q f ≤ 1 := hp.2 _ (Algebra.subset_adjoin (Set.mem_insert _ _))
    have hr : 1 ≤ p (i f) := by
      have h : p g ≤ 1 := hp.2 _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))
      exact (show 1 = p (i f) * p g by rw [← map_mul, hg, map_one]).trans_le
        (mul_le_of_le_one_right (apply_nonneg _ _) h)
    have h := ha q hq hl
    refine ⟨U q, ⟨fun hu ↦ ?_, h.2⟩, hb p hq hr⟩
    rw [← map_one i, ← map_sub]
    exact h.1 hu)
  obtain ⟨x, hx, y, hy, rfl⟩ := pdl_split (O := O) hg hc
  refine ⟨pdl_iter a n - w.val * x, fun q hq ↦ ?_⟩
  rcases le_total (q f) 1 with hl | hr
  · have hl' : q x ≤ 1 := by
      apply (pdl_adjoin (T := R) (p := q) (s := {f}) (O := O) (w := w) (ρ := ρ)
        hq (by simpa only [Set.mem_singleton_iff, forall_eq])).2 _ hx
    rw [sub_eq_add_neg]
    apply ((ha q hq hl).iter hq n).add hq
    rw [map_neg_eq_map, map_mul, hq.1]
    exact (mul_le_of_le_one_right h₀.le hl').trans_lt h₁
  · obtain ⟨p, rfl⟩ := pdl_lift (T := T) f hr
    have hp := pdl_adjoin (s := {g}) hq
      (by simpa only [Set.mem_singleton_iff, forall_eq] using pdl_inv_le (p := p) hg hr)
    have hy' : p y ≤ 1 := hp.2 _ hy
    have he' : i (pdl_iter a n - w.val * x) = pdl_iter b n + i w.val * y := by
      change pdl_iter (i a) n - pdl_iter b n = i w.val * (i x + y) at he
      rw [map_sub, pdl_map, map_mul]
      linear_combination he
    have hw : p (i w.val) = ρ := hq.1
    have h' := ((hb p hq hr).iter hp n).add hp
      (b := i w.val * y) (by
        rw [map_mul, hw]; exact (mul_le_of_le_one_right h₀.le hy').trans_lt h₁)
    rw [← he'] at h'
    refine ⟨fun hu ↦ ?_, h'.2⟩
    have h := h'.1 hu
    rwa [← map_one i, ← map_sub] at h

private def PdlOpposite (q r : MulRingSeminorm R) (a : R) : Prop :=
  (q a < 1 ∧ 1 < r a) ∨ (r a < 1 ∧ 1 < q a)

/-- A finite family separating the two parts of a partition by strict Laurent
inequalities gives an approximation on the whole spectrum. Split along weak
inequalities so the two inductive hypotheses both apply on the overlap. -/
private theorem pdl_approx (h₀ : 0 < ρ) (h₁ : ρ < 1) (n : ℕ) :
    ∀ {R : Type u} [CommRing R] {O : Subring R} {w : Rˣ}, PdlRing O w →
      ∀ (U : MulRingSeminorm R → Prop) (s : List R), s.length = n →
      (∀ q r, PdlPoint O w ρ q → PdlPoint O w ρ r → U q → ¬U r →
        ∃ a ∈ s, PdlOpposite q r a) →
      ∃ x, ∀ q, PdlPoint O w ρ q → PdlNear q (U q) x := by
  induction n with
  | zero =>
    intro R _ O w D U s hs h
    have hs' := List.length_eq_zero_iff.mp hs
    subst s
    by_cases hu : ∃ q, PdlPoint O w ρ q ∧ U q
    · obtain ⟨q, hq, hqu⟩ := hu
      refine ⟨1, fun r hr ↦ ⟨fun _ ↦ by rw [sub_self, map_zero]; exact zero_lt_one, fun hru ↦ ?_⟩⟩
      obtain ⟨a, ha, -⟩ := h q r hq hr hqu hru
      exact (List.not_mem_nil ha).elim
    · exact ⟨0, fun q hq ↦ ⟨fun hqu ↦ (hu ⟨q, hq, hqu⟩).elim,
        fun _ ↦ by rw [map_zero]; exact zero_lt_one⟩⟩
  | succ n ih =>
    intro R _ O w D U s hs h
    cases s with
    | nil => simp only [List.length_nil, Nat.zero_ne_add_one] at hs
    | cons f s =>
      have hs' : s.length = n := Nat.succ.inj hs
      let L := (Algebra.adjoin O ({f} : Set R)).toSubring
      have hOL : O ≤ L := fun a ha ↦ (Algebra.adjoin O ({f} : Set R)).algebraMap_mem ⟨a, ha⟩
      have DL : PdlRing L w := ⟨hOL D.mem, fun a ↦ (D.absorb a).imp fun _ ha ↦ hOL ha⟩
      have left (q) (hq : PdlPoint L w ρ q) : PdlPoint O w ρ q ∧ q f ≤ 1 :=
        ⟨⟨hq.1, fun a ha ↦ hq.2 _ (hOL ha)⟩, hq.2 _ (Algebra.self_mem_adjoin_singleton O f)⟩
      obtain ⟨a, ha⟩ := ih DL U s hs' (by
        intro q r hq hr hqu hru
        obtain ⟨x, hx, ho⟩ := h q r (left q hq).1 (left r hr).1 hqu hru
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (ho.elim (fun h' ↦ h'.2.not_ge (left r hr).2)
            (fun h' ↦ h'.2.not_ge (left q hq).2)).elim
        · exact ⟨_, hx, ho⟩)
      let T := Localization.Away f
      let i := algebraMap R T
      let g : T := IsLocalization.Away.invSelf f
      let K := Algebra.adjoin O ({g} : Set T)
      have DK : PdlRing K.toSubring (Units.map i w) := pdl_away D f rfl
      have right (q) (hq : PdlPoint K.toSubring (Units.map i w) ρ q) :
          PdlPoint O w ρ (pdl_restrict i q) ∧ 1 ≤ pdl_restrict i q f := by
        refine ⟨⟨hq.1, fun x hx ↦ hq.2 _ (K.algebraMap_mem ⟨x, hx⟩)⟩, ?_⟩
        have h' : q g ≤ 1 := hq.2 _ (Algebra.self_mem_adjoin_singleton O g)
        exact (show 1 = q (i f) * q g by
          rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]).trans_le
          (mul_le_of_le_one_right (apply_nonneg _ _) h')
      obtain ⟨b, hb⟩ := ih DK (fun p ↦ U (pdl_restrict i p)) (s.map i)
        ((List.length_map _).trans hs') (by
          intro q r hq hr hqu hru
          obtain ⟨x, hx, ho⟩ := h _ _ (right q hq).1 (right r hr).1 hqu hru
          rcases List.mem_cons.mp hx with hxf | hx
          · subst x
            exact (ho.elim (fun h' ↦ h'.1.not_ge (right q hq).2)
              (fun h' ↦ h'.1.not_ge (right r hr).2)).elim
          · exact ⟨i x, List.mem_map.mpr ⟨x, hx, rfl⟩, ho⟩)
      apply pdl_glue D h₀ h₁ U f a b
      · exact fun q hq hf ↦ ha q (pdl_adjoin (T := R) (p := q) (O := O) (w := w) (ρ := ρ)
          hq (by simpa only [Set.mem_singleton_iff, forall_eq]))
      · exact fun p hp hf ↦ hb p (pdl_adjoin hp (by
          simpa only [Set.mem_singleton_iff, forall_eq] using
            pdl_inv_le (p := p) (IsLocalization.Away.mul_invSelf f) hf))

variable [TopologicalSpace R] [IsTopologicalRing R]

private theorem pdl_tendsto (hw : IsTopologicallyNilpotent w.val) (hO : Huber.IsBounded (O : Set R))
    {u : ℕ → R} (hu : ∀ k : ℕ, ∀ᶠ n in atTop, ∃ c ∈ O, u n = w.val ^ k * c) :
    Tendsto u atTop (𝓝 0) := by
  refine tendsto_def.mpr fun U hU ↦ ?_
  obtain ⟨k, hk⟩ := hO.exists_pow_mul_subset hw hU
  filter_upwards [hu k] with n hn
  obtain ⟨c, hc, he⟩ := hn
  exact hk ⟨_, rfl, _, hc, he.symm⟩

private theorem pdl_limit (D : PdlRing O w) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hw : IsTopologicallyNilpotent w.val) (hO : Huber.IsBounded (O : Set R))
    {a : R} (ha : ∀ q, PdlPoint O w ρ q → ∃ P, PdlNear q P a) :
    Tendsto (fun n ↦ pdl_iter a n * (1 - pdl_iter a n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ pdl_iter a (n + 1) - pdl_iter a n) atTop (𝓝 0) := by
  have h : ∀ q, PdlPoint O w ρ q → ∃ P, PdlNear q P a ∧ PdlNear q P a :=
    fun q hq ↦ (ha q hq).imp fun _ h ↦ ⟨h, h⟩
  constructor
  · apply pdl_tendsto hw hO
    intro k
    filter_upwards [pdl_cross D h₀ h₁ h (fun _ ↦ 1) (fun _ ↦ one_mem _) k] with n hn
    simpa only [mul_one] using hn
  · let K := (Algebra.adjoin O ({a, a} : Set R)).toSubring
    have hK (n) : 2 * pdl_iter a n - 1 ∈ K :=
      K.sub_mem (K.mul_mem (ofNat_mem K 2) (pdl_iter_mem K (Algebra.subset_adjoin
        (Set.mem_insert _ _)) _)) K.one_mem
    apply pdl_tendsto hw hO
    intro k
    filter_upwards [pdl_cross D h₀ h₁ h (fun n ↦ 2 * pdl_iter a n - 1) hK k] with n hn
    obtain ⟨c, hc, he⟩ := hn
    exact ⟨c, hc, by rw [← he, pdl_iter]; ring⟩

private theorem pdl_idem [T2Space R] (D : PdlRing O w) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hw : IsTopologicallyNilpotent w.val) (hO : Huber.IsBounded (O : Set R))
    (conv : ∀ u : ℕ → R, Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0) →
      ∃ e, Tendsto u atTop (𝓝 e))
    (U : MulRingSeminorm R → Prop) {a : R} (ha : ∀ q, PdlPoint O w ρ q → PdlNear q (U q) a) :
    ∃ e : R, IsIdempotentElem e ∧
      ∀ q, PdlPoint O w ρ q → Continuous q → (U q ↔ q e ≠ 0) := by
  obtain ⟨ht, hu⟩ := pdl_limit D h₀ h₁ hw hO (a := a) fun q hq ↦ ⟨_, ha q hq⟩
  obtain ⟨e, he⟩ := conv _ hu
  have he' : e * (1 - e) = 0 :=
    tendsto_nhds_unique (he.mul (tendsto_const_nhds.sub he)) ht
  rw [mul_sub, mul_one, sub_eq_zero] at he'
  have hid : IsIdempotentElem e := he'.symm
  refine ⟨e, hid, fun q hq hc ↦ ?_⟩
  have hlim := (hc.tendsto 0).comp (show Tendsto (fun n ↦ e - pdl_iter a n) atTop (𝓝 0) from
    sub_self e ▸ (tendsto_const_nhds.sub he : Tendsto (fun n ↦ e - pdl_iter a n) atTop (𝓝 (e - e))))
  rw [map_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const zero_lt_one).exists
  have h := ((ha q hq).iter hq n).add hq (b := e - pdl_iter a n) hn
  rw [add_sub_cancel] at h
  refine ⟨fun hU hzero ↦ ?_, fun hne ↦ by_contra fun hU ↦ ?_⟩
  · have h' := hq.ultra e (1 - e)
    rw [add_sub_cancel, map_one, hzero] at h'
    exact (max_lt zero_lt_one (h.1 hU)).not_ge h'
  · exact (h.2 hU).ne ((hid.map q).eq_zero_or_one.resolve_left hne)

end Laurent

section FiniteTopology

/-- Convergence in a finite étale algebra follows by retracting a finite free module. -/
private theorem pdl_complete (S : UniformTateTest B) (E : Type u) [CommRing E]
    [Algebra S.carrier E] [Module.Finite S.carrier E] [Algebra.Etale S.carrier E]
    [TopologicalSpace E] [IsModuleTopology S.carrier E] [IsTopologicalRing E] :
    T2Space E ∧ ∀ u : ℕ → E, Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0) →
      ∃ e, Tendsto u atTop (𝓝 e) := by
  have : Module.FinitePresentation S.carrier E :=
    .of_finite_of_finitePresentation S.carrier E
  have : Module.Projective S.carrier E := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, f, g, -, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective S.carrier E
  have cg := IsModuleTopology.continuous_of_linearMap g
  have cf := IsModuleTopology.continuous_of_linearMap f
  refine ⟨.of_injective_continuous hg cg, fun u hu ↦ ?_⟩
  have hi (i : Fin m) : ∃ x, Tendsto (fun n ↦ g (u n) i) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    have h := (((continuous_apply i).comp cg).tendsto 0).comp hu
    simpa only [Function.comp_def, map_zero, Pi.zero_apply, map_sub, Pi.sub_apply] using h
  choose x hx using hi
  refine ⟨f x, ((cf.tendsto x).comp (tendsto_pi_nhds.mpr hx : Tendsto
    (fun n ↦ g (u n)) atTop (𝓝 x))).congr fun n ↦ ?_⟩
  exact DFunLike.congr_fun hfg (u n)

-- As in the finite-algebra topology argument of PerfectedDisc, take
-- the left order of a lattice. Here no ideal of definition upstairs is needed.
open scoped Pointwise in
/-- The multipliers of a spanning lattice form an open bounded subring.
Every basic neighbourhood obtained by scaling the lattice is stable under
these multipliers, which gives boundedness directly. -/
private theorem multiplier_lattice {A E : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing E] [Algebra A E] [Module.Finite A E]
    [TopologicalSpace E] [IsModuleTopology A E] [IsTopologicalRing E]
    (P : Huber.PairOfDefinition A) :
    ∃ O : Subring E, IsOpen (O : Set E) ∧ Huber.IsBounded (O : Set E) ∧
      ∀ a ∈ P.ringOfDefinition, algebraMap A E a ∈ O := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := E)
  let M := Submodule.span P.ringOfDefinition (s : Set E)
  have hM : Submodule.span A (M : Set E) = ⊤ :=
    (Submodule.span_span_of_tower _ _ _).trans hs
  have hb := P.hasBasis_nhds_zero_idealOfDefinition_pow_smul (Submodule.fg_span s.finite_toSet) hM
  let O := M.leftOrder.toSubring
  refine ⟨O, ?_, ?_, fun a ha ↦ M.leftOrder.algebraMap_mem ⟨a, ha⟩⟩
  · have hfg : (M * M).FG := by
      rw [Submodule.span_mul_span]
      exact Submodule.fg_span (s.finite_toSet.mul s.finite_toSet)
    obtain ⟨j, hj⟩ := P.exists_pow_smul_le M hfg
      (by simp only [hM, Submodule.top_coe, Set.subset_univ])
    exact O.toAddSubgroup.isOpen_of_mem_nhds
      (mem_of_superset (hb.mem_of_mem (i := j) trivial) (Submodule.smul_subset_leftOrder hj))
  · rw [Huber.isBounded_iff]
    intro U hU
    obtain ⟨n, -, hn⟩ := hb.mem_iff.mp hU
    refine ⟨_, hb.mem_of_mem (i := n) trivial, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    apply hn
    change x * y ∈ P.idealOfDefinition ^ n • M
    rw [mul_comm]
    refine Submodule.smul_induction_on hx (fun a ha b hb ↦ ?_) (fun b c hb hc ↦ ?_)
    · rw [mul_smul_comm]
      exact Submodule.smul_mem_smul ha (Submodule.mem_leftOrder_iff.mp hy b hb)
    · rw [mul_add]
      exact Submodule.add_mem _ hb hc

end FiniteTopology

section
variable {E : Type u} [CommRing E]
private theorem pdv_between (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (n : ℕ) (m : ℤ), a ^ n < ρ ^ m ∧ ρ ^ m < b ^ n := by
  have hb := ha.trans_lt hab
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ₀ ((div_lt_one₀ hb).mpr hab)
  rw [div_pow, div_lt_iff₀ (pow_pos hb n), mul_comm] at hn
  exact ⟨n, exists_zpow_btwn_of_lt_mul hn (pow_pos hb n) hρ₀ hρ₁⟩

private theorem pdv_zpow (q : MulRingSeminorm E) (w : Eˣ) (m : ℤ) :
    q ((w ^ m : Eˣ) : E) = q w ^ m := by
  let f := Units.map q.toMonoidWithZeroHom.toMonoidHom
  exact (congrArg Units.val (map_zpow f w m)).trans (Units.val_zpow_eq_zpow_val (f w) m)

private theorem pdv_separate (w : Eˣ) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (q r : MulRingSeminorm E) (hq : q w = ρ) (hr : r w = ρ) (hne : q ≠ r) :
    ∃ a, PdlOpposite q r a := by
  have step (p t : MulRingSeminorm E) (hp : p w = ρ) (ht : t w = ρ)
      (x : E) (h : p x < t x) : ∃ a, p a < 1 ∧ 1 < t a := by
    obtain ⟨n, m, h', h''⟩ := pdv_between h₀ h₁ (apply_nonneg _ _) h
    refine ⟨x ^ n * ((w ^ (-m) : Eˣ) : E), ?_, ?_⟩
    · rw [map_mul, map_pow, pdv_zpow, hp, zpow_neg, ← div_eq_mul_inv]
      exact (div_lt_one (zpow_pos h₀ m)).mpr h'
    · rw [map_mul, map_pow, pdv_zpow, ht, zpow_neg, ← div_eq_mul_inv]
      exact (one_lt_div (zpow_pos h₀ m)).mpr h''
  obtain ⟨x, hx⟩ : ∃ x, q x ≠ r x := by
    by_contra! he
    exact hne (MulRingSeminorm.ext he)
  rcases hx.lt_or_gt with h | h
  · exact (step q r hq hr x h).imp fun _ ↦ Or.inl
  · exact (step r q hr hq x h).imp fun _ ↦ Or.inr

private theorem pdv_finite {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {V : Set X} (hV : IsClopen V) (q : X → MulRingSeminorm E)
    (hc : ∀ a, Continuous fun x ↦ q x a)
    (w : Eˣ) (h₀ : 0 < ρ) (h₁ : ρ < 1) (hw : ∀ x, q x w = ρ)
    (hne : ∀ x ∈ V, ∀ y ∉ V, q x ≠ q y) :
    ∃ s : List E, ∀ x ∈ V, ∀ y ∉ V, ∃ a ∈ s, PdlOpposite (q x) (q y) a := by
  let W (a : E) : Set (X × X) := {z | PdlOpposite (q z.1) (q z.2) a}
  have ho (a : E) : IsOpen (W a) := by
    have h (f : X × X → X) (hf : Continuous f) (g : X × X → X) (hg : Continuous g) :
        IsOpen {z | q (f z) a < 1 ∧ 1 < q (g z) a} :=
      (isOpen_lt ((hc a).comp hf) continuous_const).inter (isOpen_lt continuous_const ((hc a).comp hg))
    exact (h _ continuous_fst _ continuous_snd).union (h _ continuous_snd _ continuous_fst)
  have hk := hV.isClosed.isCompact.prod hV.isOpen.isClosed_compl.isCompact
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover W ho (by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact Set.mem_iUnion.mpr (pdv_separate w h₀ h₁ (q x) (q y) (hw x) (hw y) (hne x hx y hy)))
  refine ⟨s.toList, fun x hx y hy ↦ ?_⟩
  obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.mp (hs (show (x, y) ∈ V ×ˢ Vᶜ from ⟨hx, hy⟩))
  exact ⟨a, Finset.mem_toList.mpr ha, h⟩

private theorem pdv_idem {E X : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    [T2Space E] [TopologicalSpace X] [CompactSpace X]
    {O : Subring E} {w : Eˣ} (D : PdlRing O w) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hw : IsTopologicallyNilpotent w.val) (hO : Huber.IsBounded (O : Set E))
    (conv : ∀ u : ℕ → E, Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0) →
      ∃ e, Tendsto u atTop (𝓝 e))
    {V : Set X} (hV : IsClopen V) (q : X → MulRingSeminorm E)
    (hc : ∀ a, Continuous fun x ↦ q x a) (ht : ∀ x, Continuous (q x))
    (hp : ∀ x, PdlPoint O w ρ (q x))
    (hs : ∀ p, PdlPoint O w ρ p → ∃ x, q x = p)
    (hne : ∀ x ∈ V, ∀ y ∉ V, q x ≠ q y) :
    ∃ e : E, IsIdempotentElem e ∧ ∀ x, x ∈ V ↔ q x e ≠ 0 := by
  let U (p : MulRingSeminorm E) := ∃ x ∈ V, q x = p
  obtain ⟨s, hsep⟩ := pdv_finite hV q hc w h₀ h₁ (fun x ↦ (hp x).1) hne
  obtain ⟨a, ha⟩ := pdl_approx h₀ h₁ s.length D U s rfl (by
    rintro p r - hr ⟨x, hx, rfl⟩ hru
    obtain ⟨y, rfl⟩ := hs r hr
    exact hsep x hx y fun hy ↦ hru ⟨y, hy, rfl⟩)
  obtain ⟨e, he, h⟩ := pdl_idem D h₀ h₁ hw hO conv U ha
  refine ⟨e, he, fun x ↦ Iff.trans ?_ (h _ (hp x) (ht x))⟩
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦
    by_contra fun hx ↦ hne y hy x hx hyx⟩

variable [TopologicalSpace E] [IsTopologicalRing E] [Algebra S.carrier E] [IsModuleTopology S.carrier E]
private theorem pdv_total (y : RankOneSpectrumOver S ϖ ρ E) : Continuous y.seminorm := by
  obtain ⟨K, _, f, h⟩ := realize y.seminorm
  have hf : Continuous f := by
    refine IsModuleTopology.continuous_of_ringHom (R := S.carrier) f ?_
    refine continuous_of_continuousAt_zero _ ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hc := y.continuous_comap.tendsto 0
    simp only [map_zero] at hc
    exact hc.congr fun a ↦ (h _).symm
  exact hf.norm.congr h

private theorem pdv_bounded (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ₀ : 0 < ρ) (hi : Continuous (algebraMap S.carrier E))
    (y : RankOneSpectrumOver S ϖ ρ E) (x : E) (hx : Huber.IsPowerBounded x) :
    y.seminorm x ≤ 1 := by
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ρ) h
  have ht := (hx.pow n).isTopologicallyNilpotent_mul (hϖ.map hi).isTopologicallyNilpotent
  have hc := ((pdv_total y).tendsto 0).comp ht
  rw [map_zero] at hc
  obtain ⟨k,hk⟩ := (hc.eventually (gt_mem_nhds zero_lt_one)).exists
  rw [Function.comp_apply, map_pow, map_mul, map_pow, y.normalized] at hk
  exact hk.not_ge (one_le_pow₀ ((div_lt_iff₀ hρ₀).mp hn).le)

end

private theorem cutClopen (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {E : Type u} [CommRing E] [Algebra S.carrier E]
    [Module.Finite S.carrier E] [Algebra.Etale S.carrier E]
    (V : Set (RankOneSpectrumOver S ϖ ρ E)) (hσ : IsClopen V) :
    ∃ e : E, IsIdempotentElem e ∧ ∀ y : RankOneSpectrumOver S ϖ ρ E,
      y ∈ V ↔ y.seminorm e ≠ 0 := by
  let _ : TopologicalSpace E := moduleTopology S.carrier E
  have : IsModuleTopology S.carrier E := inferInstance
  have : IsTopologicalRing E := IsModuleTopology.isTopologicalRing S.carrier E
  have hi := continuous_algebraMap S.carrier E
  obtain ⟨w, hw⟩ := hϖ.isUnit.map (algebraMap S.carrier E)
  have ht : IsTopologicallyNilpotent w.val := hw.symm ▸ (hϖ.map hi).isTopologicallyNilpotent
  have hb : Huber.IsBounded (S.plus : Set S.carrier) :=
    (Huber.IsUniform.isBounded_powerBoundedSubring (A := S.carrier)).subset S.le_powerBounded
  obtain ⟨P, hP⟩ := Huber.exists_pairOfDefinition_ringOfDefinition_eq S.plus S.isOpen_plus hb
  obtain ⟨O, ho, hO, hQ⟩ := multiplier_lattice (E := E) P
  rw [hP] at hQ
  have D : PdlRing O w := by
    refine ⟨hw.symm ▸ hQ _ (S.mem_plus_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent),
      fun a ↦ ?_⟩
    have h : Tendsto (fun n : ℕ ↦ w.val ^ n * a) atTop (𝓝 0) := by
      simpa only [zero_mul] using Tendsto.mul_const a ht
    exact (h.eventually (ho.mem_nhds O.zero_mem)).exists
  obtain ⟨hT, conv⟩ := pdl_complete S E
  have : CompactSpace (RankOneSpectrum S ϖ ρ) := compactSpace_rankOneSpectrum hϖ hρ₀ hρ₁
  have : CompactSpace (RankOneSpectrumOver S ϖ ρ E) := compactSpace_spectrumOver
  refine pdv_idem D hρ₀ hρ₁ ht hO conv hσ (fun y ↦ y.seminorm)
    (fun a ↦ (continuous_apply a).comp continuous_induced_dom) pdv_total ?_ ?_
    (fun x hx y hy e ↦ hy (RankOneSpectrumOver.ext e ▸ hx))
  · exact fun y ↦ ⟨by rw [hw, y.normalized], fun a ha ↦ pdv_bounded hϖ hρ₀ hi y a
      (hO.isPowerBounded_of_mem ha)⟩
  · intro p hp
    have hq : ∀ a ∈ S.plus, p (algebraMap S.carrier E a) ≤ 1 :=
      fun a ha ↦ hp.2 _ (hQ a ha)
    have hn : p (algebraMap S.carrier E ϖ) = ρ := hw ▸ hp.1
    exact ⟨⟨p, pdr_continuous hϖ hρ₀ hρ₁ (pdl_restrict (algebraMap S.carrier E) p) hq hn, hq, hn⟩, rfl⟩

variable {E : Type u} [CommRing E] [Algebra S.carrier E]

/-- The values of a rational point are determined by its seminorm, even after embedding
the completed residue field in a larger normed field. -/
theorem ringMaps_eq_of_norms (x : RankOneSpectrum S ϖ ρ)
    {L : Type u} [NormedField L] (f : E →+* L) (s : E →+* CompletedResidueField x)
    (i : CompletedResidueField x →+* L) (hi : ∀ y, ‖i y‖ = ‖y‖)
    (hf : ∀ a, f (algebraMap S.carrier E a) = i (x.residueMap a))
    (hs : ∀ a, s (algebraMap S.carrier E a) = x.residueMap a)
    (hn : ∀ r, ‖f r‖ = ‖s r‖) (r : E) :
    f r = i (s r) := by
  let K := CompletedResidueField x
  have hc : Continuous i := ((AddMonoidHomClass.isometry_iff_norm i).mpr hi).continuous
  have he : (fun z : K ↦ ‖f r - i z‖) = (fun z : K ↦ ‖s r - z‖) := by
    refine x.denseRange_residueFracMap.equalizer (continuous_const.sub hc).norm
      (continuous_const.sub continuous_id).norm ?_
    funext t
    have : IsDomain (S.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
    obtain ⟨a, b, hb, rfl⟩ := pdd_fraction_surj x.kerIdeal t
    have hb' : x.residueMap b ≠ 0 := by
      rw [← x.residueFracMap_mk]
      exact (map_ne_zero x.residueFracMap).mpr hb
    have h := hn (r * algebraMap S.carrier E b - algebraMap S.carrier E a)
    rw [map_sub, map_mul, hf, hf, map_sub, map_mul, hs, hs] at h
    dsimp only [Function.comp_apply]
    rw [map_div₀, RingHom.comp_apply, RingHom.comp_apply, residueFracMap_mk, residueFracMap_mk,
      map_div₀, ← mul_div_cancel_right₀ (f r) ((map_ne_zero i).mpr hb'),
      ← sub_div, ← mul_div_cancel_right₀ (s r) hb', ← sub_div, norm_div, norm_div,
      hi, h]
  have h := congrFun he (s r)
  rw [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h
  exact h

/-- A single geometric point means rank one at its image. -/
private theorem pdg_rank_one (A R L : Type u) [CommRing A] [CommRing R] [Field L]
    [Algebra A R] [Module.Finite A R] [Algebra.Etale A R] [Algebra A L] [IsAlgClosed L]
    (h : ∃! _ : R →ₐ[A] L, True) :
    Module.rankAtStalk R ((IsLocalRing.closedPoint L).comap (algebraMap A L)) = 1 := by
  obtain ⟨f, -, hf⟩ := h
  let j := AlgHom.liftEquiv A L R L
  have heq (g k : L ⊗[A] R →ₐ[L] L) : g = k :=
    j.symm.injective ((hf _ trivial).trans (hf _ trivial).symm)
  obtain ⟨n, ⟨b⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun L (L ⊗[A] R)
  have hle : n ≤ 1 := by
    by_contra! hn
    let i : Fin n := ⟨0, by omega⟩
    let k : Fin n := ⟨1, hn⟩
    let t : Fin n → L := fun l ↦ if l = i then 1 else 0
    have h' := heq ((Pi.evalAlgHom L (fun _ : Fin n ↦ L) i).comp b.toAlgHom)
      ((Pi.evalAlgHom L (fun _ : Fin n ↦ L) k).comp b.toAlgHom)
    have he : b (b.symm t) i = b (b.symm t) k := DFunLike.congr_fun h' (b.symm t)
    rw [b.apply_symm_apply] at he
    have hk : k ≠ i := fun eq ↦ absurd (congrArg Fin.val eq) one_ne_zero
    have hi : t i = 1 := ite_eq_left rfl
    have ht : t k = 0 := ite_eq_right hk
    exact one_ne_zero (hi.symm.trans (he.trans ht))
  have hn : n ≠ 0 := by
    intro h0
    subst n
    have : Nontrivial (L ⊗[A] R) := (j f).domain_nontrivial
    exact zero_ne_one (b.injective (Subsingleton.elim _ _))
  rw [← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free,
    b.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hn1 : n = 1 := by omega
  rw [hn1, Nat.cast_one, Pi.one_apply]

/-- The restriction of a point of the finite algebra is the given base point. -/
@[expose] def overPoint (y : RankOneSpectrumOver S ϖ ρ E) (x : RankOneSpectrum S ϖ ρ) : Prop :=
  ∀ a, y.seminorm (algebraMap S.carrier E a) = x.seminorm a

/-- A rational lift lies above its base point. -/
theorem over_lift (x : RankOneSpectrum S ϖ ρ)
    (σ : letI := x.residueMap.toAlgebra; E →ₐ[S.carrier] CompletedResidueField x) :
    overPoint (x.liftPoint σ) x := by
  let _ := x.residueMap.toAlgebra
  intro a
  have ha : σ (algebraMap S.carrier E a) = x.residueMap a := σ.commutes _
  rw [liftPoint_seminorm, ha, norm_residueMap]

private def singletonFibre (x : RankOneSpectrum S ϖ ρ)
    (σ : letI := x.residueMap.toAlgebra; E →ₐ[S.carrier] CompletedResidueField x) (e : E) :=
  ∀ y : RankOneSpectrumOver S ϖ ρ E, overPoint y x →
    (x.liftPoint σ = y ↔ y.seminorm e ≠ 0)

variable (x : RankOneSpectrum S ϖ ρ)
    (σ : letI := x.residueMap.toAlgebra; E →ₐ[S.carrier] CompletedResidueField x)

private theorem point_eq (e : E) (he : singletonFibre x σ e) (L : Type u) [NormedField L]
    [NormedAlgebra (CompletedResidueField x) L]
    (f : E →+* L)
    (hf : ∀ a, f (algebraMap S.carrier E a) =
      algebraMap (CompletedResidueField x) L (x.residueMap a))
    (hne : f e ≠ 0) (r : E) :
    f r = algebraMap (CompletedResidueField x) L (σ r) := by
  let v : MulRingSeminorm E :=
    { toFun := fun z ↦ ‖f z‖
      map_zero' := by rw [map_zero, norm_zero]
      map_one' := by rw [map_one, norm_one]
      map_mul' := fun a b ↦ by rw [map_mul, norm_mul]
      add_le' := fun a b ↦ by rw [map_add]; exact norm_add_le _ _
      neg' := fun a ↦ by rw [map_neg, norm_neg] }
  have hv (a) : v (algebraMap S.carrier E a) = x.seminorm a := by
    change ‖f _‖ = _
    rw [hf, norm_algebraMap', norm_residueMap]
  let y : RankOneSpectrumOver S ϖ ρ E :=
    ⟨v, (funext hv).symm ▸ x.continuous_seminorm, fun a ha ↦ (hv a).trans_le (x.le_one_on_plus a ha),
      (hv _).trans x.normalized⟩

  have hw := (he y hv).mpr (norm_ne_zero_iff.mpr hne)
  have hwv (a : E) : ‖σ a‖ = v a :=
    (liftPoint_seminorm x σ a).symm.trans (congrArg (fun z ↦ z.seminorm a) hw)
  let _ := x.residueMap.toAlgebra
  exact ringMaps_eq_of_norms x f σ.toRingHom (algebraMap _ L)
    (fun _ ↦ norm_algebraMap' _ _) hf σ.commutes (fun a ↦ (hwv a).symm) r

private theorem point_unit (e : E) (he : singletonFibre x σ e) : IsUnit (σ e) := by
  have h := (he _ (over_lift x σ)).mp rfl
  rw [liftPoint_seminorm, norm_ne_zero_iff] at h
  exact isUnit_iff_ne_zero.mpr h

private theorem point_unique (e : E) (hid : IsIdempotentElem e)
    (he : singletonFibre x σ e) (L : Type u) [NormedField L]
    [NormedAlgebra (CompletedResidueField x) L] [Algebra S.carrier L]
    (hL : ∀ a, algebraMap S.carrier L a =
      algebraMap (CompletedResidueField x) L (x.residueMap a)) :
    ∃! _ : Localization.Away e →ₐ[S.carrier] L, True := by
  let _ := x.residueMap.toAlgebra
  let σ' : E →ₐ[S.carrier] L :=
    { (algebraMap (CompletedResidueField x) L).comp σ.toRingHom with
      commutes' := fun a ↦ by
        have ha : σ (algebraMap S.carrier E a) = x.residueMap a := σ.commutes a
        exact (congrArg (algebraMap (CompletedResidueField x) L) ha).trans (hL a).symm }
  have hu : IsUnit (σ' e) := (point_unit x σ e he).map (algebraMap (CompletedResidueField x) L)
  refine ⟨IsLocalization.Away.liftAlgHom e hu, trivial, fun f _ ↦ ?_⟩
  apply AlgHom.ext
  intro u
  obtain ⟨r, rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e hid u
  let g := f.comp (IsScalarTower.toAlgHom S.carrier E (Localization.Away e))
  have hge : IsUnit (g e) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e).map f
  exact (point_eq x σ e he L g.toRingHom
    (fun a ↦ (g.commutes a).trans (hL a)) hge.ne_zero r).trans
    (IsLocalization.Away.lift_eq (S := Localization.Away e) (g := σ'.toRingHom) e hu r).symm

-- Compare every stalk to this one using the generic point of the domain.
private theorem sheet_bijective [IsDomain S.carrier]
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) [Module.Finite S.carrier E] [Algebra.Etale S.carrier E]
    (e : E) (hid : IsIdempotentElem e) (he : singletonFibre x σ e) :
    Function.Bijective (algebraMap S.carrier (Localization.Away e)) := by
  let R := Localization.Away e
  have : Module.Finite S.carrier R :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom S.carrier E R).toLinearMap
      (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e hid)
  apply Module.algebraMap_bijective_of_rankAtStalk
  funext p
  let K := CompletedResidueField x
  have hn : ∃ t : K, 1 < ‖t‖ :=
    ⟨(x.residueMap ϖ)⁻¹, by rw [norm_inv, norm_residueMap, x.normalized]; exact (one_lt_inv₀ hρ₀).2 hρ₁⟩
  let _ : NontriviallyNormedField K := .mk hn
  have : IsUltrametricDist K := x.isUltrametricDist_completedResidueField
  let L := AlgebraicClosure K
  let _ : NormedField L := spectralNorm.normedField K L
  let _ : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  let _ : Algebra S.carrier L := ((algebraMap K L).comp x.residueMap).toAlgebra
  have hL : ∀ a, algebraMap S.carrier L a = algebraMap K L (x.residueMap a) := fun _ ↦ rfl
  let q := (IsLocalRing.closedPoint L).comap (algebraMap S.carrier L)

  let η : PrimeSpectrum S.carrier := ⟨⊥, Ideal.isPrime_bot⟩
  have hp : η ≤ p := (bot_le : (⊥ : Ideal S.carrier) ≤ p.asIdeal)
  have hq : η ≤ q := (bot_le : (⊥ : Ideal S.carrier) ≤ q.asIdeal)
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat R hp).symm.trans
    ((Module.rankAtStalk_eq_of_le_of_finite_of_flat R hq).trans
      (pdg_rank_one S.carrier R L (point_unique x σ e hid he L hL)))

/-- A clopen whose fibres agree with a rational section on a nonempty set
over a domain gives a global section extending those values. -/
theorem partial_section [IsDomain S.carrier] (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) [Module.Finite S.carrier E] [Algebra.Etale S.carrier E]
    (D : RankOneSpectrum S ϖ ρ → Prop) (hne : ∃ x, D x)
    (f : ∀ x : RankOneSpectrum S ϖ ρ, D x → (letI := x.residueMap.toAlgebra
      E →ₐ[S.carrier] CompletedResidueField x))
    (V : Set (RankOneSpectrumOver S ϖ ρ E)) (hV : IsClopen V)
    (hv : ∀ x hx y, overPoint y x → (liftPoint x (f x hx) = y ↔ y ∈ V)) :
    ∃ s : E →ₐ[S.carrier] S.carrier, ∀ (x : RankOneSpectrum S ϖ ρ) hx r, x.residueMap (s r) = f x hx r := by
  obtain ⟨e, hid, he⟩ := cutClopen hϖ hρ₀ hρ₁ V hV
  have hf (z) (hz : D z) : singletonFibre z (f z hz) e :=
    fun y hy ↦ (hv z hz y hy).trans (he y)
  obtain ⟨z, hz⟩ := hne
  let R := Localization.Away e
  let i := AlgEquiv.ofBijective (Algebra.ofId S.carrier R)
    (sheet_bijective z (f z hz) hρ₀ hρ₁ e hid (hf z hz))
  let s := i.symm.toAlgHom.comp (IsScalarTower.toAlgHom S.carrier E R)
  refine ⟨s, fun w hw r ↦ ?_⟩
  let _ := w.residueMap.toAlgebra
  have hu := point_unit w (f w hw) e (hf w hw)
  let g : R →ₐ[S.carrier] CompletedResidueField w :=
    IsLocalization.Away.liftAlgHom (f := f w hw) e hu
  have hi : algebraMap S.carrier R (s r) = algebraMap E R r := i.apply_symm_apply _
  exact (g.commutes (s r)).symm.trans ((congrArg g hi).trans
    (IsLocalization.Away.lift_eq (S := R) (g := (f w hw).toRingHom) e hu r))

end Masullo.PartIV.Chapter1.Torsion
