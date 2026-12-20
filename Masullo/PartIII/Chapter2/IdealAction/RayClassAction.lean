module

public import Masullo.PartIII.Chapter2.IdealAction.PrimitiveOrbits
import Masullo.PartIII.Chapter2.IdealAction.RayClassAction_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §§6.1–6.2, pp. 21–23. The fractional ideal action on 𝒯 (Theorem 6.5), the
multiplier of a principal ideal (Lemma 6.6, (6.1.3)), the return to the initial component
(Lemma 6.7, (6.1.5)), removing finitely many primes from a ray class (Lemma 6.8), the
independent Frobenius realization (Proposition 6.9), the cyclotomic Example 6.2.1, and the
formal neighbourhood away from the level (Lemma 6.10) (TeX lines 1985–2112). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

section Sec6bAvoid

variable {F : Type*} [Field F] [NumberField F]

private theorem sec6b_isCoprime_span_of_isUnit {J : Ideal (𝓞 F)} {x : 𝓞 F}
    (h : IsUnit (Ideal.Quotient.mk J x)) : IsCoprime (Ideal.span {x}) J := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq] at hu
  exact Ideal.isCoprime_iff_exists.mpr ⟨x * c, Ideal.mem_span_singleton'.mpr ⟨c, mul_comm _ _⟩,
    -(x * c - 1), J.neg_mem hu, by ring⟩

private theorem sec6b_isUnit_of_isCoprime_span {J : Ideal (𝓞 F)} {x : 𝓞 F}
    (h : IsCoprime (Ideal.span {x}) J) : IsUnit (Ideal.Quotient.mk J x) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Ideal.isCoprime_iff_exists.mp h
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk J t) ?_
  rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
  have : t * x - 1 = -z := by rw [← hyz]; ring
  rw [this]
  exact J.neg_mem hz

private theorem sec6b_isCoprime_mono {A J J' : Ideal (𝓞 F)} (h : IsCoprime A J) (hJ : J ≤ J') :
    IsCoprime A J' := by
  rw [Ideal.isCoprime_iff_sup_eq] at h ⊢
  exact top_le_iff.mp (h ▸ sup_le_sup_left hJ A)

private theorem sec6b_span_ne_zero {x : 𝓞 F} (hx0 : (x : F) ≠ 0) : Ideal.span {x} ≠ 0 := by
  rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rintro rfl
  exact hx0 rfl

private theorem sec6b_count_eq_zero {C J : Ideal (𝓞 F)} (hC : C ≠ 0) (hCJ : IsCoprime C J)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ J) :
    FractionalIdeal.count F v (C : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
  rw [FractionalIdeal.count_coeIdeal F v hC, Nat.cast_eq_zero]
  by_contra h
  have hdvd := (Associates.count_ne_zero_iff_dvd hC v.irreducible).mp h
  rw [Ideal.isCoprime_iff_sup_eq] at hCJ
  exact v.isPrime.ne_top (top_le_iff.mp (hCJ ▸ sup_le (Ideal.le_of_dvd hdvd) (Ideal.le_of_dvd hv)))

variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

private def sec6b_countZero (J : Ideal (𝓞 F)) : Subgroup (idealsPrimeToLevel I) where
  carrier := {x | ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ J →
    FractionalIdeal.count F v (x.val : FractionalIdeal (𝓞 F)⁰ F) = 0}
  one_mem' := fun v _ ↦ by
    rw [OneMemClass.coe_one, Units.val_one, FractionalIdeal.count_one]
  mul_mem' := fun {x y} hx hy v hv ↦ by
    rw [Subgroup.coe_mul, Units.val_mul, FractionalIdeal.count_mul F v x.val.ne_zero y.val.ne_zero,
      hx v hv, hy v hv, add_zero]
  inv_mem' := fun {x} hx v hv ↦ by
    rw [InvMemClass.coe_inv, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hx v hv, neg_zero]

private theorem sec6b_mk0_mem_countZero {J : Ideal (𝓞 F)} (C : (Ideal (𝓞 F))⁰)
    (hCI : IsCoprime C.val I.val) (hCJ : IsCoprime C.val J) :
    (⟨FractionalIdeal.mk0 F C, Subgroup.subset_closure ⟨C, hCI, rfl⟩⟩ : idealsPrimeToLevel I) ∈
      sec6b_countZero I J :=
  fun v hv ↦ sec6b_count_eq_zero (nonZeroDivisors.ne_zero C.property) hCJ v hv

private theorem sec6b_principal_mem_countZero {J : Ideal (𝓞 F)} (z : Fˣ)
    (hz : toPrincipalIdeal (𝓞 F) F z ∈ idealsPrimeToLevel I) (x d : 𝓞 F) (hd0 : (d : F) ≠ 0)
    (hxzd : (x : F) = z * d) (hxJ : IsCoprime (Ideal.span {x}) J)
    (hdJ : IsCoprime (Ideal.span {d}) J) :
    (⟨_, hz⟩ : idealsPrimeToLevel I) ∈ sec6b_countZero I J := by
  intro v hv
  have hx0 : (x : F) ≠ 0 := by
    rw [hxzd]
    exact mul_ne_zero z.ne_zero hd0
  have heq : (toPrincipalIdeal (𝓞 F) F z : FractionalIdeal (𝓞 F)⁰ F) *
      ((Ideal.span {d} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
      ((Ideal.span {x} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.coeIdeal_span_singleton, ← map_mul]
    congr 1
    exact hxzd.symm
  have hd' : ((Ideal.span {d} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (sec6b_span_ne_zero hd0)
  have hc := congrArg (FractionalIdeal.count F v) heq
  rw [FractionalIdeal.count_mul F v (Units.ne_zero _) hd',
    sec6b_count_eq_zero (sec6b_span_ne_zero hd0) hdJ v hv,
    sec6b_count_eq_zero (sec6b_span_ne_zero hx0) hxJ v hv, add_zero] at hc
  exact hc

private theorem sec6b_generator_rep (P : Ideal (𝓞 F)) (hP0 : P ≠ 0) (hPI : IsCoprime P I.val)
    (A : (Ideal (𝓞 F))⁰) (hA : IsCoprime A.val I.val) :
    ∃ x ∈ sec6b_countZero I (I.val * P), RayClassGroup.mk I S x =
      RayClassGroup.mk I S ⟨FractionalIdeal.mk0 F A, Subgroup.subset_closure ⟨A, hA, rfl⟩⟩ := by
  set J := I.val * P with hJdef
  have hI0 : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  have hA0 : A.val ≠ 0 := nonZeroDivisors.ne_zero A.property
  have hJ0 : J ≠ 0 := mul_ne_zero hI0 hP0
  have hJI : J ≤ I.val := Ideal.mul_le_left
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_sup_span_eq
    (Ideal.mul_le_left : A.val * J ≤ A.val) (mul_ne_zero hA0 hJ0)
  by_cases hy0 : y = 0
  · rw [hy0, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at hy
    have hJ : J = ⊤ := mul_left_cancel₀ hA0 (hy.trans (Ideal.mul_top A.val).symm)
    refine ⟨_, fun v hv ↦ ?_, rfl⟩
    rw [hJ] at hv
    exact absurd (top_le_iff.mp (Ideal.le_of_dvd hv)) v.isPrime.ne_top
  have hle : Ideal.span {y} ≤ A.val := hy ▸ le_sup_right
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
  have hK0 : K ≠ 0 := by
    rintro rfl
    rw [mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hK
    exact hy0 hK
  have hKJ : IsCoprime K J := by
    rw [Ideal.isCoprime_iff_sup_eq]
    apply mul_left_cancel₀ hA0
    rw [Ideal.mul_top, Ideal.mul_sup, ← hK, sup_comm, hy]
  have hKI : IsCoprime K I.val := sec6b_isCoprime_mono hKJ hJI
  have hyI : IsCoprime (Ideal.span {y}) I.val := by
    rw [hK]
    exact hA.mul_left hKI
  have hyu := sec6b_isUnit_of_isCoprime_span hyI
  have hyF : (y : F) ≠ 0 := fun h ↦ hy0 (RingOfIntegers.coe_injective (h.trans rfl))
  obtain ⟨i, hi, p, hp, hip⟩ := Ideal.isCoprime_iff_exists.mp hPI.symm
  set y' := y * p + i with hy'
  have hy'I : y' - y ∈ I.val := by
    have h : y' - y = i * (1 - y) := by
      rw [hy']
      linear_combination y * hip
    rw [h]
    exact I.val.mul_mem_right _ hi
  have hy'P : y' - 1 ∈ P := by
    have h : y' - 1 = p * (y - 1) := by
      rw [hy']
      linear_combination hip
    rw [h]
    exact P.mul_mem_right _ hp
  have hy'Ic : IsCoprime (Ideal.span {y'}) I.val := by
    refine sec6b_isCoprime_span_of_isUnit ?_
    rw [Ideal.Quotient.eq.mpr hy'I]
    exact hyu
  have hy'Pc : IsCoprime (Ideal.span {y'}) P := by
    refine sec6b_isCoprime_span_of_isUnit ?_
    rw [Ideal.Quotient.eq.mpr hy'P, map_one]
    exact isUnit_one
  have hy'u : IsUnit (Ideal.Quotient.mk J y') :=
    sec6b_isUnit_of_isCoprime_span (hy'Ic.mul_right hy'Pc)
  let J' : (Ideal (𝓞 F))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩
  obtain ⟨z, ⟨x', d', hd'0, hd'u, hxzd, hxres⟩, hzs⟩ :=
    exists_hasSignedResidue J' S hy'u.unit (modulusSigns S (Units.mk0 (y : F) hyF))
  have hd'F : (d' : F) ≠ 0 := fun h ↦ hd'0 (RingOfIntegers.coe_injective (h.trans rfl))
  have hd'J : IsCoprime (Ideal.span {d'}) J := sec6b_isCoprime_span_of_isUnit hd'u
  have hx'J : IsCoprime (Ideal.span {x'}) J := by
    refine sec6b_isCoprime_span_of_isUnit ?_
    rw [show Ideal.Quotient.mk J x' = Ideal.Quotient.mk J'.val x' from rfl, hxres]
    exact hy'u.unit.isUnit.mul hd'u
  have hzI : HasSignedResidue I S z hyu.unit (modulusSigns S (Units.mk0 (y : F) hyF)) := by
    refine ⟨⟨x', d', hd'0, sec6b_isUnit_of_isCoprime_span (sec6b_isCoprime_mono hd'J hJI), hxzd,
      ?_⟩, hzs⟩
    have h1 : x' - y' * d' ∈ J := by
      rw [← Ideal.Quotient.eq, map_mul]
      rw [show Ideal.Quotient.mk J x' = Ideal.Quotient.mk J'.val x' from rfl, hxres,
        IsUnit.unit_spec]
    have h2 : x' - y * d' ∈ I.val := by
      have h : x' - y * d' = (x' - y' * d') + (y' - y) * d' := by ring
      rw [h]
      exact I.val.add_mem (hJI h1) (I.val.mul_mem_right _ hy'I)
    rw [IsUnit.unit_spec, ← map_mul]
    exact Ideal.Quotient.eq.mpr h2
  have h1F : ((1 : 𝓞 F) : F) = 1 := map_one (algebraMap (𝓞 F) F)
  have hyres : HasSignedResidue I S (Units.mk0 (y : F) hyF) hyu.unit
      (modulusSigns S (Units.mk0 (y : F) hyF)) :=
    ⟨⟨y, 1, one_ne_zero, by rw [map_one]; exact isUnit_one,
      by rw [Units.val_mk0, h1F, mul_one], by rw [map_one, mul_one, IsUnit.unit_spec]⟩, rfl⟩
  have hδ1 := rayDelta_apply I S _ _ _ hyres
  have hδ2 := rayDelta_apply I S _ _ _ hzI
  let K' : (Ideal (𝓞 F))⁰ := ⟨K, mem_nonZeroDivisors_of_ne_zero hK0⟩
  let kk : idealsPrimeToLevel I :=
    ⟨FractionalIdeal.mk0 F K', Subgroup.subset_closure ⟨K', hKI, rfl⟩⟩
  have hAK : (⟨FractionalIdeal.mk0 F A, Subgroup.subset_closure ⟨A, hA, rfl⟩⟩ :
      idealsPrimeToLevel I) * kk = ⟨_, hyres.mem_idealsPrimeToLevel⟩ := by
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul, coe_toPrincipalIdeal, kk, K',
      FractionalIdeal.coe_mk0]
    rw [← FractionalIdeal.coeIdeal_mul, ← hK, FractionalIdeal.coeIdeal_span_singleton,
      Units.val_mk0]
  refine ⟨⟨_, hzI.mem_idealsPrimeToLevel⟩ * kk⁻¹,
    (sec6b_countZero I J).mul_mem ?_ ((sec6b_countZero I J).inv_mem ?_), ?_⟩
  · exact sec6b_principal_mem_countZero I z _ x' d' hd'F hxzd hx'J hd'J
  · exact sec6b_mk0_mem_countZero I K' hKI hKJ
  · rw [map_mul, map_inv, ← hδ2, hδ1, ← hAK, map_mul, mul_inv_cancel_right]

private def sec6b_goodSubgroup (B : Finset (HeightOneSpectrum (𝓞 F)))
    (hB : ∀ v, v.asIdeal ∣ I.val → v ∈ B) : Subgroup (idealsPrimeToLevel I) :=
  Subgroup.closure {y | ∃ (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ B),
    y = primeToLevel I v (fun h ↦ hv (hB v h))}

private theorem sec6b_mem_goodSubgroup (B : Finset (HeightOneSpectrum (𝓞 F)))
    (hB : ∀ v, v.asIdeal ∣ I.val → v ∈ B) (x : idealsPrimeToLevel I)
    (hx : ∀ v ∈ B, FractionalIdeal.count F v (x.val : FractionalIdeal (𝓞 F)⁰ F) = 0) :
    x ∈ sec6b_goodSubgroup I B hB := by
  classical
  set n : HeightOneSpectrum (𝓞 F) → ℤ :=
    fun v ↦ FractionalIdeal.count F v (x.val : FractionalIdeal (𝓞 F)⁰ F) with hn
  have hfin : {v | ¬ n v = 0}.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (K := F) _)
  set s := hfin.toFinset with hs
  let g : HeightOneSpectrum (𝓞 F) → idealsPrimeToLevel I := fun v ↦
    if h : v ∈ B then 1 else (primeToLevel I v (fun hd ↦ h (hB v hd))) ^ n v
  have hg (v : HeightOneSpectrum (𝓞 F)) :
      (((g v : idealsPrimeToLevel I) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ n v := by
    by_cases h : v ∈ B
    · simp only [g, h, ↓reduceDIte, OneMemClass.coe_one, Units.val_one]
      rw [show n v = 0 from hx v h, zpow_zero]
    · simp only [g, h, ↓reduceDIte, SubgroupClass.coe_zpow, Units.val_zpow_eq_zpow_val,
        primeToLevel_val, FractionalIdeal.coe_mk0]
      rfl
  have hxs : x = ∏ v ∈ s, g v := by
    apply Subtype.ext
    apply Units.ext
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := F) x.val.ne_zero,
      finprod_eq_prod_of_mulSupport_subset (s := s), SubmonoidClass.coe_finsetProd, Units.coe_prod]
    · exact Finset.prod_congr rfl fun v _ ↦ (hg v).symm
    · intro v hv
      rw [hs, Set.Finite.coe_toFinset]
      intro h0
      apply hv
      change (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ n v = 1
      rw [show n v = 0 from h0, zpow_zero]
  rw [hxs]
  refine Subgroup.prod_mem _ fun v _ ↦ ?_
  by_cases h : v ∈ B
  · simp only [g, h, ↓reduceDIte]
    exact one_mem _
  · simp only [g, h, ↓reduceDIte]
    apply zpow_mem
    apply Subgroup.subset_closure
    exact ⟨v, h, rfl⟩

end Sec6bAvoid

section RayRepresentatives

variable {F : Type*} [Field F] [NumberField F]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Lemma III.2.4.2.1, p. 264. For a finite set T of primes of F away from I, every
class of Cl_{I,S}(F) has a representative whose exponent vanishes at every prime of T and
at every divisor of I. -/
theorem rayClass_exists_rep_avoiding (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, ¬ v.asIdeal ∣ I.val) (κ : RayClassGroup I S) :
    ∃ a : idealsPrimeToLevel I, RayClassGroup.mk I S a = κ ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (v ∈ T ∨ v.asIdeal ∣ I.val) →
        FractionalIdeal.count F v (a.val : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
  classical
  set P : Ideal (𝓞 F) := ∏ v ∈ T, v.asIdeal with hPdef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ v.ne_bot
  have hPI : IsCoprime P I.val := by
    refine IsCoprime.prod_left fun v hv ↦ ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    exact hT v hv (Ideal.dvd_iff_le.mpr
      (le_sup_right.trans (v.isMaximal.eq_of_le hne le_sup_left).symm.le))
  have key : ∀ x : idealsPrimeToLevel I, ∃ y ∈ sec6b_countZero I (I.val * P),
      RayClassGroup.mk I S y = RayClassGroup.mk I S x := by
    rintro ⟨x, hx⟩
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact sec6b_generator_rep I S P hP0 hPI A hA
    | one => exact ⟨1, one_mem _, rfl⟩
    | mul x x' hx hx' ih ih' =>
      obtain ⟨y, hy, hyx⟩ := ih
      obtain ⟨y', hy', hyx'⟩ := ih'
      refine ⟨y * y', mul_mem hy hy', ?_⟩
      rw [map_mul, hyx, hyx', ← map_mul]
      rfl
    | inv x hx ih =>
      obtain ⟨y, hy, hyx⟩ := ih
      refine ⟨y⁻¹, inv_mem hy, ?_⟩
      rw [map_inv, hyx, ← map_inv]
      rfl
  obtain ⟨x, rfl⟩ := RayClassGroup.mk_surjective I S κ
  obtain ⟨y, hy, hyx⟩ := key x
  refine ⟨y, hyx, fun v hv ↦ hy v ?_⟩
  rcases hv with hvT | hvI
  · exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hvT) _
  · exact Dvd.dvd.mul_right hvI _

end RayRepresentatives

section Sec6bFractions

open scoped IsMulCommutative

private theorem sec6b_extend_fraction {D A G : Type*} [CommMonoid D] [CommGroup A] [Group G]
    (i : D →* A) (hi : Function.Injective i) (hf : ∀ x, ∃ a b, x * i b = i a)
    (f : D →* G) : ∃ F : A →* G, ∀ a, F (i a) = f a := by
  let K := Subgroup.closure (Set.range f)
  have : IsMulCommutative K := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm])
  let : CommGroup K := inferInstance
  let loc : (⊤ : Submonoid D).LocalizationMap A :=
    ⟨i.toMulHom, ⟨fun _ ↦ Group.isUnit _, fun x ↦ by
      obtain ⟨a, b, hab⟩ := hf x
      exact ⟨(a, ⟨b, trivial⟩), hab⟩,
      fun h ↦ ⟨1, by simpa only [Submonoid.coe_one, one_mul] using hi h⟩⟩⟩
  let fk : D →* K := f.codRestrict K fun a ↦ Subgroup.subset_closure ⟨a, rfl⟩
  let FF := loc.lift (g := fk) (fun _ ↦ Group.isUnit _)
  exact ⟨K.subtype.comp FF, fun a ↦ congrArg Subtype.val (loc.lift_eq (g := fk) _ a)⟩

variable {F : Type*} [Field F] [NumberField F]

private def sec6b_integralPrimeTo (I : (Ideal (𝓞 F))⁰) : Submonoid (Ideal (𝓞 F))⁰ where
  carrier := {a | IsCoprime a.val I.val}
  one_mem' := isCoprime_one_left
  mul_mem' := fun ha hb ↦ IsCoprime.mul_left ha hb

private def sec6b_ofIntegral (I : (Ideal (𝓞 F))⁰) :
    sec6b_integralPrimeTo I →* idealsPrimeToLevel I :=
  ((FractionalIdeal.mk0 F).comp (sec6b_integralPrimeTo I).subtype).codRestrict _
    (fun a ↦ Subgroup.subset_closure ⟨a.val, a.property, rfl⟩)

private theorem sec6b_ofIntegral_injective (I : (Ideal (𝓞 F))⁰) :
    Function.Injective (sec6b_ofIntegral I) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  exact FractionalIdeal.coeIdeal_injective (K := F)
    (congrArg (fun x : idealsPrimeToLevel I ↦ (x.val : FractionalIdeal (𝓞 F)⁰ F)) hab)

private theorem sec6b_ofIntegral_fraction (I : (Ideal (𝓞 F))⁰) (x : idealsPrimeToLevel I) :
    ∃ a b : sec6b_integralPrimeTo I, x * sec6b_ofIntegral I b = sec6b_ofIntegral I a := by
  have hf : ∃ a b : sec6b_integralPrimeTo I,
      x.val * (sec6b_ofIntegral I b).val = (sec6b_ofIntegral I a).val := by
    refine Subgroup.closure_induction
      (p := fun y _ ↦ ∃ a b : sec6b_integralPrimeTo I,
        y * (sec6b_ofIntegral I b).val = (sec6b_ofIntegral I a).val)
      ?_ ?_ ?_ ?_ x.property
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, 1, by
        rw [map_one, Subgroup.coe_one, mul_one]
        rfl⟩
    · exact ⟨1, 1, one_mul _⟩
    · rintro y z _ _ ⟨a, b, hab⟩ ⟨d, e, hde⟩
      refine ⟨a * d, b * e, ?_⟩
      simp only [map_mul, Subgroup.coe_mul]
      calc
        y * z * ((sec6b_ofIntegral I b).val * (sec6b_ofIntegral I e).val) =
            (y * (sec6b_ofIntegral I b).val) * (z * (sec6b_ofIntegral I e).val) := by ac_rfl
        _ = _ := by rw [hab, hde]
    · rintro y _ ⟨a, b, hab⟩
      exact ⟨b, a, inv_mul_eq_iff_eq_mul.mpr hab.symm⟩
  obtain ⟨a, b, h⟩ := hf
  exact ⟨a, b, Subtype.ext h⟩

end Sec6bFractions

section Sec6bPoints

variable {F Z Ω : Type*} [Field F] [CommRing Z] [Algebra F Z] [Field Ω] [Algebra F Ω]

private theorem sec6b_allPointField_eq_adjoin :
    allPointField F Z Ω = IntermediateField.adjoin F (⋃ P : Z →ₐ[F] Ω, Set.range P) := by
  rw [IntermediateField.adjoin_iUnion]
  rfl

private theorem sec6b_mem_allPointField (P : Z →ₐ[F] Ω) (z : Z) : P z ∈ allPointField F Z Ω := by
  rw [sec6b_allPointField_eq_adjoin]
  exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.mpr ⟨P, z, rfl⟩)

private theorem sec6b_isSeparable_map {A B : Type*} [CommRing A] [Algebra F A] [CommRing B]
    [Algebra F B] (f : A →ₐ[F] B) {x : A} (hx : IsSeparable F x) : IsSeparable F (f x) := by
  refine Polynomial.Separable.of_dvd hx (minpoly.dvd F (f x) ?_)
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem sec6b_isGalois [Module.Finite F Z] [Algebra.Etale F Z] [IsAlgClosure F Ω] :
    IsGalois F (allPointField F Z Ω) := by
  have hsep : Algebra.IsSeparable F (allPointField F Z Ω) := by
    rw [sec6b_allPointField_eq_adjoin, IntermediateField.isSeparable_adjoin_iff_isSeparable]
    intro x hx
    obtain ⟨P, z, rfl⟩ := Set.mem_iUnion.mp hx
    have : (RingHom.ker P).IsPrime := RingHom.ker_isPrime P
    have hZp : Algebra.IsSeparable F (Z ⧸ RingHom.ker P) := inferInstance
    have hz : IsSeparable F (Ideal.Quotient.mk (RingHom.ker P) z) :=
      hZp.isSeparable' (Ideal.Quotient.mk (RingHom.ker P) z)
    have h := sec6b_isSeparable_map
      (Ideal.Quotient.liftₐ (RingHom.ker P) P fun a h ↦ by rwa [RingHom.mem_ker] at h) hz
    exact h
  have hnorm : Normal F (allPointField F Z Ω) := by
    rw [IntermediateField.normal_iff_forall_map_le (L := Ω)]
    intro σ
    rw [sec6b_allPointField_eq_adjoin, IntermediateField.adjoin_map]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨P, z, rfl⟩ := Set.mem_iUnion.mp hx
    exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.mpr ⟨σ.comp P, z, rfl⟩)
  exact isGalois_iff.mpr ⟨hsep, hnorm⟩

private def sec6b_act (σ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω) (P : Z →ₐ[F] Ω) :
    Z →ₐ[F] Ω :=
  (allPointField F Z Ω).val.comp (σ.toAlgHom.comp
    (P.codRestrict (allPointField F Z Ω).toSubalgebra (sec6b_mem_allPointField P)))

private theorem sec6b_act_apply (σ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω)
    (P : Z →ₐ[F] Ω) (z : Z) :
    sec6b_act σ P z = (σ ⟨P z, sec6b_mem_allPointField P z⟩ : Ω) :=
  rfl

private theorem sec6b_act_mul (σ τ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω)
    (P : Z →ₐ[F] Ω) : sec6b_act (σ * τ) P = sec6b_act σ (sec6b_act τ P) :=
  AlgHom.ext fun _ ↦ rfl

private theorem sec6b_act_comp (σ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω)
    (P : Z →ₐ[F] Ω) (φ : Z →ₐ[F] Z) : sec6b_act σ (P.comp φ) = (sec6b_act σ P).comp φ :=
  AlgHom.ext fun _ ↦ rfl

private theorem sec6b_eq_of_act (σ τ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω)
    (h : ∀ P, sec6b_act σ P = sec6b_act τ P) : σ = τ := by
  have hext := IntermediateField.algHom_ext_of_eq_adjoin (F := F)
    (sec6b_allPointField_eq_adjoin (Z := Z) (Ω := Ω)) (φ₁ := σ.toAlgHom) (φ₂ := τ.toAlgHom) (by
      intro x hx
      obtain ⟨P, z, rfl⟩ := Set.mem_iUnion.mp hx
      exact Subtype.ext (congrArg (fun Q : Z →ₐ[F] Ω ↦ Q z) (h P)))
  exact AlgEquiv.ext fun x ↦ congrArg (fun φ : allPointField F Z Ω →ₐ[F] allPointField F Z Ω ↦ φ x)
    hext

end Sec6bPoints

section Sec6bCentralizer

private theorem sec6b_commute_of_centralizer {X : Type*} (G : Set (X → X))
    (hG : ∀ g ∈ G, ∀ h ∈ G, ∀ x, g (h x) = h (g x)) (htrans : ∀ x y, ∃ g ∈ G, g x = y)
    (τ₁ τ₂ : X → X) (h₁ : ∀ g ∈ G, ∀ x, g (τ₁ x) = τ₁ (g x))
    (h₂ : ∀ g ∈ G, ∀ x, g (τ₂ x) = τ₂ (g x)) (x : X) : τ₁ (τ₂ x) = τ₂ (τ₁ x) := by
  obtain ⟨g₁, hg₁, hx₁⟩ := htrans x (τ₁ x)
  obtain ⟨g₂, hg₂, hx₂⟩ := htrans x (τ₂ x)
  calc τ₁ (τ₂ x) = τ₁ (g₂ x) := by rw [hx₂]
    _ = g₂ (τ₁ x) := (h₁ g₂ hg₂ x).symm
    _ = g₂ (g₁ x) := by rw [hx₁]
    _ = g₁ (g₂ x) := hG g₂ hg₂ g₁ hg₁ x
    _ = g₁ (τ₂ x) := by rw [hx₂]
    _ = τ₂ (g₁ x) := h₂ g₁ hg₁ x
    _ = τ₂ (τ₁ x) := by rw [hx₁]

end Sec6bCentralizer

section Sec6bRayComparison

-- Transport the universe-zero splitting law along ring equivalences as in
-- AppendixB.RayClassAlgebras. Only the splitting test is needed here.
variable {K L F E : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Field E] [NumberField E]

/-- The splitting test, stated independently of an ambient algebraic closure. -/
private def sec6b_signedGenerator (I : (Ideal (𝓞 K))⁰) (S : Set {τ : InfinitePlace K // τ.IsReal})
    (p : Ideal (𝓞 K)) : Prop :=
  ∃ a : 𝓞 K, Ideal.span {a} = p ∧ a - 1 ∈ I.val ∧
    ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a

private def sec6b_rayLaw (I : (Ideal (𝓞 K))⁰)
    (S : Set {τ : InfinitePlace K // τ.IsReal}) (L : Type*) [Field L] [Algebra K L] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ I.val →
    ((v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L ↔ sec6b_signedGenerator I S v.asIdeal)

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields in
/-- Tau Ceti constructs its class fields over number fields in universe zero. -/
private theorem sec6b_small_rayLaw {k : Type} [Field k] [NumberField k] (I : (Ideal (𝓞 k))⁰)
    (S : Set {τ : InfinitePlace k // τ.IsReal}) :
    ∃ (l : Type) (_ : Field l) (_ : NumberField l) (_ : Algebra k l),
      IsAbelianGalois k l ∧ sec6b_rayLaw I S l := by
  classical
  let m : Modulus k := ⟨I.val, nonZeroDivisors.ne_zero I.property, S.toFinite.toFinset⟩
  refine ⟨TauCeti.ClassFieldTheory.rayClassField m, inferInstance, inferInstance, inferInstance,
    inferInstance, fun v hv ↦ ?_⟩
  let p : integralIdealsPrimeTo m := ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨v.ne_bot, (primeIdeal_isCoprime_of_not_dvd v hv).sup_eq⟩)⟩
  have hp : p.val.IsMaximal := v.isMaximal
  refine (ncard_primesOver_rayClassField_eq_finrank_iff m p).trans ?_
  have hmS (w) : w ∈ m.infinitePart ↔ w ∈ S := Set.Finite.mem_toFinset _
  simp only [hmS]
  exact ⟨fun ⟨a, ha, hs, e⟩ ↦ ⟨a, e.symm, ha, hs⟩, fun ⟨a, e, ha, hs⟩ ↦ ⟨a, ha, hs, e.symm⟩⟩

private theorem sec6b_comap_ne_bot {R T : Type*} [CommRing R] [CommRing T] (f : R ≃+* T)
    {P : Ideal T} (hP : P ≠ ⊥) : P.comap f ≠ ⊥ := by
  intro h
  apply hP
  rw [← Ideal.map_comap_of_surjective f f.surjective P, h, Ideal.map_bot]

private def sec6b_pullReal (f : K ≃+* F) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    {τ : InfinitePlace K // τ.IsReal} :=
  ⟨τ.val.comap (f : K →+* F), (InfinitePlace.isReal_comap_iff f).mpr τ.property⟩

private theorem sec6b_signedGenerator_comap (f : K ≃+* F) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (p : Ideal (𝓞 F)) :
    sec6b_signedGenerator ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
      mem_nonZeroDivisors_of_ne_zero (sec6b_comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩
      (sec6b_pullReal f '' S) (p.comap (RingOfIntegers.mapRingEquiv f)) ↔ sec6b_signedGenerator I S p := by
  let e := RingOfIntegers.mapRingEquiv f
  have span (a : 𝓞 K) : Ideal.span {a} = p.comap e ↔ Ideal.span {e a} = p := by
    have h : Ideal.map e (Ideal.span {a}) = Ideal.span {e a} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← h]
    exact ⟨fun he ↦ he.symm ▸ Ideal.map_comap_of_surjective e e.surjective p, fun he ↦
      (Ideal.comap_map_of_bijective e e.bijective).symm.trans (congrArg (Ideal.comap e) he)⟩
  have sign (a : 𝓞 K) (τ : {τ : InfinitePlace F // τ.IsReal}) :
      InfinitePlace.embedding_of_isReal (sec6b_pullReal f τ).property a =
        InfinitePlace.embedding_of_isReal τ.property (e a) := by
    dsimp only [sec6b_pullReal]
    rw [InfinitePlace.embedding_of_isReal_comap (f : K →+* F) τ.property]
    rfl
  have mem (a : 𝓞 K) : a - 1 ∈ I.val.comap e ↔ e a - 1 ∈ I.val := by
    rw [Ideal.mem_comap, map_sub, map_one]
  constructor
  · rintro ⟨a, ha, hI, hs⟩
    exact ⟨e a, (span a).mp ha, (mem a).mp hI, fun τ hτ ↦
      (sign a τ) ▸ hs _ (Set.mem_image_of_mem _ hτ)⟩
  · rintro ⟨b, hb, hI, hs⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    refine ⟨a, (span a).mpr hb, (mem a).mpr hI, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    rw [sign]
    exact hs τ hτ

variable [Algebra K L] [Algebra F E]

private theorem sec6b_comap_over_iff (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) (Q : Ideal (𝓞 E)) :
    (Q.comap (RingOfIntegers.mapRingEquiv g)).LiesOver (p.comap (RingOfIntegers.mapRingEquiv f)) ↔
      Q.LiesOver p := by
  have hu : (Q.comap (RingOfIntegers.mapRingEquiv g)).under (𝓞 K) =
      (Q.under (𝓞 F)).comap (RingOfIntegers.mapRingEquiv f) := by
    ext a
    exact Iff.of_eq (congrArg (fun x ↦ x ∈ Q)
      (RingHom.congr_fun (RingEquiv.algebraMap_comp_mapRingEquiv f g he) a).symm)
  exact ⟨fun h ↦ ⟨Ideal.comap_injective_of_surjective _ (RingOfIntegers.mapRingEquiv f).surjective
    (h.over.trans hu)⟩, fun h ↦ ⟨(congrArg _ h.over).trans hu.symm⟩⟩

private theorem sec6b_ncard_comap_primesOver (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) :
    (p.primesOver (𝓞 E)).ncard =
      ((p.comap (RingOfIntegers.mapRingEquiv f)).primesOver (𝓞 L)).ncard := by
  let e := RingOfIntegers.mapRingEquiv g
  refine Set.ncard_congr (fun Q _ ↦ Q.comap e)
    (fun Q hQ ↦ ⟨hQ.1.comap e, (sec6b_comap_over_iff f g he p Q).mpr hQ.2⟩)
    (fun _ _ _ _ h ↦ Ideal.comap_injective_of_surjective e e.surjective h) ?_
  rintro q ⟨hq, hover⟩
  have h := Ideal.comap_map_of_bijective e e.bijective (I := q)
  exact ⟨q.map e, ⟨Ideal.map_isPrime_of_equiv e, (sec6b_comap_over_iff f g he p _).mp
    (h.symm ▸ hover)⟩, h⟩

private theorem sec6b_rayLaw_transport (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c))
    [IsAbelianGalois K L] [IsAbelianGalois F E] (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (h : sec6b_rayLaw ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
      mem_nonZeroDivisors_of_ne_zero (sec6b_comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩
      (sec6b_pullReal f '' S) L) : sec6b_rayLaw I S E := by
  intro v hv
  let e := RingOfIntegers.mapRingEquiv f
  let p : HeightOneSpectrum (𝓞 K) := ⟨v.asIdeal.comap e, v.isPrime.comap e, sec6b_comap_ne_bot e v.ne_bot⟩
  have hp : ¬ p.asIdeal ∣ I.val.comap e := by
    intro hd
    apply hv
    have hh := Ideal.map_mono (f := e) (Ideal.le_of_dvd hd)
    rw [Ideal.map_comap_of_surjective e e.surjective] at hh
    exact Ideal.dvd_iff_le.mpr (hh.trans_eq (Ideal.map_comap_of_surjective e e.surjective _))
  have hd : Module.finrank F E = Module.finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (RingEquiv.algAutCongr f g he).toEquiv.symm
  rw [sec6b_ncard_comap_primesOver f g he, hd]
  exact (h p hp).trans (sec6b_signedGenerator_comap f I S _)

end Sec6bRayComparison

section Sec6bRayExistence

variable {K E : Type*} [Field K] [NumberField K] [Field E] [Algebra K E] [IsAlgClosure K E]

private theorem sec6b_ray_exists (I : (Ideal (𝓞 K))⁰)
    (S : Set {τ : InfinitePlace K // τ.IsReal}) :
    ∃ D : IntermediateField K E, IsSignedRayField I S D := by
  have : Small.{0} K := Module.Finite.small ℚ K
  let k := Shrink.{0} K
  let f : k ≃+* K := Shrink.ringEquiv K
  have : NumberField k := NumberField.of_ringEquiv K k f.symm
  let J : (Ideal (𝓞 k))⁰ := ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
    mem_nonZeroDivisors_of_ne_zero (sec6b_comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩
  obtain ⟨L, _, _, _, hab, hL⟩ := sec6b_small_rayLaw J (sec6b_pullReal f '' S)
  let : Algebra K L := ((algebraMap k L).comp f.symm.toRingHom).toAlgebra
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  let i := IsAlgClosed.lift (R := K) (S := L) (M := E)
  let g := i.equivFieldRange.toRingEquiv
  have : NumberField i.fieldRange := NumberField.of_ringEquiv L _ g
  have he (c : k) : g (algebraMap k L c) = algebraMap K i.fieldRange (f c) := by
    rw [← i.equivFieldRange.commutes (f c)]
    exact congrArg i.equivFieldRange (congrArg (algebraMap k L) (f.symm_apply_apply c).symm)
  have he' := IsAbelianGalois.of_equiv_equiv f g (RingHom.ext fun c ↦ (he c).symm)
  have h := sec6b_rayLaw_transport f g he I S hL
  exact ⟨i.fieldRange, inferInstance, he', h⟩

end Sec6bRayExistence

section Action

universe uF uH
variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable (places : DivisionPlaces H I S)

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ

section Sec6bTransport

private theorem sec6b_map_subst {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (f h : PowerSeries R) (hh : h.constantCoeff = 0) :
    PowerSeries.map φ (f.subst h) = (f.map φ).subst (h.map φ) :=
  PowerSeries.map_subst (.of_constantCoeff_zero' hh) _

private theorem sec6b_tuple_ext {P Q : PrimitiveDivisionTuple M places}
    (hc : P.component = Q.component) (hs : P.signs = Q.signs) (hp : P.point = Q.point) :
    P = Q := by
  cases P
  cases Q
  cases hc
  cases hs
  cases hp
  rfl

private theorem sec6b_conjugateIdealSeries_mul (w : HeightOneSpectrum (𝓞 H)) (γ : Gal(H/F))
    (a b : (Ideal (𝓞 F))⁰) :
    conjugateIdealSeries M w γ (a * b) =
      (conjugateIdealSeries M w (γ * g.sigma a) b).subst (conjugateIdealSeries M w γ a) := by
  simp only [conjugateIdealSeries]
  rw [M.idealHom_mul, sec6b_map_subst _ _ _ (M.idealHom a).zero_constantCoeff,
    ← RingHom.comp_apply, ← PowerSeries.map_comp]
  rfl

private theorem sec6b_idealSignVector_mul (γ : Gal(H/F)) (a b : (Ideal (𝓞 F))⁰) :
    idealSignVector c places γ (a * b) =
      idealSignVector c places γ a * idealSignVector c places (γ * g.sigma a) b := by
  funext τ
  apply Units.ext
  simp only [Pi.mul_apply, Units.val_mul, idealSignVector_apply, idealPrincipalizer_mul,
    map_mul, sign_mul]
  rfl

private theorem sec6b_idealTransport_mul (a b : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (hb : IsCoprime b.val I.val) (P : PrimitiveDivisionTuple M places) :
    P.idealTransport M places (a * b) (ha.mul_left hb) =
      (P.idealTransport M places a ha).idealTransport M places b hb := by
  apply sec6b_tuple_ext M places
  · simp only [PrimitiveDivisionTuple.idealTransport, Ground.sigma, map_mul, mul_assoc]
  · simp only [PrimitiveDivisionTuple.idealTransport, sec6b_idealSignVector_mul, mul_assoc]
  · funext v
    apply AlgHom.ext
    intro x
    simp only [PrimitiveDivisionTuple.idealTransport, AlgHom.comp_apply,
      PowerSeries.coe_substAlgHom]
    rw [PowerSeries.subst_comp_subst_apply
      (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _))
      (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _)),
      ← sec6b_conjugateIdealSeries_mul]

end Sec6bTransport

/-- Paper: Complete Lemma III.2.4.1.6, proof, (III.2.4.1.3), p. 263. Applying Ψ_𝔞 and then Ψ_𝔟 is Ψ_{𝔞𝔟}, since
Φ_𝔟^{γσ_𝔞} ∘ Φ_𝔞^γ = Φ_{𝔞𝔟}^γ and the sign multipliers compose. -/
theorem orbitIdealMap_mul (a b : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (hb : IsCoprime b.val I.val) :
    orbitIdealMap M places (a * b) (ha.mul_left hb) =
      orbitIdealMap M places b hb ∘ orbitIdealMap M places a ha := by
  funext T
  induction T using Quotient.inductionOn with
  | _ P => exact congrArg (DivisionOrbit.mk M places) (sec6b_idealTransport_mul M places a b ha hb P)

/-- Paper: Complete Lemma III.2.4.1.6, proof, p. 263. Since multiplication of ideals is commutative, the
permutations Ψ_𝔞 and Ψ_𝔟 commute. -/
theorem orbitIdealMap_comm (a b : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (hb : IsCoprime b.val I.val) :
    orbitIdealMap M places a ha ∘ orbitIdealMap M places b hb =
      orbitIdealMap M places b hb ∘ orbitIdealMap M places a ha := by
  have h : orbitIdealMap M places (a * b) (ha.mul_left hb) =
      orbitIdealMap M places (b * a) (hb.mul_left ha) := by
    congr 1
    exact mul_comm a b
  rw [← orbitIdealMap_mul, ← orbitIdealMap_mul, h]

section Sec6bIntegralAction

private theorem sec6b_orbitIdealMap_one (h : IsCoprime (1 : (Ideal (𝓞 F))⁰).val I.val) :
    orbitIdealMap M places 1 h = id := by
  have h11 : orbitIdealMap M places (1 * 1) (h.mul_left h) = orbitIdealMap M places 1 h := by
    congr 1
    exact mul_one 1
  have hm := orbitIdealMap_mul M places 1 1 h h
  rw [h11] at hm
  funext T
  exact (orbitIdealMap_bijective M places 1 h).1 (congrFun hm T).symm

private theorem sec6b_coprime (a : sec6b_integralPrimeTo I) : IsCoprime a.val.val I.val :=
  a.property

private def sec6b_integralAction :
    sec6b_integralPrimeTo I →* Equiv.Perm (DivisionOrbit M places) where
  toFun a := Equiv.ofBijective _ (orbitIdealMap_bijective M places a.val a.property)
  map_one' := Equiv.ext fun T ↦ congrFun (sec6b_orbitIdealMap_one M places _) T
  map_mul' a b := Equiv.ext fun T ↦ by
    exact congrFun ((orbitIdealMap_mul M places a.val b.val a.property b.property).trans
      (orbitIdealMap_comm M places a.val b.val a.property b.property).symm) T

private theorem sec6b_integralAction_apply (a : sec6b_integralPrimeTo I) :
    ⇑(sec6b_integralAction M places a) = orbitIdealMap M places a.val (sec6b_coprime a) :=
  rfl

end Sec6bIntegralAction

/-- Paper: Complete Theorem III.2.4.1.5 and Lemma III.2.4.1.6, p. 263. The bijections (III.2.4.1.2) extend uniquely and
multiplicatively to an action of the group 𝓘(I) of fractional ideals prime to I on 𝒯. -/
theorem formalIdealAction_existsUnique :
    ∃! ρ : idealsPrimeToLevel I →* Equiv.Perm (DivisionOrbit M places),
      ∀ (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val),
        ⇑(ρ ⟨FractionalIdeal.mk0 F a, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩) =
          orbitIdealMap M places a ha := by
  have key (ρ : idealsPrimeToLevel I →* Equiv.Perm (DivisionOrbit M places))
      (hρ : ∀ a : sec6b_integralPrimeTo I,
        ρ (sec6b_ofIntegral I a) = sec6b_integralAction M places a)
      (x : idealsPrimeToLevel I) (a b : sec6b_integralPrimeTo I)
      (hab : x * sec6b_ofIntegral I b = sec6b_ofIntegral I a) :
      ρ x = sec6b_integralAction M places a * (sec6b_integralAction M places b)⁻¹ := by
    rw [← hρ, ← hρ]
    exact eq_mul_inv_of_mul_eq (by rw [← map_mul, hab])
  obtain ⟨ρ, hρ⟩ := sec6b_extend_fraction (sec6b_ofIntegral I) (sec6b_ofIntegral_injective I)
    (sec6b_ofIntegral_fraction I) (sec6b_integralAction M places)
  refine ⟨ρ, fun a ha ↦ congrArg DFunLike.coe (hρ ⟨a, ha⟩), fun ρ' hρ' ↦ ?_⟩
  have hρ'' (a : sec6b_integralPrimeTo I) :
      ρ' (sec6b_ofIntegral I a) = sec6b_integralAction M places a :=
    Equiv.coe_inj.mp (hρ' a.val a.property)
  ext x : 1
  obtain ⟨a, b, hab⟩ := sec6b_ofIntegral_fraction I x
  rw [key ρ' hρ'' x a b hab, key ρ hρ x a b hab]

/-- Paper: Complete Theorem III.2.4.1.5, p. 263. The action 𝔞 ↦ Ψ_𝔞 of 𝓘(I) on 𝒯. -/
@[expose] def formalIdealAction : idealsPrimeToLevel I →* Equiv.Perm (DivisionOrbit M places) :=
  Classical.choose (formalIdealAction_existsUnique M places).exists

/-- Paper: Complete Theorem III.2.4.1.5, p. 263. On integral ideals prime to I the action is (III.2.4.1.2). -/
theorem formalIdealAction_integral (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    ⇑(formalIdealAction M places ⟨FractionalIdeal.mk0 F a, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩) =
      orbitIdealMap M places a ha :=
  Classical.choose_spec (formalIdealAction_existsUnique M places).exists a ha

/-- Paper: Complete §III.2.4.1, and Theorem 6.5. The ordinary Hilbert class field identifies the
permutation of components with multiplication by the ordinary ideal class: Ψ_𝔞 maps 𝒯_γ to
𝒯_{γσ_𝔞}, where σ_𝔞 is the Artin image of the class of 𝔞. -/
theorem formalIdealAction_component (a : idealsPrimeToLevel I) (T : DivisionOrbit M places) :
    (formalIdealAction M places a T).component = T.component * g.artin (ClassGroup.mk F a.val) := by
  obtain ⟨x, y, hxy⟩ := sec6b_ofIntegral_fraction I a
  have hρa : formalIdealAction M places a = formalIdealAction M places (sec6b_ofIntegral I x) *
      (formalIdealAction M places (sec6b_ofIntegral I y))⁻¹ :=
    eq_mul_inv_of_mul_eq (by rw [← map_mul, hxy])
  have hix : ⇑(formalIdealAction M places (sec6b_ofIntegral I x)) =
      orbitIdealMap M places x.val (sec6b_coprime x) := formalIdealAction_integral M places x.val (sec6b_coprime x)
  have hiy : ⇑(formalIdealAction M places (sec6b_ofIntegral I y)) =
      orbitIdealMap M places y.val (sec6b_coprime y) := formalIdealAction_integral M places y.val (sec6b_coprime y)
  have hcl : ClassGroup.mk F a.val * ClassGroup.mk0 y.val = ClassGroup.mk0 x.val := by
    have h := congrArg (fun z : idealsPrimeToLevel I ↦ ClassGroup.mk F z.val) hxy
    simp only [Subgroup.coe_mul, map_mul] at h
    rw [← ClassGroup.mk_mk0 F y.val, ← ClassGroup.mk_mk0 F x.val]
    exact h
  set T' := (formalIdealAction M places (sec6b_ofIntegral I y))⁻¹ T with hT'
  have hT : T = orbitIdealMap M places y.val (sec6b_coprime y) T' := by
    rw [← hiy, hT', ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hcomm : g.artin (ClassGroup.mk F a.val) * g.artin (ClassGroup.mk0 y.val) =
      g.artin (ClassGroup.mk0 y.val) * g.artin (ClassGroup.mk F a.val) := by
    rw [← map_mul, ← map_mul, mul_comm]
  calc (formalIdealAction M places a T).component
      = (orbitIdealMap M places x.val (sec6b_coprime x) T').component := by
        rw [hρa, Equiv.Perm.mul_apply, hix]
    _ = T'.component * g.sigma x.val := orbitIdealMap_component M places _ _ _
    _ = T.component * g.artin (ClassGroup.mk F a.val) := by
        rw [hT, orbitIdealMap_component, Ground.sigma, Ground.sigma, ← hcl, map_mul, mul_assoc,
          hcomm]

section Sec6bPrincipal

private theorem sec6b_sigma_principal (X : (Ideal (𝓞 F))⁰) (x : 𝓞 F)
    (hX : X.val = Ideal.span {x}) : g.sigma X = 1 := by
  have h : ClassGroup.mk0 X = 1 := (ClassGroup.mk0_eq_one_iff X.property).mpr ⟨⟨x, hX⟩⟩
  rw [Ground.sigma, h, map_one]

private theorem sec6b_principalizer_fixed (X : (Ideal (𝓞 F))⁰) (hσ : g.sigma X = 1)
    (σ : Gal(H/F)) :
    RingOfIntegers.mapAlgEquiv σ (idealPrincipalizer c X) = idealPrincipalizer c X := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective (g.artin.symm σ)
  have hσJ : g.sigma J = σ := by rw [Ground.sigma, hJ, MulEquiv.apply_symm_apply]
  have h1 := idealPrincipalizer_mul c X J
  have h2 := idealPrincipalizer_mul c J X
  rw [mul_comm X J, h2, hσ, hσJ] at h1
  have h1' : idealPrincipalizer c J * RingOfIntegers.mapAlgEquiv σ (idealPrincipalizer c X) =
      idealPrincipalizer c J * idealPrincipalizer c X := by
    rw [h1, mul_comm]
    rfl
  exact mul_left_cancel₀ (idealPrincipalizer_ne_zero c J) h1'

private theorem sec6b_descend [IsGalois F H] (z : 𝓞 H)
    (hz : ∀ σ : Gal(H/F), RingOfIntegers.mapAlgEquiv σ z = z) :
    ∃ y : 𝓞 F, algebraMap (𝓞 F) (𝓞 H) y = z := by
  have hfix (σ : Gal(H/F)) : σ (z : H) = z := congrArg Subtype.val (hz σ)
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (z : H)).mpr hfix
  have hint : IsIntegral ℤ y := by
    have h : IsIntegral ℤ (z : H) := z.isIntegral_coe
    rw [← hy] at h
    exact isIntegral_algebraMap_iff.mp h
  exact ⟨⟨y, hint⟩, RingOfIntegers.ext hy⟩

private theorem sec6b_principalizer_principal (X : (Ideal (𝓞 F))⁰) (x : 𝓞 F)
    (hX : X.val = Ideal.span {x}) :
    ∃ ε : (𝓞 F)ˣ, idealPrincipalizer c X = algebraMap (𝓞 F) (𝓞 H) (ε * x) := by
  have : IsGalois F H := g.abelian.toIsGalois
  have hσ := sec6b_sigma_principal (g := g) X x hX
  have hspan : Ideal.span {algebraMap (𝓞 F) (𝓞 H) x} = Ideal.span {idealPrincipalizer c X} := by
    rw [idealPrincipalizer_generates, hX, Ideal.map_span, Set.image_singleton]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 H)) := FaithfulSMul.algebraMap_injective _ _
  have hx0 : algebraMap (𝓞 F) (𝓞 H) x ≠ 0 := by
    intro h0
    rw [h0, mul_comm, mul_zero] at hu
    exact idealPrincipalizer_ne_zero c X hu.symm
  have hfix (σ : Gal(H/F)) : RingOfIntegers.mapAlgEquiv σ (u : 𝓞 H) = u := by
    have h := sec6b_principalizer_fixed (c := c) X hσ σ
    rw [← hu, map_mul, AlgEquiv.commutes] at h
    exact mul_left_cancel₀ hx0 h
  have hfix' (σ : Gal(H/F)) : RingOfIntegers.mapAlgEquiv σ ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) = ↑u⁻¹ := by
    have h : RingOfIntegers.mapAlgEquiv σ ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) * (u : 𝓞 H) =
        ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) * u := by
      calc RingOfIntegers.mapAlgEquiv σ ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) * (u : 𝓞 H)
          = RingOfIntegers.mapAlgEquiv σ ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) *
              RingOfIntegers.mapAlgEquiv σ (u : 𝓞 H) := by rw [hfix σ]
        _ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
        _ = ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) * u := (Units.inv_mul u).symm
    exact u.isUnit.mul_right_cancel h
  obtain ⟨e, he⟩ := sec6b_descend (u : 𝓞 H) hfix
  obtain ⟨e', he'⟩ := sec6b_descend ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) hfix'
  have hee' : e * e' = 1 := hinj (by rw [map_mul, he, he', Units.mul_inv, map_one])
  refine ⟨⟨e, e', hee', by rw [mul_comm, hee']⟩, ?_⟩
  rw [Units.val_mk, map_mul, he, ← hu, mul_comm]

private theorem sec6b_idealHom_principal (X : (Ideal (𝓞 F))⁰) (y : 𝓞 F) (hσ : g.sigma X = 1)
    (hπ : idealPrincipalizer c X = algebraMap (𝓞 F) (𝓞 H) y) :
    (M.idealHom X).toPowerSeries = (M.action.act y).toPowerSeries := by
  apply PowerSeries.map_injective _ (RingOfIntegers.coe_injective (K := H))
  rw [M.idealHom_map, M.action_map, isogenySeries, scalarSeries, hπ]
  have key (B : PowerSeries H) (hB : B = idealLog c) (hU : IsUnit (PowerSeries.coeff 1 B))
      (hU' : IsUnit (PowerSeries.coeff 1 (idealLog c))) (Y : PowerSeries H) :
      (B.substInvOfIsUnit hU).subst Y = ((idealLog c).substInvOfIsUnit hU').subst Y := by
    subst hB
    rfl
  have hm : (idealLog c).map (g.sigma X).toRingHom = idealLog c := by
    rw [hσ]
    exact congrFun (show (PowerSeries.map (RingHom.id H) : PowerSeries H → PowerSeries H) = id
      from PowerSeries.map_id) _
  exact key _ hm _ _ _

private theorem sec6b_idealTransport_principal (X : (Ideal (𝓞 F))⁰) (hX : IsCoprime X.val I.val)
    (y : 𝓞 F) (hy0 : (y : F) ≠ 0) (hyu : IsUnit (Ideal.Quotient.mk I.val y))
    (hσ : g.sigma X = 1) (hπ : idealPrincipalizer c X = algebraMap (𝓞 F) (𝓞 H) y)
    (P : PrimitiveDivisionTuple M places) :
    P.idealTransport M places X hX =
      P.scalarTransport M places y hyu (modulusSigns S (Units.mk0 (y : F) hy0)) := by
  have hsign (γ : Gal(H/F)) :
      idealSignVector c places γ X = modulusSigns S (Units.mk0 (y : F) hy0) := by
    funext τ
    apply Units.ext
    rw [idealSignVector_apply, hπ]
    have hc : ((algebraMap (𝓞 F) (𝓞 H) y : 𝓞 H) : H) = algebraMap F H (y : F) := rfl
    rw [hc, AlgEquiv.commutes, ← RingHom.comp_apply, places.extendsReal τ]
    rfl
  apply sec6b_tuple_ext M places
  · simp only [PrimitiveDivisionTuple.idealTransport, PrimitiveDivisionTuple.scalarTransport, hσ,
      mul_one]
  · simp only [PrimitiveDivisionTuple.idealTransport, PrimitiveDivisionTuple.scalarTransport]
    rw [hsign, mul_comm]
  · funext v
    apply AlgHom.ext
    intro z
    simp only [PrimitiveDivisionTuple.idealTransport, PrimitiveDivisionTuple.scalarTransport,
      AlgHom.comp_apply, PowerSeries.coe_substAlgHom, conjugateIdealSeries, conjugateScalarSeries,
      sec6b_idealHom_principal M X y hσ hπ]

private theorem sec6b_orbitIdealMap_principal (X : (Ideal (𝓞 F))⁰) (hXc : IsCoprime X.val I.val)
    (x : 𝓞 F) (hX : X.val = Ideal.span {x}) (hx0 : (x : F) ≠ 0)
    (hxu : IsUnit (Ideal.Quotient.mk I.val x)) :
    orbitIdealMap M places X hXc = ⇑(residueOrbitAction M places
      (QuotientGroup.mk (hxu.unit, modulusSigns S (Units.mk0 (x : F) hx0)))) := by
  obtain ⟨ε, hε⟩ := sec6b_principalizer_principal (c := c) X x hX
  have hσ := sec6b_sigma_principal (g := g) X x hX
  have hε0 : ((ε : 𝓞 F) : F) ≠ 0 := fun h ↦ (ε.isUnit.map (algebraMap (𝓞 F) F)).ne_zero h
  have hy0 : (((ε : 𝓞 F) * x : 𝓞 F) : F) ≠ 0 := mul_ne_zero hε0 hx0
  have hyu : IsUnit (Ideal.Quotient.mk I.val ((ε : 𝓞 F) * x)) := by
    rw [map_mul]
    exact (ε.isUnit.map _).mul hxu
  have hclass : (QuotientGroup.mk (hxu.unit, modulusSigns S (Units.mk0 (x : F) hx0)) :
      SignedResidueClass I S) = QuotientGroup.mk (hyu.unit, modulusSigns S (Units.mk0 _ hy0)) := by
    rw [signedResidueClass_eq_iff]
    refine ⟨ε, Prod.ext ?_ ?_⟩
    · apply Units.ext
      simp only [signedUnitHom, MonoidHom.prod_apply, Prod.fst_mul, Units.val_mul, Units.coe_map,
        IsUnit.unit_spec, map_mul]
      rfl
    · simp only [signedUnitHom, MonoidHom.prod_apply, Prod.snd_mul, MonoidHom.comp_apply,
        ← map_mul]
      congr 1
      apply Units.ext
      simp only [Units.val_mul, Units.coe_map, Units.val_mk0]
      rfl
  funext T
  induction T using Quotient.inductionOn with
  | _ P =>
    have h := residueOrbitAction_mk M places ((ε : 𝓞 F) * x) hyu
      (modulusSigns S (Units.mk0 _ hy0)) P
    rw [← hclass] at h
    exact (congrArg (DivisionOrbit.mk M places)
      (sec6b_idealTransport_principal M places X hXc _ hy0 hyu hσ hε P)).trans h.symm

private theorem sec6b_isCoprime_of_isUnit {x : 𝓞 F} (h : IsUnit (Ideal.Quotient.mk I.val x)) :
    IsCoprime (Ideal.span {x}) I.val := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq] at hu
  exact Ideal.isCoprime_iff_exists.mpr ⟨x * c, Ideal.mem_span_singleton'.mpr ⟨c, mul_comm _ _⟩,
    -(x * c - 1), I.val.neg_mem hu, by ring⟩

private theorem sec6b_span_mem {x : 𝓞 F} (hx0 : (x : F) ≠ 0) :
    Ideal.span {x} ∈ (Ideal (𝓞 F))⁰ := by
  refine mem_nonZeroDivisors_iff_ne_zero.mpr ?_
  rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rintro rfl
  exact hx0 rfl

private theorem sec6b_isUnit_of_isCoprime {x : 𝓞 F} (h : IsCoprime (Ideal.span {x}) I.val) :
    IsUnit (Ideal.Quotient.mk I.val x) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Ideal.isCoprime_iff_exists.mp h
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I.val t) ?_
  rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq]
  have : t * x - 1 = -z := by rw [← hyz]; ring
  rw [this]
  exact I.val.neg_mem hz

private theorem sec6b_orbitIdealMap_congr {a b : (Ideal (𝓞 F))⁰} (hab : a = b)
    (ha : IsCoprime a.val I.val) (hb : IsCoprime b.val I.val) :
    orbitIdealMap M places a ha = orbitIdealMap M places b hb := by
  subst hab
  rfl

private theorem sec6b_orbitIdealMap_iterate (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (n : ℕ) :
    (orbitIdealMap M places a ha)^[n] =
      orbitIdealMap M places (a ^ n) (by rw [SubmonoidClass.coe_pow]; exact ha.pow_left) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, sec6b_orbitIdealMap_congr M places (pow_zero a) _ isCoprime_one_left,
      sec6b_orbitIdealMap_one]
  | succ n ih =>
    rw [Function.iterate_succ, ih, ← orbitIdealMap_mul]
    exact sec6b_orbitIdealMap_congr M places (pow_succ' a n).symm _ _

end Sec6bPrincipal

/-- Paper: Complete Lemma III.2.4.1.6, p. 263. A principal ideal (a), prime to I, acts on each component 𝒯_γ by
translation by the class of (ā, sgn_S(a)) in C_{I,S}. -/
theorem formalIdealAction_principal (a : Fˣ) (b : Resˣ) (s : Signs)
    (h : HasSignedResidue I S a b s) :
    formalIdealAction M places ⟨_, h.mem_idealsPrimeToLevel⟩ =
      residueOrbitAction M places (QuotientGroup.mk (b, s)) := by
  obtain ⟨⟨x, d, hd0, hdu, hxad, hxb⟩, hs⟩ := id h
  have hdF : (d : F) ≠ 0 := by
    intro h0
    exact hd0 (RingOfIntegers.coe_injective (h0.trans rfl))
  have hx0 : (x : F) ≠ 0 := by
    rw [hxad]
    exact mul_ne_zero a.ne_zero hdF
  have hxu : IsUnit (Ideal.Quotient.mk I.val x) := by
    rw [hxb]
    exact b.isUnit.mul hdu
  let X : sec6b_integralPrimeTo I := ⟨⟨_, sec6b_span_mem hx0⟩, sec6b_isCoprime_of_isUnit hxu⟩
  let D : sec6b_integralPrimeTo I := ⟨⟨_, sec6b_span_mem hdF⟩, sec6b_isCoprime_of_isUnit hdu⟩
  have hfrac : (⟨_, h.mem_idealsPrimeToLevel⟩ : idealsPrimeToLevel I) * sec6b_ofIntegral I D =
      sec6b_ofIntegral I X := by
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul, coe_toPrincipalIdeal]
    change FractionalIdeal.spanSingleton _ (a : F) *
        ((Ideal.span {d} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
      ((Ideal.span {x} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul]
    congr 1
    exact hxad.symm
  have hρ : formalIdealAction M places ⟨_, h.mem_idealsPrimeToLevel⟩ =
      formalIdealAction M places (sec6b_ofIntegral I X) *
        (formalIdealAction M places (sec6b_ofIntegral I D))⁻¹ :=
    eq_mul_inv_of_mul_eq (by rw [← map_mul, hfrac])
  have hX : formalIdealAction M places (sec6b_ofIntegral I X) = residueOrbitAction M places
      (QuotientGroup.mk (hxu.unit, modulusSigns S (Units.mk0 (x : F) hx0))) :=
    Equiv.coe_inj.mp ((formalIdealAction_integral M places X.val (sec6b_coprime X)).trans
      (sec6b_orbitIdealMap_principal M places X.val (sec6b_coprime X) x rfl hx0 hxu))
  have hD : formalIdealAction M places (sec6b_ofIntegral I D) = residueOrbitAction M places
      (QuotientGroup.mk (hdu.unit, modulusSigns S (Units.mk0 (d : F) hdF))) :=
    Equiv.coe_inj.mp ((formalIdealAction_integral M places D.val (sec6b_coprime D)).trans
      (sec6b_orbitIdealMap_principal M places D.val (sec6b_coprime D) d rfl hdF hdu))
  have hpair : (hxu.unit, modulusSigns S (Units.mk0 (x : F) hx0)) *
      (hdu.unit, modulusSigns S (Units.mk0 (d : F) hdF))⁻¹ = (b, s) := by
    refine Prod.ext ?_ ?_
    · apply Units.ext
      simp only [Prod.fst_mul, Prod.fst_inv, Units.val_mul, IsUnit.unit_spec]
      rw [hxb, mul_assoc, IsUnit.mul_val_inv, mul_one]
    · simp only [Prod.snd_mul, Prod.snd_inv, ← hs, ← map_inv, ← map_mul]
      congr 1
      apply Units.ext
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, hxad,
        mul_inv_cancel_right₀ hdF]
  have hcl : (QuotientGroup.mk (hxu.unit, modulusSigns S (Units.mk0 (x : F) hx0)) :
      SignedResidueClass I S) * (QuotientGroup.mk (hdu.unit, modulusSigns S (Units.mk0 (d : F) hdF)))⁻¹ =
      QuotientGroup.mk (b, s) := by
    rw [← hpair]
    rfl
  rw [hρ, hX, hD, ← hcl]
  exact (map_mul_inv (residueOrbitAction M places) _ _).symm

section Sec6bStabilizer

private theorem sec6b_rayPrincipal_acts_trivially (r : idealsPrimeToLevel I)
    (hr : r ∈ rayPrincipalSubgroup I S) : formalIdealAction M places r = 1 := by
  obtain ⟨z, hz, hpos, b, d, hd0, hdu, hbd, hbI⟩ := hr
  have h : HasSignedResidue I S z 1 1 := by
    refine ⟨⟨b, d, hd0, hdu, hbd, ?_⟩, ?_⟩
    · rw [Units.val_one, one_mul]
      exact Ideal.Quotient.eq.mpr hbI
    · funext τ
      apply Units.ext
      exact sign_pos (hpos τ.val τ.property)
  have hr : r = ⟨_, h.mem_idealsPrimeToLevel⟩ := Subtype.ext hz.symm
  rw [hr, formalIdealAction_principal M places z 1 1 h]
  exact map_one (residueOrbitAction M places)

private theorem sec6b_mem_of_fixes (y : idealsPrimeToLevel I) (T : DivisionOrbit M places)
    (hT : formalIdealAction M places y T = T) : y ∈ rayPrincipalSubgroup I S := by
  have hcomp := formalIdealAction_component M places y T
  rw [hT] at hcomp
  have hart : g.artin (ClassGroup.mk F y.val) = 1 := (mul_eq_left.mp hcomp.symm)
  have hcl : ClassGroup.mk F y.val = 1 := (MulEquiv.map_eq_one_iff g.artin).mp hart
  have hker : RayClassGroup.mk I S y ∈ (rayForget I S).ker := by
    rw [MonoidHom.mem_ker, rayForget_mk, hcl]
  rw [← rayDelta_range] at hker
  obtain ⟨p, hp⟩ := hker
  obtain ⟨z, hz⟩ := exists_hasSignedResidue I S p.1 p.2
  have hδ := rayDelta_apply I S z p.1 p.2 hz
  rw [hp] at hδ
  have hrel : (⟨_, hz.mem_idealsPrimeToLevel⟩ : idealsPrimeToLevel I)⁻¹ * y ∈
      rayPrincipalSubgroup I S := QuotientGroup.eq.mp hδ.symm
  have hy : y = ⟨_, hz.mem_idealsPrimeToLevel⟩ *
      ((⟨_, hz.mem_idealsPrimeToLevel⟩ : idealsPrimeToLevel I)⁻¹ * y) := by group
  have hρy : formalIdealAction M places y =
      residueOrbitAction M places (QuotientGroup.mk (p.1, p.2)) := by
    rw [hy, map_mul, sec6b_rayPrincipal_acts_trivially M places _ hrel, mul_one,
      formalIdealAction_principal M places z p.1 p.2 hz]
  have hfix : residueOrbitAction M places (QuotientGroup.mk (p.1, p.2)) T = T := by
    rw [← hρy, hT]
  obtain ⟨κ, -, huniq⟩ := residueOrbitAction_torsor M places T T rfl
  have h1 : (QuotientGroup.mk (p.1, p.2) : SignedResidueClass I S) = 1 :=
    (huniq _ hfix).trans (huniq 1 (by
      show residueOrbitAction M places 1 T = T
      rw [map_one, Equiv.Perm.one_apply])).symm
  have hpker : p ∈ (rayDelta I S).ker := by
    rw [rayDelta_ker]
    exact (QuotientGroup.eq_one_iff p).mp h1
  rw [MonoidHom.mem_ker, hp] at hpker
  exact (RayClassGroup.mk_eq_one_iff I S y).mp hpker

end Sec6bStabilizer

/-- Paper: Complete Theorem III.2.4.1.5 and Theorem III.2.2.2.1(1), pp. 258, 263. The kernel of the action is precisely the subgroup of
principal ideals having a generator congruent to 1 mod I and positive at S. -/
theorem formalIdealAction_ker : (formalIdealAction M places).ker = rayPrincipalSubgroup I S := by
  ext y
  rw [MonoidHom.mem_ker]
  constructor
  · intro hy
    obtain ⟨T, -⟩ := DivisionOrbit.component_surjective M places 1
    exact sec6b_mem_of_fixes M places y T (by rw [hy, Equiv.Perm.one_apply])
  · exact sec6b_rayPrincipal_acts_trivially M places y

/-- Paper: Complete Theorem III.2.4.1.5, p. 263. The induced action of Cl_{I,S}(F) on 𝒯. -/
@[expose] def rayClassOrbitAction : RayClassGroup I S →* Equiv.Perm (DivisionOrbit M places) :=
  QuotientGroup.lift (rayPrincipalSubgroup I S) (formalIdealAction M places)
    (formalIdealAction_ker M places).ge

/-- Paper: Complete Theorem III.2.4.1.5, p. 263. The class of 𝔞 acts as Ψ_𝔞. -/
theorem rayClassOrbitAction_mk (a : idealsPrimeToLevel I) :
    rayClassOrbitAction M places (RayClassGroup.mk I S a) = formalIdealAction M places a :=
  rfl

/-- Paper: Complete Theorem III.2.4.1.5 and Theorem III.2.2.2.1(1), pp. 258, 263. The action of Cl_{I,S}(F) on 𝒯 is simply transitive. -/
theorem rayClassOrbitAction_simplyTransitive (T T' : DivisionOrbit M places) :
    ∃! κ : RayClassGroup I S, rayClassOrbitAction M places κ T = T' := by
  obtain ⟨κ0, hκ0⟩ := rayForget_surjective I S (g.artin.symm (T.component⁻¹ * T'.component))
  obtain ⟨a0, rfl⟩ := RayClassGroup.mk_surjective I S κ0
  rw [rayForget_mk] at hκ0
  have hcomp : (formalIdealAction M places a0 T).component = T'.component := by
    rw [formalIdealAction_component, hκ0, MulEquiv.apply_symm_apply, mul_inv_cancel_left]
  obtain ⟨κ1, hκ1, -⟩ := residueOrbitAction_torsor M places _ T' hcomp
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective κ1
  obtain ⟨z, hz⟩ := exists_hasSignedResidue I S p.1 p.2
  refine ⟨RayClassGroup.mk I S (⟨_, hz.mem_idealsPrimeToLevel⟩ * a0), ?_, ?_⟩
  · show rayClassOrbitAction M places (RayClassGroup.mk I S _) T = T'
    rw [rayClassOrbitAction_mk, map_mul, Equiv.Perm.mul_apply,
      formalIdealAction_principal M places z p.1 p.2 hz]
    exact hκ1
  · intro κ hκ
    obtain ⟨y, rfl⟩ := RayClassGroup.mk_surjective I S κ
    set y' : idealsPrimeToLevel I := ⟨_, hz.mem_idealsPrimeToLevel⟩ * a0 with hy'
    have hy'T : formalIdealAction M places y' T = T' := by
      rw [hy', map_mul, Equiv.Perm.mul_apply, formalIdealAction_principal M places z p.1 p.2 hz]
      exact hκ1
    change rayClassOrbitAction M places (RayClassGroup.mk I S y) T = T' at hκ
    rw [rayClassOrbitAction_mk] at hκ
    have hfix : formalIdealAction M places (y⁻¹ * y') T = T := by
      rw [map_mul, Equiv.Perm.mul_apply, hy'T, ← hκ, ← Equiv.Perm.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    exact QuotientGroup.eq.mpr (sec6b_mem_of_fixes M places _ T hfix)

/-- Paper: Complete Lemma III.2.4.1.7, (III.2.4.1.5), p. 264. For u ∤ I, with r_u the order of the class of 𝔭_u in
Cl(F), the r_u-th iterate of Ψ_{𝔭_u} acts on every component by translation by Θ_{I,S}(𝔔),
for any prime 𝔔 of H above 𝔭_u. -/
theorem orbitIdealMap_prime_iterate (u : HeightOneSpectrum (𝓞 F)) (hu : ¬ u.asIdeal ∣ I.val)
    (Q : HeightOneSpectrum (𝓞 H)) (hQ : Q.asIdeal.LiesOver u.asIdeal)
    (hQI : FractionalIdeal.mk0 H (primeIdeal Q) ∈ idealsPrimeToLevel (extendedLevel H I)) :
    (orbitIdealMap M places (primeIdeal u) (primeIdeal_isCoprime_of_not_dvd u hu))^[
        orderOf (ClassGroup.mk0 (primeIdeal u))] =
      ⇑(residueOrbitAction M places (normCharacter I S g ⟨_, hQI⟩)) := by
  have hr : orderOf (ClassGroup.mk0 (primeIdeal u)) = orderOf (g.sigma (primeIdeal u)) :=
    (MulEquiv.orderOf_eq g.artin _).symm
  obtain ⟨ξ, hξ, hspan⟩ := normParameter_descends c u
  rw [sec6b_orbitIdealMap_iterate]
  set X := primeIdeal u ^ orderOf (ClassGroup.mk0 (primeIdeal u)) with hXdef
  have hX : X.val = Ideal.span {ξ} := by
    rw [hspan, hXdef, SubmonoidClass.coe_pow, hr]
    rfl
  have hXc : IsCoprime X.val I.val := by
    rw [hXdef, SubmonoidClass.coe_pow]
    exact (primeIdeal_isCoprime_of_not_dvd u hu).pow_left
  have hξ0 : (ξ : F) ≠ 0 := by
    intro h0
    have hξ0' : ξ = 0 := RingOfIntegers.coe_injective (h0.trans rfl)
    have hX0 := X.property
    rw [mem_nonZeroDivisors_iff_ne_zero, hX, hξ0'] at hX0
    exact hX0 (by rw [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  have hξu : IsUnit (Ideal.Quotient.mk I.val ξ) := sec6b_isUnit_of_isCoprime (hX ▸ hXc)
  rw [sec6b_orbitIdealMap_principal M places X hXc ξ hX hξ0 hξu,
    normCharacter_prime I S c u hu Q hQ hQI ξ hξ (Units.mk0 (ξ : F) hξ0) rfl hξu.unit
      (IsUnit.unit_spec hξu)]

section Realization

universe uZ uΩ
variable (Z : Type uZ) [CommRing Z] [Algebra F Z] (Ω : Type uΩ) [Field Ω] [Algebra F Ω]

variable {M places Z Ω} in
/-- Paper: Complete Proposition III.2.4.2.2, p. 265. The reduction hypothesis at a finite prime 𝔭 = 𝔭_v ∤ I
for an identification Z(F̄) = 𝒯: Ψ_𝔭 is induced by an endomorphism φ of Z over F (acting on
geometric points by composition), and φ extends to an endomorphism φ' of a finite étale
A_𝔭-scheme 𝒵 with generic fibre Z, whose reduction modulo 𝔭 is the #(A/𝔭)-power Frobenius.
Here A_𝔭 is the localization of A at 𝔭, and F ⊗_A 𝒵 = F ⊗_{A_𝔭} 𝒵 is the generic fibre. -/
@[expose] def IsFrobeniusRealizedAt (label : (Z →ₐ[F] Ω) ≃ DivisionOrbit M places)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val) : Prop :=
  ∃ φ : Z →ₐ[F] Z,
    (∀ P : Z →ₐ[F] Ω, label (P.comp φ) =
      orbitIdealMap M places (primeIdeal v) (primeIdeal_isCoprime_of_not_dvd v hv) (label P)) ∧
    ∃ (𝒵 : Type uZ) (_ : CommRing 𝒵) (_ : Algebra (𝓞 F) 𝒵)
      (_ : Algebra (Localization.AtPrime v.asIdeal) 𝒵)
      (_ : IsScalarTower (𝓞 F) (Localization.AtPrime v.asIdeal) 𝒵),
      Module.Finite (Localization.AtPrime v.asIdeal) 𝒵 ∧
      Algebra.Etale (Localization.AtPrime v.asIdeal) 𝒵 ∧
      ∃ (φ' : 𝒵 →ₐ[Localization.AtPrime v.asIdeal] 𝒵) (e : F ⊗[𝓞 F] 𝒵 ≃ₐ[F] Z),
        (∀ x : 𝒵, e (1 ⊗ₜ φ' x) = φ (e (1 ⊗ₜ x))) ∧
        ∀ x : 𝒵, φ' x - x ^ v.asIdeal.absNorm ∈ v.asIdeal.map (algebraMap (𝓞 F) 𝒵)

/-- Paper: Complete Proposition III.2.4.2.2, p. 265. The hypotheses of Proposition 6.9 on an F-scheme Z given
independently: an identification Z(F̄) = 𝒯 and a finite set of primes, containing the
divisors of I, outside which the reduction hypothesis holds. Finiteness and étaleness of Z
are imposed separately. -/
structure IndependentRealization where
  label : (Z →ₐ[F] Ω) ≃ DivisionOrbit M places
  bad : Finset (HeightOneSpectrum (𝓞 F))
  level_bad (v : HeightOneSpectrum (𝓞 F)) : v.asIdeal ∣ I.val → v ∈ bad
  good (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ bad) :
    IsFrobeniusRealizedAt label v fun h ↦ hv (level_bad v h)

variable {M places Z Ω} [Module.Finite F Z] [Algebra.Etale F Z] [IsAlgClosure F Ω]

section Sec6bAbelian

private theorem sec6b_good_transitive (R : IndependentRealization M places Z Ω)
    (T T' : DivisionOrbit M places) :
    ∃ y ∈ sec6b_goodSubgroup I R.bad R.level_bad, formalIdealAction M places y T = T' := by
  classical
  obtain ⟨κ, hκ, -⟩ := rayClassOrbitAction_simplyTransitive M places T T'
  obtain ⟨a, ha, hcount⟩ := rayClass_exists_rep_avoiding I S
    (R.bad.filter fun v ↦ ¬ v.asIdeal ∣ I.val) (fun v hv ↦ (Finset.mem_filter.mp hv).2) κ
  refine ⟨a, sec6b_mem_goodSubgroup I R.bad R.level_bad a fun v hv ↦ hcount v ?_, ?_⟩
  · by_cases h : v.asIdeal ∣ I.val
    · exact Or.inr h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv, h⟩)
  · rw [← rayClassOrbitAction_mk, ha]
    exact hκ

private def sec6b_transport (R : IndependentRealization M places Z Ω)
    (σ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω) (T : DivisionOrbit M places) :
    DivisionOrbit M places :=
  R.label (sec6b_act σ (R.label.symm T))

private theorem sec6b_transport_commute (R : IndependentRealization M places Z Ω)
    (σ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω) (y : idealsPrimeToLevel I)
    (hy : y ∈ sec6b_goodSubgroup I R.bad R.level_bad) (T : DivisionOrbit M places) :
    formalIdealAction M places y (sec6b_transport R σ T) =
      sec6b_transport R σ (formalIdealAction M places y T) := by
  induction hy using Subgroup.closure_induction generalizing T with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨φ, hφ, -⟩ := R.good v hv
    have hρ : ⇑(formalIdealAction M places (primeToLevel I v (fun h ↦ hv (R.level_bad v h)))) =
        orbitIdealMap M places (primeIdeal v)
          (primeIdeal_isCoprime_of_not_dvd v (fun h ↦ hv (R.level_bad v h))) :=
      formalIdealAction_integral M places _ _
    rw [hρ]
    simp only [sec6b_transport]
    obtain ⟨P, rfl⟩ := R.label.surjective T
    rw [Equiv.symm_apply_apply, ← hφ, ← hφ, Equiv.symm_apply_apply, sec6b_act_comp]
  | one => simp only [map_one, Equiv.Perm.one_apply]
  | mul y y' _ _ ih ih' => rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih', ih]
  | inv y _ ih =>
    apply (formalIdealAction M places y).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, ih,
      ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

private theorem sec6b_galois_comm (R : IndependentRealization M places Z Ω)
    (σ τ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω) : σ * τ = τ * σ := by
  apply sec6b_eq_of_act
  intro P
  apply R.label.injective
  rw [sec6b_act_mul, sec6b_act_mul]
  let G : Set (DivisionOrbit M places → DivisionOrbit M places) :=
    {f | ∃ y ∈ sec6b_goodSubgroup I R.bad R.level_bad, f = ⇑(formalIdealAction M places y)}
  have hG : ∀ g ∈ G, ∀ h ∈ G, ∀ x, g (h x) = h (g x) := by
    rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ x
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_comm, map_mul, Equiv.Perm.mul_apply]
  have htrans : ∀ x x', ∃ g ∈ G, g x = x' := by
    intro x x'
    obtain ⟨y, hy, h⟩ := sec6b_good_transitive R x x'
    exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  have hc (ρ : allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω) :
      ∀ g ∈ G, ∀ x, g (sec6b_transport R ρ x) = sec6b_transport R ρ (g x) := by
    rintro _ ⟨y, hy, rfl⟩ x
    exact sec6b_transport_commute R ρ y hy x
  have key := sec6b_commute_of_centralizer G hG htrans (sec6b_transport R σ)
    (sec6b_transport R τ) (hc σ) (hc τ) (R.label P)
  simpa only [sec6b_transport, Equiv.symm_apply_apply] using key

end Sec6bAbelian

/-- Paper: Complete Proposition III.2.4.2.2, p. 265. The point field K of Z is abelian over F. -/
theorem IndependentRealization.isAbelianGalois (R : IndependentRealization M places Z Ω) :
    IsAbelianGalois F (allPointField F Z Ω) := by
  have hgal : IsGalois F (allPointField F Z Ω) := sec6b_isGalois
  have hcomm : IsMulCommutative (allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω) :=
    ⟨⟨sec6b_galois_comm R⟩⟩
  exact { toIsGalois := hgal, toIsMulCommutative := hcomm }

section Sec6bSpecialization

open IsLocalRing

variable {K : Type*} [Field K] [NumberField K] [Algebra F K]
  {v : HeightOneSpectrum (𝓞 F)} {Q : Ideal (𝓞 K)} [Q.IsPrime] [hQ : Q.LiesOver v.asIdeal]
  {A : Type*} [CommRing A] [Algebra (𝓞 F) A] [Algebra (Localization.AtPrime v.asIdeal) A]
  [IsScalarTower (𝓞 F) (Localization.AtPrime v.asIdeal) A]

/-- Clear a denominator outside v. Its image stays outside Q, so every coordinate of the
point lies in the local ring at Q. -/
private theorem sec6b_extend_point [Module.Finite (Localization.AtPrime v.asIdeal) A]
    (P : A →ₐ[𝓞 F] K) :
    ∃ f : A →ₐ[𝓞 F] Localization.AtPrime Q,
      ∀ x, Localization.mapToFractionRing K Q.primeCompl (Localization.AtPrime Q)
        Q.primeCompl_le_nonZeroDivisors (f x) = P x := by
  let j := Localization.mapToFractionRing K Q.primeCompl (Localization.AtPrime Q)
    Q.primeCompl_le_nonZeroDivisors
  have hj : Function.Injective j := by
    exact (IsLocalization.lift_injective_iff
      (Localization.map_isUnit_of_le K _ Q.primeCompl_le_nonZeroDivisors)).mpr
        fun a b ↦ ⟨fun h ↦ congrArg _ (IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors h),
          fun h ↦ congrArg _ (IsFractionRing.injective (𝓞 K) K h)⟩
  let e := AlgEquiv.ofInjective (j.restrictScalars (𝓞 F)) hj
  have hP (x : A) : P x ∈ (j.restrictScalars (𝓞 F)).range := by
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization v.asIdeal.primeCompl x
      (Algebra.IsIntegral.isIntegral (R := Localization.AtPrime v.asIdeal) x)
    obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (hm.map P)
    have hs : algebraMap (𝓞 F) (𝓞 K) m.val ∈ Q.primeCompl := by
      intro h
      apply m.property
      exact (congrArg (fun J : Ideal (𝓞 F) ↦ m.val ∈ J) hQ.over).mpr h
    apply (Localization.mem_range_mapToFractionRing_iff K _ (Localization.AtPrime Q)
      Q.primeCompl_le_nonZeroDivisors _).mpr
    refine ⟨a, _, hs, IsLocalization.eq_mk'_iff_mul_eq.mpr ?_⟩
    rw [ha, Submonoid.smul_def, map_smul, Algebra.smul_def, mul_comm]
    rfl
  refine ⟨e.symm.toAlgHom.comp (P.codRestrict _ hP), fun x ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (P.codRestrict _ hP x))

/-- The two maps agree modulo the maximal ideal. Formal unramifiedness propagates this
agreement to all powers, whose intersection is zero. -/
private theorem sec6b_local_eq [Algebra.Etale (Localization.AtPrime v.asIdeal) A]
    (φ : A →ₐ[Localization.AtPrime v.asIdeal] A)
    (hφ : ∀ x, φ x - x ^ v.asIdeal.absNorm ∈ v.asIdeal.map (algebraMap (𝓞 F) A))
    (f : A →ₐ[𝓞 F] Localization.AtPrime Q)
    {σ : K ≃ₐ[F] K} (hσ : (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q) :
    hσ.localize.comp f = f.comp (φ.restrictScalars (𝓞 F)) := by
  have : Algebra.FormallyUnramified (𝓞 F) (Localization.AtPrime v.asIdeal) :=
    Algebra.FormallyUnramified.of_isLocalization v.asIdeal.primeCompl
  have := Algebra.FormallyUnramified.comp (𝓞 F) (Localization.AtPrime v.asIdeal) A
  let J := maximalIdeal (Localization.AtPrime Q)
  have hJ : J.under (𝓞 F) = v.asIdeal := by
    rw [← Ideal.under_under (B := 𝓞 K), Localization.AtPrime.under_maximalIdeal,
      ← Ideal.over_def Q v.asIdeal]
  have hle : v.asIdeal.map (algebraMap (𝓞 F) A) ≤ J.comap f := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, f.commutes]
    exact (show x ∈ J.under (𝓞 F) from hJ.symm ▸ hx)
  apply Algebra.FormallyUnramified.ext_of_iInf J
    (Ideal.iInf_pow_eq_bot_of_isLocalRing J Ideal.IsPrime.ne_top')
  intro x
  rw [AlgHom.comp_apply, hσ.isArithFrobAt_localize.mk_apply, hJ, ← Ideal.absNorm_eq_natCard,
    ← map_pow, AlgHom.comp_apply, eq_comm, Ideal.Quotient.eq]
  simpa only [AlgHom.restrictScalars_apply, Ideal.mem_comap, map_sub, map_pow] using hle (hφ x)

private theorem sec6b_specialize [Module.Finite (Localization.AtPrime v.asIdeal) A]
    [Algebra.Etale (Localization.AtPrime v.asIdeal) A]
    (φ : A →ₐ[Localization.AtPrime v.asIdeal] A)
    (hφ : ∀ x, φ x - x ^ v.asIdeal.absNorm ∈ v.asIdeal.map (algebraMap (𝓞 F) A))
    (P : A →ₐ[𝓞 F] K) {σ : K ≃ₐ[F] K}
    (hσ : (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q) (x : A) :
    σ (P x) = P (φ x) := by
  obtain ⟨f, hf⟩ := sec6b_extend_point (v := v) (Q := Q) P
  let j := Localization.mapToFractionRing K Q.primeCompl (Localization.AtPrime Q)
    Q.primeCompl_le_nonZeroDivisors
  have he : σ.toRingHom.comp j.toRingHom = j.toRingHom.comp hσ.localize.toRingHom := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    refine RingHom.ext fun a ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      hσ.localize_algebraMap, j.commutes]
    rfl
  rw [← hf, ← hf (φ x)]
  exact (DFunLike.congr_fun he (f x)).trans
    (congrArg j (DFunLike.congr_fun (sec6b_local_eq φ hφ f hσ) x))

end Sec6bSpecialization

section Sec6bRecognition

local notation "L" => allPointField F Z Ω

/-- The Galois group acts faithfully on the finite set of geometric points. -/
private theorem sec6b_finite_pointField : FiniteDimensional F L := by
  have : IsGalois F L := sec6b_isGalois
  have : Finite (L ≃ₐ[F] L) :=
    Finite.of_injective (fun σ : L ≃ₐ[F] L ↦ sec6b_act σ)
      fun σ τ h ↦ sec6b_eq_of_act σ τ (congrFun h)
  exact IsGalois.finiteDimensional_of_finite F L

private theorem sec6b_exists_frob (v : HeightOneSpectrum (𝓞 F))
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ σ : L ≃ₐ[F] L, (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q := by
  have : FiniteDimensional F L := sec6b_finite_pointField
  have : NumberField L := NumberField.of_module_finite F L
  have : IsGalois F L := sec6b_isGalois
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 F) (L ≃ₐ[F] L) Q

/-- Compare the two actions on the integral model, then extend equality to the generic
fibre using its tensor product presentation. -/
private theorem sec6b_frob_act (R : IndependentRealization M places Z Ω)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val)
    (h : IsFrobeniusRealizedAt R.label v hv)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] (σ : L ≃ₐ[F] L)
    (hσ : (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q)
    (T : DivisionOrbit M places) :
    sec6b_transport R σ T = formalIdealAction M places (primeToLevel I v hv) T := by
  have : FiniteDimensional F L := sec6b_finite_pointField
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨φ, hφ, A, _, _, _, _, hfin, het, ψ, e, he, hψ⟩ := h
  obtain ⟨P, rfl⟩ := R.label.surjective T
  let p : Z →ₐ[F] L := P.codRestrict (allPointField F Z Ω).toSubalgebra
    (sec6b_mem_allPointField P)
  let f := ((p.comp e.toAlgHom).restrictScalars (𝓞 F)).comp Algebra.TensorProduct.includeRight
  have eq : (σ.toAlgHom.comp p).comp e.toAlgHom = (p.comp φ).comp e.toAlgHom := by
    apply (Algebra.TensorProduct.liftEquivRight (𝓞 F) F A L).symm.injective
    refine AlgHom.ext fun x ↦ ?_
    have hfx : σ (p (e (1 ⊗ₜ x))) = p (e (1 ⊗ₜ ψ x)) :=
      sec6b_specialize ψ hψ f hσ x
    rw [he] at hfx
    exact hfx
  have hact : sec6b_act σ P = P.comp φ := by
    refine AlgHom.ext fun z ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective z
    exact congrArg Subtype.val (DFunLike.congr_fun eq x)
  have ha : ⇑(formalIdealAction M places (primeToLevel I v hv)) =
      orbitIdealMap M places (primeIdeal v) (primeIdeal_isCoprime_of_not_dvd v hv) :=
    formalIdealAction_integral M places _ _
  rw [sec6b_transport, Equiv.symm_apply_apply, hact, hφ, ha]

private theorem sec6b_transport_inj (R : IndependentRealization M places Z Ω) :
    Function.Injective (sec6b_transport R) := by
  intro σ τ h
  apply sec6b_eq_of_act
  intro P
  apply R.label.injective
  simpa only [sec6b_transport, Equiv.symm_apply_apply] using congrFun h (R.label P)

private theorem sec6b_transport_mul (R : IndependentRealization M places Z Ω)
    (σ τ : L ≃ₐ[F] L) (T : DivisionOrbit M places) :
    sec6b_transport R (σ * τ) T = sec6b_transport R σ (sec6b_transport R τ T) := by
  simp only [sec6b_transport, sec6b_act_mul, Equiv.symm_apply_apply]

private theorem sec6b_transport_one (R : IndependentRealization M places Z Ω)
    (T : DivisionOrbit M places) : sec6b_transport R 1 T = T :=
  R.label.apply_symm_apply T

private theorem sec6b_good_lift (R : IndependentRealization M places Z Ω)
    (y : idealsPrimeToLevel I) (hy : y ∈ sec6b_goodSubgroup I R.bad R.level_bad) :
    ∃ σ : L ≃ₐ[F] L, ∀ T, sec6b_transport R σ T = formalIdealAction M places y T := by
  induction hy using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    have : FiniteDimensional F L := sec6b_finite_pointField
    have : NumberField L := NumberField.of_module_finite F L
    obtain ⟨Q, hQ, hQv⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
    obtain ⟨σ, hσ⟩ := sec6b_exists_frob v Q
    exact ⟨σ, sec6b_frob_act R v _ (R.good v hv) Q σ hσ⟩
  | one =>
    exact ⟨1, fun T ↦ by rw [sec6b_transport_one, map_one, Equiv.Perm.one_apply]⟩
  | mul y z _ _ ih ih' =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨τ, hτ⟩ := ih'
    exact ⟨σ * τ, fun T ↦ by rw [sec6b_transport_mul, hτ, hσ, map_mul, Equiv.Perm.mul_apply]⟩
  | inv y _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨σ⁻¹, fun T ↦ ?_⟩
    apply (formalIdealAction M places y).injective
    rw [← hσ, ← sec6b_transport_mul, mul_inv_cancel, sec6b_transport_one,
      ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

/-- Both actions commute with the transitive subgroup generated by good primes. Thus
agreement at a single orbit gives agreement everywhere. -/
private theorem sec6b_transport_ext (R : IndependentRealization M places Z Ω)
    (σ : L ≃ₐ[F] L) (a : idealsPrimeToLevel I) (T : DivisionOrbit M places)
    (h : sec6b_transport R σ T = formalIdealAction M places a T) :
    ∀ U, sec6b_transport R σ U = formalIdealAction M places a U := by
  intro U
  obtain ⟨y, hy, rfl⟩ := sec6b_good_transitive R T U
  rw [← sec6b_transport_commute R σ y hy, h, ← Equiv.Perm.mul_apply, ← map_mul,
    mul_comm, map_mul, Equiv.Perm.mul_apply]

private theorem sec6b_lift (R : IndependentRealization M places Z Ω) (a : idealsPrimeToLevel I) :
    ∃ σ : L ≃ₐ[F] L, ∀ T, sec6b_transport R σ T = formalIdealAction M places a T := by
  obtain ⟨T, -⟩ := DivisionOrbit.component_surjective M places 1
  obtain ⟨y, hy, h⟩ := sec6b_good_transitive R T (formalIdealAction M places a T)
  obtain ⟨σ, hσ⟩ := sec6b_good_lift R y hy
  exact ⟨σ, sec6b_transport_ext R σ a T ((hσ T).trans h)⟩

end Sec6bRecognition


/-- Paper: Complete Proposition III.2.4.2.2, (III.2.4.2.1), p. 265. There is a homomorphism 𝓘(I) → Gal(K/F),
𝔞 ↦ Ψ_𝔞, through which Gal(K/F) acts on Z(F̄) = 𝒯 by the ideal permutations. It is
surjective, its kernel is precisely the signed ray principal subgroup, and at every prime
v ∤ I for which the reduction hypothesis holds it gives the arithmetic Frobenius at every
prime of K above v. -/
theorem IndependentRealization.artin (R : IndependentRealization M places Z Ω) :
    ∃ ρ : idealsPrimeToLevel I →* (allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω),
      Function.Surjective ρ ∧ ρ.ker = rayPrincipalSubgroup I S ∧
      (∀ (a : idealsPrimeToLevel I) (P : Z →ₐ[F] Ω) (x : Z) (hx : P x ∈ allPointField F Z Ω),
        ((ρ a ⟨P x, hx⟩ : allPointField F Z Ω) : Ω) =
          R.label.symm (formalIdealAction M places a (R.label P)) x) ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val),
        IsFrobeniusRealizedAt R.label v hv → ∀ Q : Ideal (𝓞 (allPointField F Z Ω)),
          Q.IsPrime → Q.LiesOver v.asIdeal →
            (RingOfIntegers.mapAlgEquiv (ρ (primeToLevel I v hv))).toAlgHom.IsArithFrobAt Q := by
  choose f hf using sec6b_lift R
  let ρ : idealsPrimeToLevel I →* (allPointField F Z Ω ≃ₐ[F] allPointField F Z Ω) :=
    { toFun := f
      map_one' := sec6b_transport_inj R (funext fun T ↦ by
        rw [hf, map_one, Equiv.Perm.one_apply, sec6b_transport_one])
      map_mul' := fun a b ↦ sec6b_transport_inj R (funext fun T ↦ by
        rw [hf, sec6b_transport_mul, hf, hf, map_mul, Equiv.Perm.mul_apply]) }
  have hρ (a : idealsPrimeToLevel I) (T : DivisionOrbit M places) :
      sec6b_transport R (ρ a) T = formalIdealAction M places a T := hf a T
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro σ
    obtain ⟨T, -⟩ := DivisionOrbit.component_surjective M places 1
    obtain ⟨y, _, h⟩ := sec6b_good_transitive R T (sec6b_transport R σ T)
    exact ⟨y, sec6b_transport_inj R (funext fun U ↦
      (hρ y U).trans (sec6b_transport_ext R σ y T h.symm U).symm)⟩
  · rw [← formalIdealAction_ker M places]
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · intro h
      exact Equiv.ext fun T ↦ by rw [← hρ, h, sec6b_transport_one, Equiv.Perm.one_apply]
    · intro h
      exact sec6b_transport_inj R (funext fun T ↦ by
        rw [hρ, h, Equiv.Perm.one_apply, sec6b_transport_one])
  · intro a P x hx
    rw [← hρ, sec6b_transport, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (sec6b_act_apply (ρ a) P x).symm
  · intro v hv h Q hQ hQv
    obtain ⟨σ, hσ⟩ := sec6b_exists_frob v Q
    have he : ρ (primeToLevel I v hv) = σ := sec6b_transport_inj R (funext fun T ↦
      (hρ _ T).trans (sec6b_frob_act R v hv h Q σ hσ T).symm)
    rw [he]
    exact hσ

section Sec6bSplitting

/-- For an integral prime the ray generator is integral. Its denominator can be
cancelled modulo the level since it is a unit there. -/
private theorem sec6b_ray_prime (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val) :
    primeToLevel I v hv ∈ rayPrincipalSubgroup I S ↔ sec6b_signedGenerator I S v.asIdeal := by
  rw [mem_rayPrincipalSubgroup_iff, primeToLevel_val]
  constructor
  · rintro ⟨z, hz, hpos, b, d, -, hd, hb, hbd⟩
    have he : FractionalIdeal.spanSingleton (𝓞 F)⁰ (z : F) =
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← coe_toPrincipalIdeal, hz]
      rfl
    have hm : (z : F) ∈ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) :=
      he ▸ FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨a, -, ha⟩ := (FractionalIdeal.mem_coeIdeal _).mp hm
    refine ⟨a, ?_, ?_, fun τ hτ ↦ ?_⟩
    · apply FractionalIdeal.coeIdeal_injective (K := F)
      simp only [FractionalIdeal.coeIdeal_span_singleton, ha, he]
    · have hab : a * d = b := by
        apply RingOfIntegers.coe_injective
        rw [map_mul, ha]
        exact hb.symm
      apply Ideal.Quotient.eq.mp
      apply hd.mul_left_inj.mp
      rw [← map_mul, hab, map_one, one_mul]
      exact Ideal.Quotient.eq.mpr hbd
    · rw [RingOfIntegers.coe_eq_algebraMap a, ha]
      exact hpos τ hτ
  · rintro ⟨a, ha, hI, hs⟩
    have h0 : (a : F) ≠ 0 := by
      intro he
      exact v.ne_bot (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr
        (RingOfIntegers.coe_injective (he.trans rfl))))
    refine ⟨Units.mk0 (a : F) h0, ?_, hs, a, 1, one_ne_zero, ?_, ?_, hI⟩
    · apply Units.ext
      rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.coeIdeal_span_singleton (S := (𝓞 F)⁰) (P := F) a).symm.trans
        (congrArg (fun J : Ideal (𝓞 F) ↦ (J : FractionalIdeal (𝓞 F)⁰ F)) ha)
    · rw [map_one]
      exact isUnit_one
    · exact (mul_one (a : F)).symm

open NumberField.Chebotarev in
private theorem sec6b_split_iff {K : Type*} [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ ramifiedPrimes F K)
    (σ : K ≃ₐ[F] K) (hσ : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal →
      (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q) :
    (v.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank F K ↔ σ = 1 := by
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  rw [mem_ramifiedPrimes_iff, not_not] at hv
  have hf : IsArithFrobAt (𝓞 F) σ Q := hσ Q hQ.isPrime hQv
  have hmem := mem_frobeniusPrimeSet_mk_of_isArithFrobAt hv Q hf
  rw [← mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank]
  constructor
  · intro h
    have he : ConjClasses.mk σ = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hmem h
    exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  · rintro rfl
    exact hmem

end Sec6bSplitting


-- The second extension in the comparison of split primes is the ray class field
-- supplied by global class field theory. Bauer's criterion allows the finite exceptions.
/-- Paper: Complete Proposition III.2.4.2.2, p. 265. K has the splitting characterization of the ray class
field of modulus (I, S): it is finite abelian over F and a prime v ∤ I splits completely in
K exactly when it is generated by an element ≡ 1 mod I and positive at S. -/
theorem IndependentRealization.isSignedRayField (R : IndependentRealization M places Z Ω) :
    IsSignedRayField I S (allPointField F Z Ω) := by
  classical
  have hfin : FiniteDimensional F (allPointField F Z Ω) := sec6b_finite_pointField
  have : NumberField (allPointField F Z Ω) := NumberField.of_module_finite F _
  have : IsAbelianGalois F (allPointField F Z Ω) := R.isAbelianGalois
  obtain ⟨D, hD⟩ := sec6b_ray_exists (E := Ω) I S
  have : FiniteDimensional F D := hD.1
  have : NumberField D := NumberField.of_module_finite F _
  have : IsAbelianGalois F D := hD.2.1
  obtain ⟨ρ, -, hker, -, hf⟩ := R.artin
  let B := R.bad ∪ NumberField.Chebotarev.ramifiedPrimes F (allPointField F Z Ω)
  have hs (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ B) :
      (v.asIdeal.primesOver (𝓞 (allPointField F Z Ω))).ncard =
        Module.finrank F (allPointField F Z Ω) ↔
      (v.asIdeal.primesOver (𝓞 D)).ncard = Module.finrank F D := by
    obtain ⟨hg, hu⟩ := not_or.mp (mt Finset.mem_union.mpr hv)
    have hi : ¬ v.asIdeal ∣ I.val := fun h ↦ hg (R.level_bad v h)
    rw [sec6b_split_iff v hu _ (hf v hi (R.good v hg)), ← MonoidHom.mem_ker, hker,
      sec6b_ray_prime, hD.2.2 v hi]
    rfl
  have he : allPointField F Z Ω = D := by
    apply le_antisymm
    · apply (IntermediateField.le_iff_eventually_splitCompletely_imp_splitCompletely _ _).mpr
      exact Filter.mem_of_superset B.finite_toSet.compl_mem_cofinite fun v hv ↦ (hs v hv).mpr
    · apply (IntermediateField.le_iff_eventually_splitCompletely_imp_splitCompletely _ _).mpr
      exact Filter.mem_of_superset B.finite_toSet.compl_mem_cofinite fun v hv ↦ (hs v hv).mp
  exact he.symm ▸ hD

end Realization

variable {M} in
/-- Paper: Complete Lemma III.2.4.2.4, p. 265. At a finite prime 𝔭_v ∤ I and a place w of H above it, the
only I-division point of the completed module in the formal neighbourhood of the origin is
the origin: a point killed by [a] for every a ∈ I has coordinate zero. -/
theorem formalNeighbourhood_division_eq_origin (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal ∣ I.val) (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal)
    (P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H))
    (hP : ∀ a ∈ I.val, P ((M.action.act a).toPowerSeries.map
      (algebraMap (𝓞 H) (w.adicCompletionIntegers H))) = 0) :
    P PowerSeries.X = 0 := by
  have hle : ¬ I.val ≤ v.asIdeal := fun h ↦ hv (Ideal.dvd_iff_le.mpr h)
  obtain ⟨a, haI, hav⟩ := Set.not_subset.mp hle
  set f := (M.action.act a).toPowerSeries.map
    (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) with hf
  have hf0 : f.constantCoeff = 0 := by
    rw [hf, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (M.action.act a).zero_constantCoeff, map_zero]
  have hu : IsUnit (PowerSeries.coeff 1 f) := by
    rw [hf, PowerSeries.coeff_map, TauCeti.FormalModule.coeff_one_act,
      w.isUnit_algebraMap_adicCompletionIntegers_iff]
    intro hw'
    apply hav
    have hover : v.asIdeal = Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal :=
      (Ideal.liesOver_iff w.asIdeal v.asIdeal).mp hw
    rw [hover]
    exact hw'
  obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.mpr hf0
  have hr₀ : IsUnit r.constantCoeff := by
    rwa [hr, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at hu
  have hPr : IsUnit (P r) := (PowerSeries.isUnit_iff_constantCoeff.mpr hr₀).map P
  have h := hP a haI
  rw [← hf, hr, map_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hPr.ne_zero

end Action

section RationalExamples

/-- Paper: Complete Theorem III.2.4.1.5, p. 263. Non-vacuity over ℚ with I = (3) and the real place: the
ideal action is nontrivial and the ray class group of order 2 acts faithfully. -/
theorem rationalThreeActionWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c) (I : (Ideal (𝓞 ℚ))⁰)
      (places : DivisionPlaces ℚ I Set.univ),
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧ formalIdealAction M places ≠ 1 ∧
      Function.Injective (rayClassOrbitAction M places) ∧
      Nat.card (RayClassGroup I Set.univ) = 2 := by
  obtain ⟨g, c, M, I, a, places, ha, hI, -, hcard, hmove, -⟩ := rationalThreeOrbitWitness
  obtain ⟨T, -⟩ := DivisionOrbit.component_surjective M places 1
  have hbij : Function.Bijective
      fun κ : RayClassGroup I Set.univ ↦ rayClassOrbitAction M places κ T := by
    refine ⟨fun κ κ' h ↦ ?_, fun T' ↦ ?_⟩
    · obtain ⟨_, _, huniq⟩ :=
        rayClassOrbitAction_simplyTransitive M places T (rayClassOrbitAction M places κ' T)
      exact (huniq κ h).trans (huniq κ' rfl).symm
    · obtain ⟨κ, hκ, -⟩ := rayClassOrbitAction_simplyTransitive M places T T'
      exact ⟨κ, hκ⟩
  refine ⟨g, c, M, I, places, hI, fun h1 ↦ ?_, fun κ κ' h ↦ hbij.1 (congrFun
    (congrArg DFunLike.coe h) T), ?_⟩
  · have h := congrFun (formalIdealAction_integral M places a ha) T
    rw [h1, MonoidHom.one_apply, Equiv.Perm.one_apply] at h
    exact hmove T h.symm
  · rw [Nat.card_congr (Equiv.ofBijective _ hbij), hcard]

section Sec6bCyclotomicModel

open Polynomial

variable {n : ℕ} (v : HeightOneSpectrum (𝓞 ℚ))

local notation "B" => Localization.AtPrime v.asIdeal
local notation "A" => AdjoinRoot (cyclotomic n B)
local notation "Cyc" => AdjoinRoot (cyclotomic n ℚ)

/-- After tensoring with ℚ the localization of the coefficient ring disappears, and
the base change of the cyclotomic polynomial is again cyclotomic. -/
private theorem sec6b_generic_cyclotomic :
    ∃ e : ℚ ⊗[𝓞 ℚ] A ≃ₐ[ℚ] Cyc, e (1 ⊗ₜ AdjoinRoot.root (cyclotomic n B)) =
      AdjoinRoot.root (cyclotomic n ℚ) := by
  let D := Algebra.algebraMapSubmonoid ℚ v.asIdeal.primeCompl
  have : IsLocalization D ℚ := by
    apply IsLocalization.self
    rintro _ ⟨x, hx, rfl⟩
    exact Localization.map_isUnit_of_le ℚ _ v.asIdeal.primeCompl_le_nonZeroDivisors ⟨x, hx⟩
  let e := IsLocalization.algEquiv D (ℚ ⊗[𝓞 ℚ] B) ℚ
  let f := AdjoinRoot.tensorAlgEquiv (R := 𝓞 ℚ) (T := ℚ) (cyclotomic n B)
    (cyclotomic n (ℚ ⊗[𝓞 ℚ] B)) (map_cyclotomic n _)
  let g := AdjoinRoot.mapAlgEquiv e (cyclotomic n (ℚ ⊗[𝓞 ℚ] B)) (cyclotomic n ℚ)
    (by rw [map_cyclotomic])
  refine ⟨f.trans g, ?_⟩
  rw [AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

/-- Compare ring maps on the generator and on the coefficients. On coefficients,
localization reduces the comparison to uniqueness of ring maps out of ℤ. -/
private theorem sec6b_cyclotomic_reduction (ψ : A →ₐ[B] A)
    (hψ : ψ (AdjoinRoot.root (cyclotomic n B)) =
      AdjoinRoot.root (cyclotomic n B) ^ v.asIdeal.absNorm) (x : A) :
    ψ x - x ^ v.asIdeal.absNorm ∈ v.asIdeal.map (algebraMap (𝓞 ℚ) A) := by
  let J := v.asIdeal.map (algebraMap (𝓞 ℚ) A)
  let q := Ideal.Quotient.mk J
  apply Ideal.Quotient.eq.mp
  rcases subsingleton_or_nontrivial (A ⧸ J) with h | h
  · exact Subsingleton.elim _ _
  have hp := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have : Fact v.asIdeal.absNorm.Prime := ⟨hp⟩
  have : CharP (A ⧸ J) v.asIdeal.absNorm := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap (𝓞 ℚ) A)]
    exact Ideal.mem_map_of_mem _ ((Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mpr
      dvd_rfl)
  have he : q.comp ψ.toRingHom = (frobenius (A ⧸ J) v.asIdeal.absNorm).comp q := by
    apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
      have uniq (f g : 𝓞 ℚ →+* A ⧸ J) : f = g := by
        apply RingHom.ext
        intro a
        obtain ⟨b, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
        exact RingHom.congr_fun (RingHom.ext_int
          (f.comp Rat.ringOfIntegersEquiv.symm.toRingHom)
          (g.comp Rat.ringOfIntegersEquiv.symm.toRingHom)) b
      exact uniq _ _
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hψ,
        map_pow, frobenius_def]
  exact (RingHom.congr_fun he x).trans (map_pow q x _).symm

private theorem sec6b_cyclotomic_lift (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) :
    Algebra.Etale B A ∧ ∃ ψ : A →ₐ[B] A,
      ψ (AdjoinRoot.root (cyclotomic n B)) =
        AdjoinRoot.root (cyclotomic n B) ^ v.asIdeal.absNorm := by
  have hu : IsUnit (n : B) := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) B)]
    exact IsLocalization.map_units B (⟨_, hn⟩ : v.asIdeal.primeCompl)
  have hcop : n.Coprime v.asIdeal.absNorm :=
    ((Rat.HeightOneSpectrum.prime_absNorm_asIdeal v).coprime_iff_not_dvd.mpr
      (mt (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mpr hn)).symm
  constructor
  · apply (cyclotomic.monic n B).etale_adjoinRoot_iff.mpr
    have h := separable_X_pow_sub_C_unit (1 : Bˣ) hu
    rw [Units.val_one, C_1] at h
    exact h.of_dvd (cyclotomic.dvd_X_pow_sub_one n B)
  · have h : aeval (AdjoinRoot.root (cyclotomic n B)) (cyclotomic n B) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hpow := TauCeti.aeval_pow_cyclotomic_div_gcd_eq_zero h v.asIdeal.absNorm
    rw [hcop.gcd_eq_one, Nat.div_one] at hpow
    exact ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId B A) _ hpow, AdjoinRoot.liftAlgHom_root ..⟩

private theorem sec6b_cyclotomic_good {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {M : IntegralModel c} {I : (Ideal (𝓞 ℚ))⁰} {places : DivisionPlaces ℚ I Set.univ}
    (hI : I.val = Ideal.span {(n : 𝓞 ℚ)})
    (label : (Cyc →ₐ[ℚ] AlgebraicClosure ℚ) ≃ DivisionOrbit M places)
    (hv : ¬ v.asIdeal ∣ I.val)
    (h : ∀ P, label.symm (orbitIdealMap M places (primeIdeal v)
      (primeIdeal_isCoprime_of_not_dvd v hv) (label P)) (AdjoinRoot.root (cyclotomic n ℚ)) =
        P (AdjoinRoot.root (cyclotomic n ℚ)) ^ v.asIdeal.absNorm) :
    IsFrobeniusRealizedAt label v hv := by
  have hn : (n : 𝓞 ℚ) ∉ v.asIdeal := by
    rwa [Ideal.dvd_iff_le, hI, Ideal.span_singleton_le_iff_mem] at hv
  obtain ⟨het, ψ, hψ⟩ := sec6b_cyclotomic_lift v hn
  obtain ⟨e, he⟩ := sec6b_generic_cyclotomic (n := n) v
  let f := Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (ψ.restrictScalars (𝓞 ℚ))
  let φ := e.toAlgHom.comp (f.comp e.symm.toAlgHom)
  have hc (x : A) : e (1 ⊗ₜ ψ x) = φ (e (1 ⊗ₜ x)) := by
    simp only [φ, f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.restrictScalars_apply]
  have hz : φ (AdjoinRoot.root (cyclotomic n ℚ)) =
      AdjoinRoot.root (cyclotomic n ℚ) ^ v.asIdeal.absNorm := by
    rw [← he, ← hc, hψ, ← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  refine ⟨φ, fun P ↦ ?_, A, inferInstance, inferInstance, inferInstance, inferInstance,
    (cyclotomic.monic n B).finite_adjoinRoot, het, ψ, e, hc, sec6b_cyclotomic_reduction v ψ hψ⟩
  apply label.symm.injective
  rw [Equiv.symm_apply_apply]
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.comp_apply, hz, map_pow, h]

end Sec6bCyclotomicModel

section Sec6bCyclotomicPoints

open Polynomial

variable {n : ℕ} [NeZero n]
local notation "Cyc" => AdjoinRoot (cyclotomic n ℚ)
local notation "z₀" => AdjoinRoot.root (cyclotomic n ℚ)
local notation "Ω₀" => AlgebraicClosure ℚ

private theorem sec6b_root_iff (ζ : Ω₀) :
    aeval ζ (cyclotomic n ℚ) = 0 ↔ IsPrimitiveRoot ζ n := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact isRoot_cyclotomic_iff_charZero (NeZero.pos n)

private theorem sec6b_primitive (P : Cyc →ₐ[ℚ] Ω₀) : IsPrimitiveRoot (P z₀) n :=
  (sec6b_root_iff _).mp (AdjoinRoot.aeval_algHom_eq_zero _ P)

private theorem sec6b_points_equiv {ζ : Ω₀} (hζ : IsPrimitiveRoot ζ n) :
    ∃ e : (ZMod n)ˣ ≃ (Cyc →ₐ[ℚ] Ω₀), ∀ u, e u z₀ = ζ ^ u.val.val := by
  have hp (u : (ZMod n)ˣ) : IsPrimitiveRoot (ζ ^ u.val.val) n := by
    apply hζ.pow_of_coprime
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  let f (u : (ZMod n)ˣ) := (AdjoinRoot.algHomEquiv Ω₀ (cyclotomic n ℚ)).symm
    ⟨ζ ^ u.val.val, (sec6b_root_iff _).mpr (hp u)⟩
  have hf (u : (ZMod n)ˣ) : f u z₀ = ζ ^ u.val.val :=
    AdjoinRoot.algHomEquiv_symm_apply_root _
  have hb : Function.Bijective f := by
    constructor
    · intro u w h
      apply Units.ext
      apply ZMod.val_injective n
      apply hζ.pow_inj u.val.val_lt w.val.val_lt
      rw [← hf, ← hf, h]
    · intro P
      obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one (sec6b_primitive P).pow_eq_one
      have hu : IsUnit (i : ZMod n) := by
        rw [ZMod.isUnit_iff_coprime, ← hζ.pow_iff_coprime (NeZero.pos n), he]
        exact sec6b_primitive P
      refine ⟨hu.unit, AdjoinRoot.algHom_ext ?_⟩
      rw [hf, hu.unit_spec, ZMod.val_natCast_of_lt hi, he]
  exact ⟨Equiv.ofBijective f hb, hf⟩

private theorem sec6b_cyclotomic_field {ζ : Ω₀} (hζ : IsPrimitiveRoot ζ n) :
    allPointField ℚ Cyc Ω₀ = IntermediateField.adjoin ℚ {ζ} := by
  apply le_antisymm
  · rw [sec6b_allPointField_eq_adjoin]
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    obtain ⟨P, x, rfl⟩ := Set.mem_iUnion.mp hy
    obtain ⟨i, _, he⟩ := hζ.eq_pow_of_pow_eq_one (sec6b_primitive P).pow_eq_one
    have hm : P z₀ ∈ IntermediateField.adjoin ℚ {ζ} :=
      he ▸ pow_mem (IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)) i
    induction x using AdjoinRoot.induction_on with
    | _ p =>
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      exact (Algebra.adjoin_le (S := (IntermediateField.adjoin ℚ {ζ}).toSubalgebra)
        (Set.singleton_subset_iff.mpr hm)) (aeval_mem_adjoin_singleton ℚ (P z₀))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    let P := (AdjoinRoot.algHomEquiv Ω₀ (cyclotomic n ℚ)).symm
      ⟨ζ, (sec6b_root_iff _).mpr hζ⟩
    have he : P z₀ = ζ := AdjoinRoot.algHomEquiv_symm_apply_root _
    exact he ▸ sec6b_mem_allPointField P z₀

end Sec6bCyclotomicPoints

section Sec6bCyclotomicLabels

private theorem sec6b_signedUnitHom_neg_one {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    signedUnitHom I S (-1) = (-1, fun _ ↦ -1) := by
  apply Prod.ext
  · apply Units.ext
    exact (map_neg (Ideal.Quotient.mk I.val) 1).trans (congrArg Neg.neg (map_one _))
  · funext τ
    apply Units.ext
    have h : InfinitePlace.embedding_of_isReal τ.val.property (algebraMap (𝓞 F) F (-1)) < 0 := by
      rw [map_neg, map_one, map_neg, map_one]
      exact neg_one_lt_zero
    exact sign_neg h

private theorem sec6b_rat_unit_eq_one_or_neg_one (u : (𝓞 ℚ)ˣ) : u = 1 ∨ u = -1 := by
  let e := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (e u) with h | h
  · exact Or.inl (e.injective (h.trans (map_one e).symm))
  · have he : e (-1) = -1 := Units.ext Rat.ringOfIntegersEquiv.map_neg_one
    exact Or.inr (e.injective (h.trans he.symm))

private theorem sec6b_signTypeUnit_cases (u : SignTypeˣ) : u = 1 ∨ u = -1 := by
  rcases h : (u : SignType) with _ | _ | _
  · exact absurd h u.ne_zero
  · exact Or.inr (Units.ext h)
  · exact Or.inl (Units.ext h)

private theorem sec6b_ratLaw {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)
    (hgroup : groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1) :
    M.law.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  have hT : MvPowerSeries.map (algebraMap (𝓞 ℚ) ℚ)
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 :
        MvPowerSeries (Fin 2) (𝓞 ℚ)) =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    simp only [map_add, map_sub, map_mul, MvPowerSeries.map_X]
  ext m
  have h := congrArg (MvPowerSeries.coeff m) (M.law_map.trans (hgroup.trans hT.symm))
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at h
  exact h

private theorem sec6b_ratAct_natCast {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)
    (hlaw : M.law.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1) (n : ℕ) :
    (M.action.act ((n + 1 : ℕ) : 𝓞 ℚ)).toPowerSeries = 1 - (1 - PowerSeries.X) ^ (n + 1) := by
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries]
    ring
  | succ n ih =>
    have hcast : ((n + 1 + 1 : ℕ) : 𝓞 ℚ) = ((n + 1 : ℕ) : 𝓞 ℚ) + 1 := by push_cast; ring
    have hA : PowerSeries.HasSubst (M.action.act ((n + 1 : ℕ) : 𝓞 ℚ)).toPowerSeries :=
      .of_constantCoeff_zero' (M.action.act _).zero_constantCoeff
    have hf := MvPowerSeries.hasSubst_finTwo hA PowerSeries.HasSubst.X'
    rw [hcast, M.action.act_add, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries, hlaw]
    rw [MvPowerSeries.subst_sub hf, MvPowerSeries.subst_add hf, MvPowerSeries.subst_mul hf,
      MvPowerSeries.subst_X hf, MvPowerSeries.subst_X hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ih]
    ring

local notation "Sℚ" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})

/-- Every signed residue class over ℚ has exactly one representative with positive sign. -/
private theorem sec6b_positive_bijective (I : (Ideal (𝓞 ℚ))⁰) :
    Function.Bijective (fun u : (𝓞 ℚ ⧸ I.val)ˣ ↦
      (QuotientGroup.mk (u, 1) : SignedResidueClass I Sℚ)) := by
  let τ : Sℚ := ⟨⟨Rat.infinitePlace, IsTotallyReal.isReal _⟩, Set.mem_univ _⟩
  have hn := sec6b_signedUnitHom_neg_one I Sℚ
  constructor
  · intro u w h
    obtain ⟨e, he⟩ := (signedResidueClass_eq_iff I Sℚ (u, 1) (w, 1)).mp h
    rcases sec6b_rat_unit_eq_one_or_neg_one e with rfl | rfl
    · rw [map_one, one_mul] at he
      exact congrArg Prod.fst he
    · have he' := congrArg (fun z ↦ z.2 τ) he
      exact ((by decide : (-1 : SignTypeˣ) ≠ 1)
        (by simpa only [hn, Prod.snd_mul, mul_one, Pi.one_apply] using he')).elim
  · intro x
    obtain ⟨⟨u, s⟩, rfl⟩ := QuotientGroup.mk_surjective x
    rcases sec6b_signTypeUnit_cases (s τ) with h | h
    · have hs : s = 1 := funext fun t ↦ (congrArg s (Subsingleton.elim t τ)).trans h
      exact ⟨u, by rw [hs]⟩
    · refine ⟨-u, (signedResidueClass_eq_iff I Sℚ (-u, 1) (u, s)).mpr ⟨-1, ?_⟩⟩
      rw [hn, Prod.mk_mul_mk, mul_one, neg_mul_neg, one_mul]
      exact congrArg (Prod.mk u) (funext fun t ↦
        h.symm.trans (congrArg s (Subsingleton.elim τ t)))

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)
  {I : (Ideal (𝓞 ℚ))⁰} (places : DivisionPlaces ℚ I Sℚ)

local notation "U" => (𝓞 ℚ ⧸ I.val)ˣ

private theorem sec6b_orbit_equiv :
    ∃ e : U ≃ DivisionOrbit M places, ∀ (u w : U), e (u * w) =
      residueOrbitAction M places (QuotientGroup.mk (u, 1)) (e w) := by
  obtain ⟨T, -⟩ := DivisionOrbit.component_surjective M places 1
  let f := fun κ : SignedResidueClass I Sℚ ↦ residueOrbitAction M places κ T
  have hb : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨_, _, hu⟩ := residueOrbitAction_torsor M places T (f b) (Subsingleton.elim _ _)
      exact (hu a hab).trans (hu b rfl).symm
    · intro V
      obtain ⟨a, ha, -⟩ := residueOrbitAction_torsor M places T V (Subsingleton.elim _ _)
      exact ⟨a, ha⟩
  refine ⟨(Equiv.ofBijective _ (sec6b_positive_bijective I)).trans
    (Equiv.ofBijective f hb), fun u w ↦ ?_⟩
  have he : (QuotientGroup.mk (u * w, 1) : SignedResidueClass I Sℚ) =
      QuotientGroup.mk (u, 1) * QuotientGroup.mk (w, 1) := by
    rw [← QuotientGroup.mk_mul, Prod.mk_mul_mk, one_mul]
  exact (congrArg f he).trans
    (DFunLike.congr_fun (map_mul (residueOrbitAction M places) _ _) T)

private theorem sec6b_rat_action (a : (Ideal (𝓞 ℚ))⁰) (ha : IsCoprime a.val I.val) :
    ∃ u : U, u.val = (a.val.absNorm : 𝓞 ℚ ⧸ I.val) ∧
      orbitIdealMap M places a ha =
        ⇑(residueOrbitAction M places (QuotientGroup.mk (u, 1))) := by
  have hspan := (Rat.RingOfIntegers.ideal_span_absNorm_eq_self a.val).symm
  have h0 : ((a.val.absNorm : 𝓞 ℚ) : ℚ) ≠ 0 := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast]
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors a)
  have hu := sec6b_isUnit_of_isCoprime_span (hspan ▸ ha : IsCoprime
    (Ideal.span {(a.val.absNorm : 𝓞 ℚ)}) I.val)
  have hs : modulusSigns Sℚ (Units.mk0 _ h0) = 1 := by
    funext τ
    apply Units.ext
    have hpos : 0 < InfinitePlace.embedding_of_isReal τ.val.property
        (algebraMap (𝓞 ℚ) ℚ (a.val.absNorm : 𝓞 ℚ)) := by
      rw [map_natCast, map_natCast]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors a))
    exact sign_pos hpos
  refine ⟨hu.unit, hu.unit_spec.trans (map_natCast _ _), ?_⟩
  rw [sec6b_orbitIdealMap_principal M places a ha _ hspan h0 hu, hs]

/-- Use the same unit modulo n to index a primitive root and the translate of a fixed
orbit. Multiplication of indices then corresponds to exponentiation of roots. -/
private theorem sec6b_cyclotomic_label {n : ℕ} [NeZero n]
    (hI : I.val = Ideal.span {(n : 𝓞 ℚ)}) :
    ∃ label : (AdjoinRoot (Polynomial.cyclotomic n ℚ) →ₐ[ℚ] AlgebraicClosure ℚ) ≃
        DivisionOrbit M places,
      ∀ (a : (Ideal (𝓞 ℚ))⁰) (ha : IsCoprime a.val I.val) P,
        label.symm (orbitIdealMap M places a ha (label P))
          (AdjoinRoot.root (Polynomial.cyclotomic n ℚ)) =
        P (AdjoinRoot.root (Polynomial.cyclotomic n ℚ)) ^ a.val.absNorm := by
  let e : (𝓞 ℚ ⧸ I.val) ≃+* ZMod n :=
    (Ideal.quotientEquiv I.val (Ideal.span {(n : ℤ)}) Rat.ringOfIntegersEquiv
      (by rw [hI, Ideal.map_span, Set.image_singleton, map_natCast])).trans
      (Int.quotientSpanNatEquivZMod n)
  let E := Units.mapEquiv e.toMulEquiv
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n
  obtain ⟨f, hf⟩ := sec6b_points_equiv hζ
  obtain ⟨o, ho⟩ := sec6b_orbit_equiv M places
  let p := E.toEquiv.trans f
  refine ⟨p.symm.trans o, fun a ha P ↦ ?_⟩
  obtain ⟨u, hu, hact⟩ := sec6b_rat_action M places a ha
  obtain ⟨w, rfl⟩ := p.surjective P
  have hp (x : U) : p x (AdjoinRoot.root (Polynomial.cyclotomic n ℚ)) =
      ζ ^ (e x.val).val := hf (E x)
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm_apply, Equiv.symm_apply_apply, hact,
    ← ho]
  rw [hp, hp, Units.val_mul, map_mul, hu, map_natCast, ← pow_mul]
  have he : (a.val.absNorm : ZMod n) * e w.val =
      (((e w.val).val * a.val.absNorm : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  rw [he, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one]

end Sec6bCyclotomicLabels

/-- Paper: Complete Example III.2.4.2.3, p. 265. Over ℚ with positive prime generators π_(p) = p, in the
parameter z = 1 − T the isogeny Φ_(a) is z ↦ z^a. For n ≥ 2, I = (n) and the real place,
the scheme Z of primitive n-th roots of unity (the spectrum of ℚ[X]/(Φ_n)) carries an
identification Z(ℚ̄) = 𝒯 under which (a) acts by ζ ↦ ζ^a, and the reduction hypothesis of
Proposition 6.9 holds at every p ∤ n via z ↦ z^p. Its point field is ℚ(ζ_n). -/
theorem cyclotomicFrobeniusExample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c),
      (∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) ∧
      (∀ a : (Ideal (𝓞 ℚ))⁰,
        (M.idealHom a).toPowerSeries = 1 - (1 - PowerSeries.X) ^ Ideal.absNorm a.val) ∧
      ∀ (I : (Ideal (𝓞 ℚ))⁰), I.val = Ideal.span {(n : 𝓞 ℚ)} →
        ∀ places : DivisionPlaces ℚ I Set.univ,
          let Z := Polynomial ℚ ⧸ Ideal.span {Polynomial.cyclotomic n ℚ}
          let z : Z := Ideal.Quotient.mk _ Polynomial.X
          ∃ R : IndependentRealization M places Z (AlgebraicClosure ℚ),
            (∀ v, v ∈ R.bad ↔ v.asIdeal ∣ I.val) ∧
            (∀ (a : (Ideal (𝓞 ℚ))⁰) (ha : IsCoprime a.val I.val)
              (P : Z →ₐ[ℚ] AlgebraicClosure ℚ),
              R.label.symm (orbitIdealMap M places a ha (R.label P)) z =
                P z ^ Ideal.absNorm a.val) ∧
            ∀ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ n →
              allPointField ℚ Z (AlgebraicClosure ℚ) = IntermediateField.adjoin ℚ {ζ} := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g, c, hc, _, hπ, _, _, hgroup⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  refine ⟨g, c, M, hc, fun a ↦ ?_, fun I hI places ↦ ?_⟩
  · have ha : idealPrincipalizer c a = algebraMap (𝓞 ℚ) (𝓞 ℚ) (a.val.absNorm : 𝓞 ℚ) := by
      rw [hπ, map_natCast]
    rw [sec6b_idealHom_principal M a _ (Subsingleton.elim _ _) ha]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors a)
    rw [hm]
    exact sec6b_ratAct_natCast M (sec6b_ratLaw M hgroup) m
  · obtain ⟨label, hlabel⟩ := sec6b_cyclotomic_label M places hI
    have hfin : {v : HeightOneSpectrum (𝓞 ℚ) | v.asIdeal ∣ I.val}.Finite :=
      Ideal.finite_factors (nonZeroDivisors.ne_zero I.property)
    let R : IndependentRealization M places (AdjoinRoot (Polynomial.cyclotomic n ℚ))
        (AlgebraicClosure ℚ) :=
      { label := label
        bad := hfin.toFinset
        level_bad := fun v hv ↦ hfin.mem_toFinset.mpr hv
        good := fun v hv ↦ sec6b_cyclotomic_good v hI label
          (fun h ↦ hv (hfin.mem_toFinset.mpr h)) (hlabel (primeIdeal v) _) }
    exact ⟨R, fun v ↦ hfin.mem_toFinset, hlabel, fun _ hζ ↦ sec6b_cyclotomic_field hζ⟩

end RationalExamples

end Masullo.ADIII
