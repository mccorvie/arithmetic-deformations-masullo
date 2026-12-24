module

public import Masullo.PartI.Chapter1.Envelopes.FractionAlgebras
public import Masullo.PartI.Chapter1.Envelopes.IntegralSpecialFibre
public import Masullo.PartI.Chapter1.Completion.FactorialCompletionLimit
public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
import Masullo.PartI.Chapter1.Completion.FactorialCompletionSpecial

/-! # Comparison of `(p, h)`-adic completions for `E_p → E_p^f → B^f`

Complete Proposition I.3.3.1.1, p. 89.

Transports the `(p, h)`-adic completion comparisons, integral augmentation, and comparison with
`𝒟_ℋ(P, J)` from the presentation coproduct `Setup.B` to the actual fractional tensor product
`Ambient.Bf` and its single-prime factors `Ambient.Ef`.
-/

public section
noncomputable section

namespace Masullo.ADII

open CategoryTheory CategoryTheory.Limits TauCeti

local notation "S" => Polynomial ℤ

universe u v

variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]

section PrimeBfHelpers

private theorem ideal_sup_pow_le_iSup_bf {A : Type*} [CommRing A] (I J : Ideal A) (k : ℕ) :
    (I ⊔ J) ^ k ≤ ⨆ i ∈ Finset.range (k + 1), I ^ i ⊓ J ^ (k - i) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine le_iSup₂_of_le 0 (Finset.mem_range.mpr Nat.zero_lt_one) ?_
    simp only [Nat.sub_zero, pow_zero]
    exact le_inf le_rfl le_rfl
  | succ k ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun i => ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Ideal.mul_sup]
    refine sup_le ?_ ?_
    · refine le_iSup₂_of_le (i + 1) (Finset.mem_range.mpr (by omega)) ?_
      rw [Nat.succ_sub_succ]
      refine le_inf ?_ ?_
      · rw [pow_succ]
        exact Ideal.mul_mono_left inf_le_left
      · exact Ideal.mul_le_left.trans inf_le_right
    · refine le_iSup₂_of_le i (Finset.mem_range.mpr (by omega)) ?_
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub]
      refine le_inf ?_ ?_
      · exact Ideal.mul_le_left.trans inf_le_left
      · rw [pow_succ]
        exact Ideal.mul_mono_left inf_le_right

private theorem primeIdeal_pow_two_mul_le_bf (p : Nat.Primes) (A : CommAlgCat.{u} P) (n : ℕ) :
    primeIdeal p A ^ (2 * n) ≤ level (parameter A) n ⊔ level (p.val : A) n := by
  have hpi : primeIdeal p A = Ideal.span {parameter A} ⊔ Ideal.span {(p.val : A)} := by
    rw [primeIdeal, Set.pair_comm, Ideal.span_insert]
  rw [hpi]
  refine (ideal_sup_pow_le_iSup_bf _ _ (2 * n)).trans ?_
  refine iSup_le fun i => iSup_le fun hi => ?_
  by_cases hin : n ≤ i
  · exact inf_le_left.trans ((Ideal.pow_le_pow_right hin).trans le_sup_left)
  · have hni : n ≤ 2 * n - i := by omega
    exact inf_le_right.trans ((Ideal.pow_le_pow_right hni).trans le_sup_right)

private theorem prime_pow_sup_le_primeIdeal_pow_bf (p : Nat.Primes) (A : CommAlgCat.{u} P) (n : ℕ) :
    level (parameter A) n ⊔ level (p.val : A) n ≤ primeIdeal p A ^ n := by
  refine sup_le ?_ ?_
  · exact Ideal.pow_right_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))) n
  · exact Ideal.pow_right_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span (Set.mem_insert _ _)))) n

private theorem prime_pow_comap_le_bf (p : Nat.Primes) {A A' : CommAlgCat.{u} P}
    (f : A →ₐ[P] A') (a k : ℕ) :
    level (parameter A) a ⊔ level (p.val : A) k ≤
      (level (parameter A') a ⊔ level (p.val : A') k).comap f.toRingHom := by
  refine sup_le ?_ ?_
  · change Ideal.span {parameter A} ^ a ≤ _
    rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
    change f (parameter A ^ a) ∈ level (parameter A') a ⊔ level (p.val : A') k
    rw [map_pow, show f (parameter A) = parameter A' from f.commutes (algebraMap S P h)]
    exact Ideal.mem_sup_left (by
      change parameter A' ^ a ∈ Ideal.span {parameter A'} ^ a
      rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
  · change Ideal.span {(p.val : A)} ^ k ≤ _
    rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
    change f ((p.val : A) ^ k) ∈ level (parameter A') a ⊔ level (p.val : A') k
    rw [map_pow, map_natCast]
    exact Ideal.mem_sup_right (by
      change (p.val : A') ^ k ∈ Ideal.span {(p.val : A')} ^ k
      rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)

private theorem adicCompletion_map_bijective_of_prime_pow_bf (p : Nat.Primes)
    {A A' : CommAlgCat.{u} P} (f : A →ₐ[P] A')
    (hbij : ∀ n : ℕ+,
      Function.Bijective (Ideal.quotientMap
        (level (parameter A') n.val ⊔ level (p.val : A') n.val) f.toRingHom
        (prime_pow_comap_le_bf p f n.val n.val))) :
    Function.Bijective (primeCompletionMap p f) := by
  let M := primeIdeal p A
  let M' := primeIdeal p A'
  have hmem_of_map : ∀ (n : ℕ+) (a : A),
      f a ∈ level (parameter A') n.val ⊔ level (p.val : A') n.val →
        a ∈ level (parameter A) n.val ⊔ level (p.val : A) n.val := by
    intro n a ha
    have hz : Ideal.quotientMap (level (parameter A') n.val ⊔ level (p.val : A') n.val)
        f.toRingHom (prime_pow_comap_le_bf p f n.val n.val)
        (Ideal.Quotient.mk _ a) = 0 := by
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((hbij n).1 (hz.trans (map_zero _).symm))
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    have hfM : M ≤ M'.comap f := by
      dsimp only [M, M', primeIdeal]
      rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · change f (p.val : A) ∈ primeIdeal p A'
        rw [map_natCast]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · change f (parameter A) ∈ primeIdeal p A'
        rw [show f (parameter A) = parameter A' from f.commutes (algebraMap S P h)]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    let z : AdicCompletion M A := x - y
    have hsub : AdicCompletion.mapₐ f hfM z = 0 := by
      change primeCompletionMap p f (x - y) = 0
      rw [map_sub, hxy, sub_self]
    change z = 0
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero]
    cases n with
    | zero =>
      have htop : M ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ M 0 z)
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem, htop]
      exact Submodule.mem_top
    | succ m =>
      let n' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ M (2 * n'.val) z)
      have hfa : Ideal.Quotient.mk (M' ^ (2 * n'.val)) (f a) = 0 := by
        have he := congrArg (AdicCompletion.evalₐ M' (2 * n'.val)) hsub
        rw [map_zero, AdicCompletion.evalₐ_mapₐ, ← ha, Ideal.quotientMap_mk] at he
        exact he
      have hfa_mem : f a ∈ level (parameter A') n'.val ⊔ level (p.val : A') n'.val :=
        primeIdeal_pow_two_mul_le_bf p A' n'.val (Ideal.Quotient.eq_zero_iff_mem.mp hfa)
      have ha_mem : a ∈ M ^ n'.val :=
        prime_pow_sup_le_primeIdeal_pow_bf p A n'.val (hmem_of_map n' a hfa_mem)
      have hfac := AdicCompletion.factor_evalₐTC (I := M) (m := n'.val) (n := 2 * n'.val)
        (by omega) z
      change AdicCompletion.evalₐ M n'.val z = 0
      rw [← hfac, ← ha]
      change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (Ideal.Quotient.mk _ a) = 0
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha_mem
  · intro y
    have hlift : ∀ n : ℕ, ∃ a : A, ∃ b : A',
        AdicCompletion.evalₐ M' (2 * (n + 1)) y = Ideal.Quotient.mk (M' ^ (2 * (n + 1))) b ∧
        f a - b ∈ M' ^ (2 * (n + 1)) := by
      intro n
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ M' (2 * (n + 1)) y)
      let k : ℕ+ := ⟨2 * (n + 1), by omega⟩
      obtain ⟨z, hz⟩ := (hbij k).2 (Ideal.Quotient.mk _ b)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hz
      exact ⟨a, b, hb.symm, prime_pow_sup_le_primeIdeal_pow_bf p A' k.val hz⟩
    choose a b hb hab using hlift
    have hcauchy : ∀ n : ℕ, a n ≡ a (n + 1) [SMOD (M ^ n • ⊤ : Submodule A A)] := by
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      let k : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hbb : b n - b (n + 1) ∈ M' ^ (2 * (n + 1)) := by
        have hfac := AdicCompletion.factor_evalₐTC (I := M') (m := 2 * (n + 1))
          (n := 2 * (n + 2)) (by omega) y
        rw [hb n, hb (n + 1)] at hfac
        change Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))
          (Ideal.Quotient.mk _ (b (n + 1))) = Ideal.Quotient.mk _ (b n) at hfac
        rw [Ideal.Quotient.factor_mk] at hfac
        exact Ideal.Quotient.eq.mp hfac.symm
      have hab' : f (a (n + 1)) - b (n + 1) ∈ M' ^ (2 * (n + 1)) :=
        Ideal.pow_le_pow_right (by omega) (hab (n + 1))
      have hdiff : f (a n - a (n + 1)) ∈ M' ^ (2 * (n + 1)) := by
        have heq : f (a n - a (n + 1)) =
            (f (a n) - b n) + (b n - b (n + 1)) - (f (a (n + 1)) - b (n + 1)) := by
          rw [map_sub]; ring
        rw [heq]
        exact (M' ^ (2 * (n + 1))).sub_mem ((M' ^ (2 * (n + 1))).add_mem (hab n) hbb) hab'
      have ha_mem := hmem_of_map k (a n - a (n + 1)) (primeIdeal_pow_two_mul_le_bf p A' k.val hdiff)
      exact Ideal.pow_le_pow_right (Nat.le_succ n)
        (prime_pow_sup_le_primeIdeal_pow_bf p A k.val ha_mem)
    let cs : AdicCompletion.AdicCauchySequence M A :=
      AdicCompletion.AdicCauchySequence.mk M A a hcauchy
    refine ⟨AdicCompletion.mk M A cs, AdicCompletion.ext_evalₐ fun n => ?_⟩
    change AdicCompletion.evalₐ M' n (AdicCompletion.mapₐ f _ (AdicCompletion.mk M A cs)) =
      AdicCompletion.evalₐ M' n y
    rw [AdicCompletion.evalₐ_mapₐ, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
    have hfac := AdicCompletion.factor_evalₐTC (I := M') (m := n) (n := 2 * (n + 1)) (by omega) y
    rw [← hfac, hb n]
    change Ideal.Quotient.mk (M' ^ n) (f (a n)) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (Ideal.Quotient.mk _ (b n))
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact Ideal.pow_le_pow_right (by omega) (hab n)

private theorem prime_pow_bijective_of_trunc (p : Nat.Primes)
    {A A' : CommAlgCat.{u} P} (f : A →ₐ[P] A') (n : ℕ+)
    (ht : Function.Bijective (truncMap f n.val)) :
    Function.Bijective (Ideal.quotientMap
      (level (parameter A') n.val ⊔ level (p.val : A') n.val) f.toRingHom
      (prime_pow_comap_le_bf p f n.val n.val)) := by
  let QA := A ⧸ level (parameter A) n.val
  let QA' := A' ⧸ level (parameter A') n.val
  let eT : QA ≃+* QA' := RingEquiv.ofBijective (truncMap f n.val).toRingHom ht
  let JA : Ideal QA := Ideal.span {(p.val : QA) ^ n.val}
  let JA' : Ideal QA' := Ideal.span {(p.val : QA') ^ n.val}
  have heJ : JA' = JA.map eT.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  let eQ : (QA ⧸ JA) ≃+* (QA' ⧸ JA') := Ideal.quotientEquiv JA JA' eT heJ
  have hmapA : (level (p.val : A) n.val).map (Ideal.Quotient.mk (level (parameter A) n.val)) = JA := by
    change (Ideal.span {(p.val : A)} ^ n.val).map _ = JA
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have hmapA' : (level (p.val : A') n.val).map (Ideal.Quotient.mk (level (parameter A') n.val)) = JA' := by
    change (Ideal.span {(p.val : A')} ^ n.val).map _ = JA'
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  let qA : (A ⧸ (level (parameter A) n.val ⊔ level (p.val : A) n.val)) ≃+* (QA ⧸ JA) :=
    (DoubleQuot.quotQuotEquivQuotSup (level (parameter A) n.val) (level (p.val : A) n.val)).symm.trans
      (Ideal.quotEquivOfEq hmapA)
  let qA' : (A' ⧸ (level (parameter A') n.val ⊔ level (p.val : A') n.val)) ≃+* (QA' ⧸ JA') :=
    (DoubleQuot.quotQuotEquivQuotSup (level (parameter A') n.val) (level (p.val : A') n.val)).symm.trans
      (Ideal.quotEquivOfEq hmapA')
  let eFull := qA.trans (eQ.trans qA'.symm)
  suffices h : Ideal.quotientMap
      (level (parameter A') n.val ⊔ level (p.val : A') n.val) f.toRingHom
      (prime_pow_comap_le_bf p f n.val n.val) = eFull.toRingHom by
    rw [h]
    exact eFull.bijective
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  apply qA'.injective
  have h1 : qA' (Ideal.Quotient.mk (level (parameter A') n.val ⊔ level (p.val : A') n.val) (f x)) =
      Ideal.Quotient.mk JA' (Ideal.Quotient.mk (level (parameter A') n.val) (f x)) := rfl
  have h2 : qA' (eFull (Ideal.Quotient.mk (level (parameter A) n.val ⊔ level (p.val : A) n.val) x)) =
      eQ (Ideal.Quotient.mk JA (Ideal.Quotient.mk (level (parameter A) n.val) x)) := by
    change qA' (qA'.symm (eQ (qA (Ideal.Quotient.mk _ x)))) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  change qA' (Ideal.Quotient.mk _ (f x)) = qA' (eFull (Ideal.Quotient.mk _ x))
  rw [h1, h2]
  exact (Ideal.quotientEquiv_mk JA JA' eT heJ (Ideal.Quotient.mk (level (parameter A) n.val) x)).symm

private theorem factorComparison_isDelta_and_surj (V : Setup P R) (p : Nat.Primes) :
    Function.Surjective (V.exists_factorComparison p).exists.choose := by
  let L := V.toAmbient
  let J := V.toPresentation.J
  let A := L.Ef J p
  let _ := L.deltaRing p
  let _ := L.localizationDelta p
  have hx (s : V.indices) : V.x s ∈ J := by
    rw [show J = Ideal.span (Set.range V.x) from V.generates.symm]
    exact Ideal.subset_span ⟨s, rfl⟩
  let u (s : V.indices) : A := L.fractionGenerator J p (V.x s) (hx s) 0
  have hc : DeltaRing.IsDeltaMap p.val (algebraMap P A) :=
    (L.localizationCoeff_isDeltaMap p).codRestrict A.toSubring
      (L.delta_mem_Ef J p) (fun x => A.algebraMap_mem x)
  have hqmul (s : V.indices) :
      algebraMap P A (algebraMap S P (qInt p.val)) * u s =
        algebraMap P A (L.lambda.adams p.val (V.x s)) := by
    apply Subtype.ext
    change algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val)) *
        L.fraction p (V.x s) =
      algebraMap P (Localization (L.denoms p)) (L.lambda.adams p.val (V.x s))
    have hd : algebraMap S P (qInt p.val) ∈ L.denoms p :=
      (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)
    change algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val)) *
        (Localization.mk (L.lambda.adams p.val (V.x s)) ⟨algebraMap S P (qInt p.val), hd⟩) = _
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
      ← Localization.mk_one_eq_algebraMap]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
    simp only [OneMemClass.coe_one, one_mul]
  obtain ⟨f, ⟨hf, hfu⟩, _⟩ := V.existsUnique_deltaLift p A hc u hqmul
  have hinc : DeltaRing.IsDeltaMap p.val A.val.toRingHom :=
    DeltaRing.isDeltaMap_subtype_subring A.toSubring (L.delta_mem_Ef J p)
  have hfg : DeltaRing.IsDeltaMap p.val (A.val.comp f).toRingHom := hinc.comp hf
  have hiter : ∀ (s : V.indices) (j : ℕ),
      (f ((DeltaRing.delta p.val)^[j] (V.generator p s))).val = L.fractionIterate p (V.x s) j := by
    intro s j
    induction j with
    | zero => exact congrArg Subtype.val (hfu s)
    | succ j ih =>
      change (A.val.comp f) ((DeltaRing.delta p.val)^[j + 1] (V.generator p s)) =
        (DeltaRing.delta p.val)^[j + 1] (L.fraction p (V.x s))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hfg.map_delta _).trans (congrArg (DeltaRing.delta p.val) ih)
  have heq : f = (V.exists_factorComparison p).exists.choose :=
    (V.exists_factorComparison p).unique hiter (V.exists_factorComparison p).exists.choose_spec
  rw [← heq]
  let g := A.val.comp f
  have hmem_frac : ∀ x ∈ J, L.fraction p x ∈ g.range := by
    intro x hxJ
    have hx' : x ∈ Ideal.span (Set.range V.x) := V.generates.symm ▸ hxJ
    have hd : algebraMap S P (qInt p.val) ∈ L.denoms p :=
      (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)
    have hreg : IsLeftRegular (algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val))) :=
      (IsLocalization.map_units (Localization (L.denoms p)) ⟨_, hd⟩).isRegular.left
    have hmul_fr : ∀ y : P,
        algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val)) * L.fraction p y =
          algebraMap P (Localization (L.denoms p)) (L.lambda.adams p.val y) := by
      intro y
      change algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val)) *
          (Localization.mk (L.lambda.adams p.val y) ⟨algebraMap S P (qInt p.val), hd⟩) = _
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
        ← Localization.mk_one_eq_algebraMap]
      refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
      simp only [OneMemClass.coe_one, one_mul]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨s, rfl⟩
      exact ⟨V.generator p s, congrArg Subtype.val (hfu s)⟩
    · have hz : L.fraction p 0 = 0 := hreg (by
        change _ * L.fraction p 0 = _ * 0
        rw [hmul_fr, map_zero, map_zero, mul_zero])
      rw [hz]
      exact g.range.zero_mem
    · intro x y _ _ hx' hy'
      have hadd : L.fraction p (x + y) = L.fraction p x + L.fraction p y := hreg (by
        change _ * L.fraction p (x + y) = _ * (L.fraction p x + L.fraction p y)
        rw [mul_add, hmul_fr, hmul_fr, hmul_fr, map_add, map_add])
      rw [hadd]
      exact g.range.add_mem hx' hy'
    · intro a x _ hx'
      have hmul_adams : L.lambda.adams p.val (a * x) = L.lambda.adams p.val a * L.lambda.adams p.val x := by
        have h1 := map_mul (L.special.adamsRingHom p.property.ne_zero) a x
        simpa only [L.special.coe_adamsRingHom p.property.ne_zero] using h1
      have hsmul : L.fraction p (a • x) =
          algebraMap P _ (L.lambda.adams p.val a) * L.fraction p x := hreg (by
        change _ * L.fraction p (a • x) =
          _ * (algebraMap P _ (L.lambda.adams p.val a) * L.fraction p x)
        rw [hmul_fr, smul_eq_mul, hmul_adams, map_mul,
          ← mul_assoc, mul_comm (algebraMap P _ (algebraMap S P (qInt p.val))), mul_assoc, hmul_fr])
      rw [hsmul]
      exact g.range.mul_mem (g.range.algebraMap_mem _) hx'
  have hle : A ≤ g.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨x, hxJ, j, rfl⟩
    induction j with
    | zero => exact hmem_frac x hxJ
    | succ j ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨DeltaRing.delta p.val y, ?_⟩
      exact (hfg.map_delta y).trans
        ((congrArg (DeltaRing.delta p.val) hy).trans (Function.iterate_succ_apply' _ _ _).symm)
  intro x
  obtain ⟨y, hy⟩ := hle x.property
  exact ⟨y, Subtype.ext hy⟩

private theorem fractionComparison_surjective_bf (V : Setup P R) :
    Function.Surjective V.fractionComparison := by
  let Bf := V.toAmbient.Bf V.toPresentation.J
  let F (p : Nat.Primes) := CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p)
  let A := V.fractionComparison.range
  have hmem (p : Nat.Primes) (x : F p) : (Sigma.ι F p).hom x ∈ A := by
    obtain ⟨y, hy⟩ := factorComparison_isDelta_and_surj V p x
    let G (l : Nat.Primes) := CommAlgCat.of P (V.E l)
    refine ⟨(Sigma.ι G p).hom y, ?_⟩
    have he := congrArg (fun f : G p ⟶ Bf => f.hom y)
      (Sigma.ι_comp_desc (f := G) (fun l => CommAlgCat.ofHom
        ((V.toAmbient.includeFraction V.toPresentation.J l).comp
          (V.exists_factorComparison l).exists.choose)) p)
    exact he.trans (congrArg (Sigma.ι F p).hom hy)
  let ι (p : Nat.Primes) : F p ⟶ CommAlgCat.of P A :=
    CommAlgCat.ofHom ((Sigma.ι F p).hom.codRestrict A (hmem p))
  let i : CommAlgCat.of P A ⟶ Bf := CommAlgCat.ofHom A.val
  have he : Sigma.desc ι ≫ i = 𝟙 Bf := by
    apply Sigma.hom_ext
    intro p
    rw [← CategoryTheory.Category.assoc, Sigma.ι_comp_desc]
    exact (show ι p ≫ i = Sigma.ι F p from rfl).trans
      (CategoryTheory.Category.comp_id (Sigma.ι F p)).symm
  intro x
  have hx := congrArg (fun f : Bf ⟶ Bf => f.hom x) he
  change ((Sigma.desc ι).hom x).val = x at hx
  exact hx ▸ ((Sigma.desc ι).hom x).property

private theorem primeCompletionMap_comp_bf (p : Nat.Primes)
    {A B C : CommAlgCat.{u} P} (f : A →ₐ[P] B) (g : B →ₐ[P] C) :
    (primeCompletionMap p g).comp (primeCompletionMap p f) = primeCompletionMap p (g.comp f) := by
  apply AlgHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  have h1 : AdicCompletion.evalₐ (primeIdeal p C) n
      (primeCompletionMap p g (primeCompletionMap p f x)) =
      Ideal.quotientMap (primeIdeal p C ^ n) g.toRingHom _
        (AdicCompletion.evalₐ (primeIdeal p B) n (primeCompletionMap p f x)) :=
    AdicCompletion.evalₐ_mapₐ (f := g) _ n (primeCompletionMap p f x)
  have h2 : AdicCompletion.evalₐ (primeIdeal p B) n (primeCompletionMap p f x) =
      Ideal.quotientMap (primeIdeal p B ^ n) f.toRingHom _
        (AdicCompletion.evalₐ (primeIdeal p A) n x) :=
    AdicCompletion.evalₐ_mapₐ (f := f) _ n x
  have h3 : AdicCompletion.evalₐ (primeIdeal p C) n (primeCompletionMap p (g.comp f) x) =
      Ideal.quotientMap (primeIdeal p C ^ n) (g.comp f).toRingHom _
        (AdicCompletion.evalₐ (primeIdeal p A) n x) :=
    AdicCompletion.evalₐ_mapₐ (f := g.comp f) _ n x
  change AdicCompletion.evalₐ (primeIdeal p C) n
      (primeCompletionMap p g (primeCompletionMap p f x)) =
    AdicCompletion.evalₐ (primeIdeal p C) n (primeCompletionMap p (g.comp f) x)
  rw [h1, h2, h3]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (primeIdeal p A) n x)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

private theorem primeCompletionMap_surjective_of_surjective (p : Nat.Primes)
    {A A' : CommAlgCat.{u} P} (f : A →ₐ[P] A') (hf : Function.Surjective f) :
    Function.Surjective (primeCompletionMap p f) := by
  let M := primeIdeal p A
  let M' := primeIdeal p A'
  have hmap : M.map f.toRingHom = M' := by
    simp only [M, M', primeIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_natCast, parameter, f.commutes]
  have hmap_pow : ∀ n : ℕ, (M ^ n).map f.toRingHom = M' ^ n := fun n => by
    rw [Ideal.map_pow, hmap]
  have hmem_pow : ∀ (n : ℕ) {z : A'}, z ∈ M' ^ n → ∃ d ∈ M ^ n, f d = z := by
    intro n z hz
    have hz' : z ∈ (M ^ n).map f.toRingHom := hmap_pow n ▸ hz
    have hsf : Function.Surjective f.toRingHom := hf
    exact (Ideal.mem_map_iff_of_surjective f.toRingHom hsf).mp hz'
  intro y
  have hb_ex : ∀ n : ℕ, ∃ b : A', AdicCompletion.evalₐ M' n y = Ideal.Quotient.mk (M' ^ n) b := by
    intro n
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ M' n y)
    exact ⟨b, hb.symm⟩
  choose b hb using hb_ex
  have hbb : ∀ n : ℕ, b (n + 1) - b n ∈ M' ^ n := by
    intro n
    have hfac := AdicCompletion.factor_evalₐTC (I := M') (m := n) (n := n + 1) (Nat.le_succ n) y
    rw [hb n, hb (n + 1)] at hfac
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
      (Ideal.Quotient.mk _ (b (n + 1))) = Ideal.Quotient.mk _ (b n) at hfac
    rw [Ideal.Quotient.factor_mk] at hfac
    exact Ideal.Quotient.eq.mp hfac
  have ha0 : ∃ a0 : A, f a0 = b 0 := hf (b 0)
  have hd_ex : ∀ n : ℕ, ∃ d : A, d ∈ M ^ n ∧ f d = b (n + 1) - b n :=
    fun n => hmem_pow n (hbb n)
  choose d hd_mem hd_eq using hd_ex
  let a : ℕ → A := fun n => Nat.rec ha0.choose (fun k acc => acc + d k) n
  have ha_map : ∀ n : ℕ, f (a n) = b n := by
    intro n
    induction n with
    | zero => exact ha0.choose_spec
    | succ k ih =>
      change f (a k + d k) = b (k + 1)
      rw [map_add, ih, hd_eq k]
      ring
  have hcauchy : ∀ n : ℕ, a n ≡ a (n + 1) [SMOD (M ^ n • ⊤ : Submodule A A)] := by
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hsub : a n - a (n + 1) = -d n := by
      change a n - (a n + d n) = -d n
      ring
    rw [hsub]
    exact (M ^ n).neg_mem (hd_mem n)
  let cs : AdicCompletion.AdicCauchySequence M A :=
    AdicCompletion.AdicCauchySequence.mk M A a hcauchy
  refine ⟨AdicCompletion.mk M A cs, AdicCompletion.ext_evalₐ fun n => ?_⟩
  change AdicCompletion.evalₐ M' n (AdicCompletion.mapₐ f _ (AdicCompletion.mk M A cs)) =
    AdicCompletion.evalₐ M' n y
  rw [AdicCompletion.evalₐ_mapₐ, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
  change Ideal.Quotient.mk (M' ^ n) (f (a n)) = AdicCompletion.evalₐ M' n y
  rw [ha_map n, hb n]

end PrimeBfHelpers

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The comparison `Setup.B → Ambient.Bf` from the
presentation coproduct to the actual fractional tensor product induces an isomorphism after
`(p, h)`-adic completion. -/
theorem Setup.primeFraction_bijective (V : Setup P R) (p : Nat.Primes) :
    Function.Bijective (primeCompletionMap p (A := V.B)
      (A' := V.toAmbient.Bf V.toPresentation.J) V.fractionComparison) := by
  refine adicCompletion_map_bijective_of_prime_pow_bf p V.fractionComparison fun n => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero n.ne_zero
  refine prime_pow_bijective_of_trunc p V.fractionComparison n ?_
  rw [hm]
  exact fractional_trunc V m

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The canonical `P`-algebra equivalence between
the `(p, h)`-adic completions of `Setup.B` and the actual fractional tensor product `Ambient.Bf`. -/
@[expose] def Setup.primeFractionEquiv (V : Setup P R) (p : Nat.Primes) :
    primeCompletion p V.B ≃ₐ[P] primeCompletion p (V.toAmbient.Bf V.toPresentation.J) :=
  AlgEquiv.ofBijective _ (V.primeFraction_bijective p)

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. Both arrows in `E_p → E_p^f → B^f` induce
isomorphisms after `(p, h)`-adic completion. -/
theorem Setup.primeFactorToEf_and_includeFraction_bijective (V : Setup P R) (p : Nat.Primes) :
    Function.Bijective (primeCompletionMap p
      (A := CommAlgCat.of P (V.E p))
      (A' := CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p))
      (V.exists_factorComparison p).exists.choose) ∧
    Function.Bijective (primeCompletionMap p
      (A := CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p))
      (A' := V.toAmbient.Bf V.toPresentation.J)
      (V.toAmbient.includeFraction V.toPresentation.J p)) := by
  let E := CommAlgCat.of P (V.E p)
  let Ef := CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p)
  let Bf := V.toAmbient.Bf V.toPresentation.J
  let f : E →ₐ[P] Ef := (V.exists_factorComparison p).exists.choose
  let g : Ef →ₐ[P] Bf := V.toAmbient.includeFraction V.toPresentation.J p
  have hcomp_alg : g.comp f = V.fractionComparison.comp (V.factorToB p) := by
    have h := Sigma.ι_comp_desc (f := fun l : Nat.Primes => CommAlgCat.of P (V.E l))
      (fun l => CommAlgCat.ofHom ((V.toAmbient.includeFraction V.toPresentation.J l).comp
        (V.exists_factorComparison l).exists.choose)) p
    exact (congrArg CommAlgCat.Hom.hom h).symm
  have hcomp_bij : Function.Bijective (primeCompletionMap p (g.comp f)) := by
    rw [hcomp_alg, ← primeCompletionMap_comp_bf]
    exact (V.primeFraction_bijective p).comp (V.primeFactor_bijective p)
  have hcomp' : Function.Bijective ((primeCompletionMap p g) ∘ (primeCompletionMap p f)) := by
    rw [← AlgHom.coe_comp, primeCompletionMap_comp_bf p f g]
    exact hcomp_bij
  have hf_surj : Function.Surjective (primeCompletionMap p f) :=
    primeCompletionMap_surjective_of_surjective p f (factorComparison_isDelta_and_surj V p)
  have hf_bij : Function.Bijective (primeCompletionMap p f) :=
    ⟨Function.Injective.of_comp hcomp'.1, hf_surj⟩
  refine ⟨hf_bij, ?_⟩
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := hf_bij.2 x
    obtain ⟨b, rfl⟩ := hf_bij.2 y
    exact congrArg (primeCompletionMap p f) (hcomp'.1 hxy)
  · intro z
    obtain ⟨a, ha⟩ := hcomp'.2 z
    exact ⟨primeCompletionMap p f a, ha⟩

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The integral augmentation on `B^f` (transported
across `Setup.fractionEquiv`) extends uniquely to `primeCompletion p B^f →+* AdicCompletion (p) R₀`.
(Agreement with `Setup.primeAugmentation` across `Setup.primeFractionEquiv` is proved separately in
`Setup.primeAugmentation_Bf_comp_primeFractionEquiv`.) -/
theorem Setup.exists_primeAugmentation_Bf (V : Setup P R) (p : Nat.Primes) :
    let Bf := V.toAmbient.Bf V.toPresentation.J
    let R₀ := R ⧸ level (algebraMap S R h) 1
    let T := AdicCompletion (Ideal.span {(p.val : R₀)}) R₀
    ∃! a : primeCompletion p Bf →+* T,
      ∀ b : Bf, a (algebraMap Bf (AdicCompletion (primeIdeal p Bf) Bf) b) =
        algebraMap R₀ T (V.augmentation (V.fractionEquiv.symm (toCompletion Bf b))) := by
  intro Bf R₀ T
  let a : primeCompletion p Bf →+* T :=
    (V.primeAugmentation p).comp (V.primeFractionEquiv p).symm.toAlgHom.toRingHom
  have hspec_B := (V.exists_primeAugmentation p).exists.choose_spec
  have hfrac_B : ∀ x : V.B,
      V.fractionEquiv.symm (toCompletion Bf (V.fractionComparison x)) = toCompletion V.B x := by
    intro x
    have h1 : V.fractionEquiv (toCompletion V.B x : V.D) = toCompletion Bf (V.fractionComparison x) :=
      AlgHom.congr_fun V.fractionEquiv_spec x
    rw [← h1]
    exact V.fractionEquiv.symm_apply_apply (toCompletion V.B x : V.D)
  have ha : ∀ b : Bf, a (algebraMap Bf (AdicCompletion (primeIdeal p Bf) Bf) b) =
      algebraMap R₀ T (V.augmentation (V.fractionEquiv.symm (toCompletion Bf b))) := by
    intro b
    obtain ⟨x, rfl⟩ := fractionComparison_surjective_bf V b
    have hm : primeCompletionMap p V.fractionComparison
        (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) x) =
        algebraMap Bf (AdicCompletion (primeIdeal p Bf) Bf) (V.fractionComparison x) :=
      AdicCompletion.mapₐ_of _ _ x
    have hsym : (V.primeFractionEquiv p).symm
        (algebraMap Bf (AdicCompletion (primeIdeal p Bf) Bf) (V.fractionComparison x)) =
        algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) x := by
      rw [← hm]
      exact (V.primeFractionEquiv p).symm_apply_apply _
    change V.primeAugmentation p ((V.primeFractionEquiv p).symm _) = _
    rw [hsym, hfrac_B x]
    exact hspec_B x
  refine ⟨a, ha, fun a' ha' => ?_⟩
  have hcomp_eq :
      a'.comp (V.primeFractionEquiv p).toAlgHom.toRingHom =
        a.comp (V.primeFractionEquiv p).toAlgHom.toRingHom := by
    refine (V.exists_primeAugmentation p).unique ?_ ?_
    · intro x
      have hm : (V.primeFractionEquiv p)
          (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) x) =
          algebraMap Bf (AdicCompletion (primeIdeal p Bf) Bf) (V.fractionComparison x) :=
        AdicCompletion.mapₐ_of _ _ x
      change a' ((V.primeFractionEquiv p) _) = _
      rw [hm, ha', hfrac_B x]
    · intro x
      have hm : (V.primeFractionEquiv p)
          (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) x) =
          algebraMap Bf (AdicCompletion (primeIdeal p Bf) Bf) (V.fractionComparison x) :=
        AdicCompletion.mapₐ_of _ _ x
      change a ((V.primeFractionEquiv p) _) = _
      rw [hm, ha, hfrac_B x]
  apply RingHom.ext
  intro z
  obtain ⟨w, rfl⟩ := (V.primeFractionEquiv p).surjective z
  exact RingHom.congr_fun hcomp_eq w

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The `(p, h)`-adic completion of `Ambient.Bf`
agrees with the `(p, h)`-adic completion of the `h`-completed `H`-limit `Setup.ccD`
(for the direct comparison with the printed `G_r`-limit `𝒟_ℋ(P, J) = Presentation.envelopeGLimit`,
see `Setup.primeBfEnvelopeGSystemEquiv`). -/
@[expose] def Setup.primeBfCcDEquiv (V : Setup P R) (p : Nat.Primes) :
    primeCompletion p (V.toAmbient.Bf V.toPresentation.J) ≃ₐ[P] primeCompletion p V.ccD :=
  (V.primeFractionEquiv p).symm.trans (V.primeCcDEquiv p)

/-! ### Direct augmentation & `envelopeGSystem.limit` ties for I.3.3.1.1 c2, c3, c5 -/

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The transported integral augmentation on `B^f`
appearing in `Setup.exists_primeAugmentation_Bf` equals `Setup.fractionAugmentation`. -/
theorem Setup.augmentation_fractionEquiv_symm_eq_fractionAugmentation (V : Setup P R)
    (b : V.toAmbient.Bf V.toPresentation.J) :
    V.augmentation (V.fractionEquiv.symm (toCompletion (V.toAmbient.Bf V.toPresentation.J) b)) =
      V.fractionAugmentation b := by
  obtain ⟨x, rfl⟩ := fractionComparison_surjective_bf V b
  have h1 : V.fractionEquiv (toCompletion V.B x : V.D) =
      toCompletion (V.toAmbient.Bf V.toPresentation.J) (V.fractionComparison x) :=
    AlgHom.congr_fun V.fractionEquiv_spec x
  rw [← h1, V.fractionEquiv.symm_apply_apply (toCompletion V.B x : V.D)]
  exact RingHom.congr_fun V.augmentation_comp_toCompletion x

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The unique `(p, h)`-adically completed
augmentation `primeCompletion p B^f →+* AdicCompletion (p) R₀` extending
`Setup.fractionAugmentation`. -/
@[expose] def Setup.primeAugmentation_Bf (V : Setup P R) (p : Nat.Primes) :=
  (V.exists_primeAugmentation_Bf p).exists.choose

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. On the dense subring `B^f`,
`Setup.primeAugmentation_Bf` agrees with `Setup.fractionAugmentation`. -/
theorem Setup.primeAugmentation_Bf_spec (V : Setup P R) (p : Nat.Primes)
    (b : V.toAmbient.Bf V.toPresentation.J) :
    let Bf := V.toAmbient.Bf V.toPresentation.J
    let R₀ := R ⧸ level (algebraMap S R h) 1
    let T := AdicCompletion (Ideal.span {(p.val : R₀)}) R₀
    V.primeAugmentation_Bf p (algebraMap Bf (AdicCompletion (primeIdeal p Bf) Bf) b) =
      algebraMap R₀ T (V.fractionAugmentation b) :=
  ((V.exists_primeAugmentation_Bf p).exists.choose_spec b).trans
    (congrArg (algebraMap _ _) (V.augmentation_fractionEquiv_symm_eq_fractionAugmentation b))

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. `Setup.primeAugmentation_Bf` agrees with
`Setup.primeAugmentation` across `Setup.primeFractionEquiv`. -/
theorem Setup.primeAugmentation_Bf_comp_primeFractionEquiv (V : Setup P R) (p : Nat.Primes) :
    (V.primeAugmentation_Bf p).comp (V.primeFractionEquiv p).toAlgHom.toRingHom =
      V.primeAugmentation p := by
  refine (V.exists_primeAugmentation p).unique ?_ (V.exists_primeAugmentation p).exists.choose_spec
  intro x
  have hm : (V.primeFractionEquiv p)
      (algebraMap V.B (AdicCompletion (primeIdeal p V.B) V.B) x) =
      algebraMap (V.toAmbient.Bf V.toPresentation.J)
        (AdicCompletion (primeIdeal p (V.toAmbient.Bf V.toPresentation.J))
          (V.toAmbient.Bf V.toPresentation.J))
        (V.fractionComparison x) :=
    AdicCompletion.mapₐ_of _ _ x
  change V.primeAugmentation_Bf p ((V.primeFractionEquiv p) _) = _
  rw [hm, V.primeAugmentation_Bf_spec p (V.fractionComparison x)]
  exact congrArg (algebraMap _ _) (RingHom.congr_fun V.augmentation_comp_toCompletion x).symm

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. `Setup.primeFactorAug` on `E_p` factors
through `Setup.primeAugmentation_Bf` on `B^f` along the composite `E_p → E_p^f → B^f`. -/
theorem Setup.primeFactorAug_eq_primeAugmentation_Bf (V : Setup P R) (p : Nat.Primes) :
    V.primeFactorAug p =
      (V.primeAugmentation_Bf p).comp
        ((primeCompletionMap p
            (A := CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p))
            (A' := V.toAmbient.Bf V.toPresentation.J)
            (V.toAmbient.includeFraction V.toPresentation.J p)).comp
          (primeCompletionMap p
            (A := CommAlgCat.of P (V.E p))
            (A' := CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p))
            (V.exists_factorComparison p).exists.choose)).toRingHom := by
  let f : CommAlgCat.of P (V.E p) →ₐ[P] CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p) :=
    (V.exists_factorComparison p).exists.choose
  let g : CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p) →ₐ[P]
      V.toAmbient.Bf V.toPresentation.J :=
    V.toAmbient.includeFraction V.toPresentation.J p
  have hcomp_alg : g.comp f = V.fractionComparison.comp (V.factorToB p) := by
    have h := Sigma.ι_comp_desc (f := fun l : Nat.Primes => CommAlgCat.of P (V.E l))
      (fun l => CommAlgCat.ofHom ((V.toAmbient.includeFraction V.toPresentation.J l).comp
        (V.exists_factorComparison l).exists.choose)) p
    exact (congrArg CommAlgCat.Hom.hom h).symm
  have hmap : (primeCompletionMap p g).comp (primeCompletionMap p f) =
      (V.primeFractionEquiv p).toAlgHom.comp (primeCompletionMap p (V.factorToB p)) := by
    rw [primeCompletionMap_comp_bf p f g, hcomp_alg, ← primeCompletionMap_comp_bf]
    rfl
  change (V.primeAugmentation p).comp (primeCompletionMap p (V.factorToB p)).toRingHom =
    (V.primeAugmentation_Bf p).comp ((primeCompletionMap p g).comp (primeCompletionMap p f)).toRingHom
  rw [hmap, ← V.primeAugmentation_Bf_comp_primeFractionEquiv p]
  rfl

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The augmentation ideal `ker (Setup.primeFactorAug p)`
entering `Setup.primeFactor_qPD` and `Setup.primeFactor_universal` is the pullback of
`ker (Setup.primeAugmentation_Bf p)` along the isomorphism `E_p^∧ → (E_p^f)^∧ → (B^f)^∧`. -/
theorem Setup.ker_primeFactorAug_eq_comap_primeAugmentation_Bf (V : Setup P R) (p : Nat.Primes) :
    RingHom.ker (V.primeFactorAug p) =
      (RingHom.ker (V.primeAugmentation_Bf p)).comap
        ((primeCompletionMap p
            (A := CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p))
            (A' := V.toAmbient.Bf V.toPresentation.J)
            (V.toAmbient.includeFraction V.toPresentation.J p)).comp
          (primeCompletionMap p
            (A := CommAlgCat.of P (V.E p))
            (A' := CommAlgCat.of P (V.toAmbient.Ef V.toPresentation.J p))
            (V.exists_factorComparison p).exists.choose)).toRingHom := by
  rw [V.primeFactorAug_eq_primeAugmentation_Bf p]
  rfl

/-- Paper: Complete §I.1.4.1, p. 38. The completed `q`-divided power envelope
`𝒟_ℋ(P, J) = lim_r B / G_r B` as a `P`-algebra. -/
@[expose] def Presentation.envelopeGLimit (U : Presentation P R) : CommAlgCat.{u} P :=
  letI := (U.envelopeGSystem.of.comp (algebraMap P (U.toAmbient.Bf U.J))).toAlgebra
  CommAlgCat.of P U.envelopeGSystem.limit

/-- Paper: Complete §I.1.4.1, p. 38. The canonical `P`-algebra map `B^f → 𝒟_ℋ(P, J)`. -/
@[expose] def Presentation.toEnvelopeGLimit (U : Presentation P R) :
    U.toAmbient.Bf U.J →ₐ[P] U.envelopeGLimit where
  toRingHom := U.envelopeGSystem.of
  commutes' _ := rfl

section EnvelopeGLimitHelpers

private theorem quotientMap_prime_pow_induct_bf {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hA pA : A) (k : ℕ)
    (h1 : Function.Bijective (Ideal.quotientMap (I := level hA 1 ⊔ level pA k)
      (level (f hA) 1 ⊔ level (f pA) k) f (by
        refine sup_le ?_ ?_
        · rw [level, pow_one, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
          exact Ideal.mem_sup_left (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
        · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
          exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _))))
    (hcancel : ∀ (a : ℕ) (w : B),
      f hA ^ a * w ∈ level (f hA) (a + 1) ⊔ level (f pA) k →
        w ∈ level (f hA) 1 ⊔ level (f pA) k) :
    ∀ a : ℕ+,
      Function.Bijective (Ideal.quotientMap (I := level hA a.val ⊔ level pA k)
        (level (f hA) a.val ⊔ level (f pA) k) f (by
          refine sup_le ?_ ?_
          · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_left (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
          · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
            exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _))) := by
  have hle : ∀ m : ℕ, level hA m ⊔ level pA k ≤ (level (f hA) m ⊔ level (f pA) k).comap f := by
    intro m
    refine sup_le ?_ ?_
    · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
      exact Ideal.mem_sup_left (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
    · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
      exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
  have hind : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap (I := level hA (n + 1) ⊔ level pA k)
        (level (f hA) (n + 1) ⊔ level (f pA) k) f (hle (n + 1))) := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih =>
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq, ← map_sub] at hxy
        have hsub1 : f (a - b) ∈ level (f hA) (n + 1) ⊔ level (f pA) k := by
          have hpow : level (f hA) (n + 2) ≤ level (f hA) (n + 1) :=
            Ideal.pow_le_pow_right (Nat.le_succ (n + 1))
          exact (sup_le_sup_right hpow (level (f pA) k)) hxy
        have hker_n : Ideal.quotientMap (level (f hA) (n + 1) ⊔ level (f pA) k) f (hle (n + 1))
            (Ideal.Quotient.mk _ (a - b)) = 0 := by
          rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hsub1
        have hmem_n : a - b ∈ level hA (n + 1) ⊔ level pA k :=
          Ideal.Quotient.eq_zero_iff_mem.mp (ih.1 (hker_n.trans (map_zero _).symm))
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem_n
        rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        have hfv : f v ∈ level (f pA) k := by
          rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hv ⊢
          obtain ⟨d, rfl⟩ := hv
          exact ⟨f d, by rw [map_mul, map_pow]⟩
        have hfc : f hA ^ (n + 1) * f c ∈ level (f hA) (n + 2) ⊔ level (f pA) k := by
          have h1' : f (hA ^ (n + 1) * c) = f (a - b) - f v := by
            rw [← huv, map_add]; ring
          rw [← map_pow, ← map_mul, h1']
          exact Ideal.sub_mem _ hxy (Ideal.mem_sup_right hfv)
        have hfc1 : f c ∈ level (f hA) 1 ⊔ level (f pA) k := hcancel (n + 1) (f c) hfc
        have hker1 : Ideal.quotientMap (level (f hA) 1 ⊔ level (f pA) k) f (hle 1)
            (Ideal.Quotient.mk _ c) = 0 := by
          rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hfc1
        have hc1 : c ∈ level hA 1 ⊔ level pA k :=
          Ideal.Quotient.eq_zero_iff_mem.mp (h1.1 (hker1.trans (map_zero _).symm))
        obtain ⟨c₁, hc₁, c₂, hc₂, hc_eq⟩ := Submodule.mem_sup.mp hc1
        rw [level, pow_one, Ideal.mem_span_singleton] at hc₁
        obtain ⟨r, rfl⟩ := hc₁
        have h1_mem : hA ^ (n + 1) * (hA * r) ∈ level hA (n + 2) := by
          rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact ⟨r, by rw [pow_succ]; ring⟩
        have h2_mem : hA ^ (n + 1) * c₂ + v ∈ level pA k :=
          Ideal.add_mem _ ((level pA k).mul_mem_left _ hc₂) hv
        have hab_eq : a - b = hA ^ (n + 1) * (hA * r) + (hA ^ (n + 1) * c₂ + v) := by
          rw [← huv, ← hc_eq]; ring
        rw [hab_eq]
        exact Ideal.add_mem _ (Ideal.mem_sup_left h1_mem) (Ideal.mem_sup_right h2_mem)
      · intro z
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨x₁, hx₁⟩ := ih.2 (Ideal.Quotient.mk _ b)
        obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hx₁
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx₁
        rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
        obtain ⟨w, rfl⟩ := hu
        obtain ⟨x₂, hx₂⟩ := h1.2 (Ideal.Quotient.mk _ w)
        obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hx₂
        obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := Submodule.mem_sup.mp hx₂
        rw [level, pow_one, Ideal.mem_span_singleton] at hw₁
        obtain ⟨r, rfl⟩ := hw₁
        refine ⟨Ideal.Quotient.mk _ (a₁ - hA ^ (n + 1) * a₂), ?_⟩
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
        have hdiff : f (a₁ - hA ^ (n + 1) * a₂) - b =
            -(f hA ^ (n + 2) * r) + (-(f hA ^ (n + 1) * w₂) + v) := by
          have hfa₂ : f a₂ = w + (f hA * r + w₂) := by
            linear_combination -hw_eq
          rw [map_sub, map_mul, map_pow, hfa₂]
          have : f a₁ - b = f hA ^ (n + 1) * w + v := huv.symm
          rw [pow_succ]; linear_combination this
        rw [hdiff]
        refine Ideal.add_mem _ (Ideal.mem_sup_left (Submodule.neg_mem _ ?_))
          (Ideal.mem_sup_right (Ideal.add_mem _ (Submodule.neg_mem _ ((level (f pA) k).mul_mem_left _ hw₂)) hv))
        rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨r, rfl⟩
  intro a
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero a.ne_zero
  have hbi : ∀ m : ℕ, m = n + 1 →
      Function.Bijective (Ideal.quotientMap (I := level hA m ⊔ level pA k)
        (level (f hA) m ⊔ level (f pA) k) f (hle m)) := by
    rintro _ rfl; exact hind n
  exact hbi a.val hn

private theorem regular_cancel_mod_pow_bf {A Q : Type*} [CommRing A] [CommRing Q]
    (t q : A) (ht : Function.Injective (t * ·))
    (π : A →+* Q) (hker : RingHom.ker π = Ideal.span {t})
    (hmod : Function.Injective (π q * ·)) (a k : ℕ) (w : A)
    (hw : t ^ a * w ∈ level t (a + 1) ⊔ level q k) :
    w ∈ level t 1 ⊔ level q k := by
  have hmod_pow : ∀ m : ℕ, Function.Injective (π q ^ m * ·) := by
    intro m
    induction m with
    | zero => intro x y h; simpa only [pow_zero, one_mul] using h
    | succ m ih =>
      intro x y h
      apply ih
      apply hmod
      change π q * (π q ^ m * x) = π q * (π q ^ m * y)
      rwa [← mul_assoc, ← mul_assoc, ← pow_succ']
  have hstep1 : ∀ u : A, t * u ∈ level q k → u ∈ level q k := by
    intro u hu
    rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu ⊢
    obtain ⟨v, hv⟩ := hu
    have hπv : π v = 0 := by
      apply hmod_pow k
      change π q ^ k * π v = π q ^ k * 0
      rw [mul_zero, ← map_pow, ← map_mul, ← hv, map_mul]
      have hπt : π t = 0 := by
        rw [← RingHom.mem_ker, hker]
        exact Ideal.mem_span_singleton_self _
      rw [hπt, zero_mul]
    have hvmem : v ∈ Ideal.span {t} := by rwa [← hker, RingHom.mem_ker]
    obtain ⟨v₁, rfl⟩ := Ideal.mem_span_singleton.mp hvmem
    refine ⟨v₁, ht ?_⟩
    change t * u = t * (q ^ k * v₁)
    rw [hv]; ring
  have hstep_a : ∀ (m : ℕ) (u : A), t ^ m * u ∈ level q k → u ∈ level q k := by
    intro m
    induction m with
    | zero => intro u hu; simpa only [pow_zero, one_mul] using hu
    | succ m ih =>
      intro u hu
      exact ih u (hstep1 (t ^ m * u) (by rwa [pow_succ', mul_assoc] at hu))
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hw
  rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  have hdiff : t ^ a * (w - t * r) = y := by
    calc t ^ a * (w - t * r) = t ^ a * w - t ^ (a + 1) * r := by rw [pow_succ]; ring
      _ = y := by rw [← hxy]; ring
  have hsub : w - t * r ∈ level q k := hstep_a a (w - t * r) (hdiff ▸ hy)
  have htr : t * r ∈ level t 1 := by
    rw [level, pow_one, Ideal.mem_span_singleton]
    exact ⟨r, rfl⟩
  have hw_eq : w = t * r + (w - t * r) := by ring
  rw [hw_eq]
  exact Ideal.add_mem _ (Ideal.mem_sup_left htr) (Ideal.mem_sup_right hsub)

private theorem factorialGSystem_eq_envelopeGSystem_bf (U : Presentation P R) :
    U.factorialGSystem = U.envelopeGSystem := by
  have hG : U.factorialG = U.envelopeG := by
    funext n
    cases n with
    | zero => exact U.envelopeG_zero.symm
    | succ n =>
      have hτ := U.envelopeTau_unique (n + 1) (U.factorialOrderProjection ⟨n + 1, n.succ_pos⟩)
        (U.factorialOrderProjection_coeff ⟨n + 1, n.succ_pos⟩)
      simp only [Presentation.factorialG, Presentation.envelopeG, Presentation.envelopeF, hτ]
      rfl
  unfold Presentation.factorialGSystem Presentation.envelopeGSystem
  congr 1

private theorem exists_envelopeGLimit_specialFiber_bf (V : Setup P R) :
    let U := V.toPresentation
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    ∃ e : (U.envelopeGLimit ⧸ Ideal.span {parameter U.envelopeGLimit}) ≃+* F.limit,
      ∀ b : U.toAmbient.Bf U.J,
        e (Ideal.Quotient.mk _ (U.toEnvelopeGLimit b)) =
          F.of (V.fractionFibre (reduction (U.toAmbient.Bf U.J) 1 b)) := by
  let U := V.toPresentation
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  have hsys : U.factorialGSystem = U.envelopeGSystem := factorialGSystem_eq_envelopeGSystem_bf U
  obtain ⟨e₀, he₀, _⟩ := U.factorialHabiroEnvelope_specialFiber (.regular V)
  have hρ_eq : U.factorialFiberReduction (.regular V) =
      V.fractionFibre.toRingHom.comp (reduction (U.toAmbient.Bf U.J) 1) := by
    unfold Presentation.factorialFiberReduction
    apply RingHom.ext
    intro b
    have h1 : ∀ (e1 e2 : trunc (U.toAmbient.Bf U.J) 1 ≃ₐ[P] U.C),
        e1.toRingHom (reduction (U.toAmbient.Bf U.J) 1 b) =
          e2.toRingHom (reduction (U.toAmbient.Bf U.J) 1 b) := fun e1 e2 => by
      have ha : e1.toAlgHom = V.fractionFibre.toAlgHom := V.eq_fractionFibre e1.toAlgHom
      have hb : e2.toAlgHom = V.fractionFibre.toAlgHom := V.eq_fractionFibre e2.toAlgHom
      exact AlgHom.congr_fun (ha.trans hb.symm) _
    exact h1 _ V.fractionFibre
  have haux : ∀ (S₁ S₂ : Masullo.System (U.toAmbient.Bf U.J)) (hS : S₁ = S₂)
      (e₁ : (S₁.limit ⧸ Ideal.span {S₁.of (parameter (U.toAmbient.Bf U.J))}) ≃+* F.limit)
      (_ : ∀ (z : S₁.limit) (n : ℕ) (b : U.toAmbient.Bf U.J),
        z.val n = Ideal.Quotient.mk _ b →
          (e₁ (Ideal.Quotient.mk _ z)).val n = Ideal.Quotient.mk _ (U.factorialFiberReduction (.regular V) b)),
      ∃ e₂ : (S₂.limit ⧸ Ideal.span {S₂.of (parameter (U.toAmbient.Bf U.J))}) ≃+* F.limit,
        ∀ b : U.toAmbient.Bf U.J,
          e₂ (Ideal.Quotient.mk _ (S₂.of b)) =
            F.of (V.fractionFibre (reduction (U.toAmbient.Bf U.J) 1 b)) := by
    rintro S₁ _ rfl e₁ he₁
    refine ⟨e₁, fun b => ?_⟩
    apply Subtype.ext
    funext n
    have h1 := he₁ (S₁.of b) n b rfl
    rw [hρ_eq] at h1
    exact h1
  exact haux U.factorialGSystem U.envelopeGSystem hsys e₀ he₀

end EnvelopeGLimitHelpers

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The canonical map
`B^f → 𝒟_ℋ(P, J) = lim_r B^f / G_r B^f` induces a bijection on `(p, h)`-adic completions. -/
theorem Setup.primeEnvelopeGSystem_bijective (V : Setup P R) (p : Nat.Primes) :
    Function.Bijective (primeCompletionMap p V.toPresentation.toEnvelopeGLimit) := by
  let U := V.toPresentation
  let Bf := U.toAmbient.Bf U.J
  let L := U.envelopeGLimit
  let f : Bf →ₐ[P] L := U.toEnvelopeGLimit
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  obtain ⟨eL, heL⟩ := exists_envelopeGLimit_specialFiber_bf V
  refine adicCompletion_map_bijective_of_prime_pow_bf p f fun n => ?_
  have hpar : f.toRingHom (parameter Bf) = parameter L := f.commutes (algebraMap S P h)
  have hp : f.toRingHom (p.val : Bf) = (p.val : L) := map_natCast f.toRingHom p.val
  have hbase : Function.Bijective (Ideal.quotientMap
      (I := level (parameter Bf) 1 ⊔ level (p.val : Bf) n.val)
      (level (f.toRingHom (parameter Bf)) 1 ⊔ level (f.toRingHom (p.val : Bf)) n.val)
      f.toRingHom (by
        refine sup_le ?_ ?_
        · rw [level, pow_one, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
          exact Ideal.mem_sup_left (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
        · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
          exact Ideal.mem_sup_right (by rw [level, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _))) := by
    have hlvBf : level (p.val : Bf) n.val = Ideal.span {(p.val : Bf) ^ n.val} :=
      Ideal.span_singleton_pow _ _
    have hlvL1 : level (parameter L) 1 = Ideal.span {parameter L} := pow_one _
    have hlvLp : level (p.val : L) n.val = Ideal.span {(p.val : L) ^ n.val} :=
      Ideal.span_singleton_pow _ _
    let eBf : (Bf ⧸ level (parameter Bf) 1) ≃+* U.C := V.fractionFibre.toRingEquiv
    let qBf : (Bf ⧸ (level (parameter Bf) 1 ⊔ level (p.val : Bf) n.val)) ≃+*
        (U.C ⧸ Ideal.span {(p.val : U.C) ^ n.val}) :=
      (DoubleQuot.quotQuotEquivQuotSup (level (parameter Bf) 1) (level (p.val : Bf) n.val)).symm.trans
        (Ideal.quotientEquiv _ _ eBf (by
          rw [Ideal.map_map, hlvBf, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]))
    let eL' : (L ⧸ level (parameter L) 1) ≃+* F.limit :=
      (Ideal.quotEquivOfEq hlvL1).trans eL
    let qL : (L ⧸ (level (f.toRingHom (parameter Bf)) 1 ⊔ level (f.toRingHom (p.val : Bf)) n.val)) ≃+*
        (F.limit ⧸ Ideal.span {F.of ((p.val : U.C) ^ n.val)}) :=
      (Ideal.quotEquivOfEq (by rw [hpar, hp])).trans
        ((DoubleQuot.quotQuotEquivQuotSup (level (parameter L) 1) (level (p.val : L) n.val)).symm.trans
          (Ideal.quotientEquiv _ _ eL' (by
            rw [Ideal.map_map, hlvLp, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
              map_pow, map_natCast])))
    let red := F.reduce ((p.val : U.C) ^ n.val)
    let e_red := RingEquiv.ofBijective red ((V.factorial_prime_reduction p).2 n.val)
    suffices h_eq : Ideal.quotientMap
        (I := level (parameter Bf) 1 ⊔ level (p.val : Bf) n.val)
        (level (f.toRingHom (parameter Bf)) 1 ⊔ level (f.toRingHom (p.val : Bf)) n.val)
        f.toRingHom _ = (qBf.trans (e_red.trans qL.symm)).toRingHom by
      rw [h_eq]
      exact (qBf.trans (e_red.trans qL.symm)).bijective
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro b
    apply qL.injective
    have hl : qL (Ideal.Quotient.mk _ (f b)) =
        Ideal.Quotient.mk _ (eL (Ideal.Quotient.mk _ (f b))) := rfl
    have hr : qL ((qBf.trans (e_red.trans qL.symm)) (Ideal.Quotient.mk _ b)) =
        red (Ideal.Quotient.mk _ (V.fractionFibre (reduction Bf 1 b))) := by
      change qL (qL.symm (e_red (qBf (Ideal.Quotient.mk _ b)))) = _
      rw [RingEquiv.apply_symm_apply]
      rfl
    change qL (Ideal.Quotient.mk _ (f b)) =
      qL ((qBf.trans (e_red.trans qL.symm)) (Ideal.Quotient.mk _ b))
    rw [hl, hr, heL b]
    rfl
  have hcancel : ∀ (a : ℕ) (w : L),
      f.toRingHom (parameter Bf) ^ a * w ∈
        level (f.toRingHom (parameter Bf)) (a + 1) ⊔ level (f.toRingHom (p.val : Bf)) n.val →
      w ∈ level (f.toRingHom (parameter Bf)) 1 ⊔ level (f.toRingHom (p.val : Bf)) n.val := by
    intro a w hw
    rw [hpar, hp] at hw ⊢
    let π : L →+* F.limit := eL.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {parameter L}))
    have hkerπ : RingHom.ker π = Ideal.span {parameter L} := by
      ext x
      rw [RingHom.mem_ker]
      change eL (Ideal.Quotient.mk (Ideal.span {parameter L}) x) = 0 ↔ _
      exact (map_eq_zero_iff _ eL.injective).trans Ideal.Quotient.eq_zero_iff_mem
    have hmodπ : Function.Injective (π (p.val : L) * ·) := by
      rw [show π (p.val : L) = F.of (p.val : U.C) by rw [map_natCast, map_natCast]]
      exact (V.factorial_prime_reduction p).1
    exact regular_cancel_mod_pow_bf (parameter L) (p.val : L)
      (U.envelopeLimit_h_injective V.isEnvelopePresentation) π hkerπ hmodπ a n.val w hw
  have hind := quotientMap_prime_pow_induct_bf f.toRingHom (parameter Bf) (p.val : Bf) n.val
    hbase hcancel n
  have hind' : ∀ (a' b' : L) (ha' : f.toRingHom (parameter Bf) = a')
      (hb' : f.toRingHom (p.val : Bf) = b')
      (h : level (parameter Bf) n.val ⊔ level (p.val : Bf) n.val ≤
        (level a' n.val ⊔ level b' n.val).comap f.toRingHom),
      Function.Bijective (Ideal.quotientMap (level a' n.val ⊔ level b' n.val) f.toRingHom h) := by
    rintro _ _ rfl rfl h
    exact hind
  exact hind' (parameter L) (p.val : L) hpar hp _

/-- Paper: Complete Proposition I.3.3.1.1, p. 89. The canonical `P`-algebra equivalence
`primeCompletion p B^f ≃ₐ[P] primeCompletion p 𝒟_ℋ(P, J)` induced by `envelopeGSystem.of`. -/
@[expose] def Setup.primeBfEnvelopeGSystemEquiv (V : Setup P R) (p : Nat.Primes) :
    primeCompletion p (V.toAmbient.Bf V.toPresentation.J) ≃ₐ[P]
      primeCompletion p V.toPresentation.envelopeGLimit :=
  AlgEquiv.ofBijective _ (V.primeEnvelopeGSystem_bijective p)

end Masullo.ADII

end
end
