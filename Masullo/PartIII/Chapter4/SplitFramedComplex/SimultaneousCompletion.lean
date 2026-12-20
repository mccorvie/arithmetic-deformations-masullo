module

public import Masullo.PartIII.Chapter4.DecalageComparison
import Masullo.PartIII.Chapter4.SplitFramedComplex_Imports

/-! Complete, Part III, Chapter 4, §III.4.6.2 ("Split primes and the obstruction at other primes"),
§III.4.6.2.2, (III.4.6.2.2) (`3lt:set`), p. 359: the simultaneous completion at a set `T` of places.

* `supportedLimit`, `supportedLimit_equiv`: the **flat-module helper** (the underived limit of the
  underived quotients `N/𝔞N`);
* `derivedCRT`: the statement for complexes, with both derived operations (derived tensor products
  `⊗ᴸ_B B/𝔞B` via a flat replacement and the derived limit via quotient complexes with surjective
  transitions over countable cofinal towers).

The sequel is `SplitFramedComplex.Obstruction`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

section iii46Sc_Helpers

open Function

private theorem iii46Sc_crt_one_tmul_eq_zero {B N : Type} [CommRing B] [AddCommGroup N] [Module B N]
    (I : Ideal B) (x : N) :
    ((1 : B ⧸ I) ⊗ₜ[B] x = 0) ↔ x ∈ I • (⊤ : Submodule B N) := by
  rw [← (TensorProduct.quotTensorEquivQuotSMul N I).injective.eq_iff,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
    Submodule.Quotient.mk_eq_zero]

private theorem iii46Sc_crtA {B N : Type} [CommRing B] [AddCommGroup N] [Module B N]
    {ι : Type} [Finite ι] (I : ι → Ideal B) (hI : Pairwise (IsCoprime on I)) (x : N)
    (h : ∀ i, x ∈ I i • (⊤ : Submodule B N)) :
    x ∈ (⨅ i, I i) • (⊤ : Submodule B N) := by
  rw [← Ideal.ker_tensorProductMk_quotient (R := B) (M := N) I hI, LinearMap.mem_ker]
  funext i
  exact (iii46Sc_crt_one_tmul_eq_zero (I i) x).2 (h i)

private theorem iii46Sc_crtB {B N : Type} [CommRing B] [AddCommGroup N] [Module B N]
    {ι : Type} [Finite ι] (I : ι → Ideal B) (hI : Pairwise (IsCoprime on I)) (y : ι → N) :
    ∃ n : N, ∀ i, n - y i ∈ I i • (⊤ : Submodule B N) := by
  obtain ⟨n, hn⟩ := Ideal.pi_tensorProductMk_quotient_surjective (R := B) (M := N) I hI
    (fun i => (1 : B ⧸ I i) ⊗ₜ[B] y i)
  refine ⟨n, fun i => ?_⟩
  have := congrFun hn i
  simp only [LinearMap.pi_apply, TensorProduct.mk_apply] at this
  rw [← iii46Sc_crt_one_tmul_eq_zero, TensorProduct.tmul_sub, this, sub_self]

section Mult
variable {B : Type} [CommRing B] [IsDedekindDomain B]

private theorem iii46Sc_mult_fin (w : HeightOneSpectrum B) {J : Ideal B} (hJ : J ≠ ⊥) :
    FiniteMultiplicity w.asIdeal J := FiniteMultiplicity.of_prime_left w.prime hJ

private theorem iii46Sc_le_pow_iff (w : HeightOneSpectrum B) {J : Ideal B} (hJ : J ≠ ⊥) (k : ℕ) :
    J ≤ w.asIdeal ^ k ↔ k ≤ multiplicity w.asIdeal J := by
  rw [← Ideal.dvd_iff_le, (iii46Sc_mult_fin w hJ).pow_dvd_iff_le_multiplicity]

private theorem iii46Sc_le_pow_mult (w : HeightOneSpectrum B) {J : Ideal B} (hJ : J ≠ ⊥) :
    J ≤ w.asIdeal ^ multiplicity w.asIdeal J := (iii46Sc_le_pow_iff w hJ _).2 le_rfl

private theorem iii46Sc_iInf_dvd_pow_mult {J : Ideal B} (hJ : J ≠ ⊥) :
    (⨅ w : {w : HeightOneSpectrum B // w.asIdeal ∣ J},
      w.1.asIdeal ^ multiplicity w.1.asIdeal J) = J := by
  refine le_antisymm ?_ (le_iInf fun w => iii46Sc_le_pow_mult w.1 hJ)
  refine le_trans ?_ (Ideal.iInf_maxPowDividing_eq hJ).le
  refine le_iInf fun w => ?_
  by_cases hw : w.asIdeal ∣ J
  · exact iInf_le (fun w : {w : HeightOneSpectrum B // w.asIdeal ∣ J} =>
      w.1.asIdeal ^ multiplicity w.1.asIdeal J) ⟨w, hw⟩
  · have : multiplicity w.asIdeal J = 0 := by
      rw [multiplicity_eq_zero (iii46Sc_mult_fin w hJ)]; exact hw
    rw [HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity, this, pow_zero, Ideal.one_eq_top]
    exact le_top

end Mult

section CrtJ
variable {B N : Type} [CommRing B] [IsDedekindDomain B] [AddCommGroup N] [Module B N]

private theorem iii46Sc_crtJ_pairwise (J : Ideal B) :
    Pairwise (IsCoprime on fun w : {w : HeightOneSpectrum B // w.asIdeal ∣ J} =>
      w.1.asIdeal ^ multiplicity w.1.asIdeal J) := by
  intro w w' h
  exact HeightOneSpectrum.isCoprime_pow_of_ne _ _ (fun h' => h (Subtype.ext h')) _ _

private theorem iii46Sc_crtJ_mem {J : Ideal B} (hJ : J ≠ ⊥) (x : N)
    (h : ∀ w : {w : HeightOneSpectrum B // w.asIdeal ∣ J},
      x ∈ (w.1.asIdeal ^ multiplicity w.1.asIdeal J) • (⊤ : Submodule B N)) :
    x ∈ J • (⊤ : Submodule B N) := by
  have : Finite {w : HeightOneSpectrum B // w.asIdeal ∣ J} :=
    (Ideal.finite_factors hJ).to_subtype
  have := iii46Sc_crtA (N := N) _ (iii46Sc_crtJ_pairwise J) x h
  rwa [iii46Sc_iInf_dvd_pow_mult hJ] at this

private theorem iii46Sc_crtJ_exists {J : Ideal B} (hJ : J ≠ ⊥)
    (y : {w : HeightOneSpectrum B // w.asIdeal ∣ J} → N) :
    ∃ n : N, ∀ w : {w : HeightOneSpectrum B // w.asIdeal ∣ J},
      n - y w ∈ (w.1.asIdeal ^ multiplicity w.1.asIdeal J) • (⊤ : Submodule B N) := by
  have : Finite {w : HeightOneSpectrum B // w.asIdeal ∣ J} :=
    (Ideal.finite_factors hJ).to_subtype
  exact iii46Sc_crtB _ (iii46Sc_crtJ_pairwise J) y

end CrtJ

section Main
variable {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B]

private def iii46Sc_IsSupp (T : Set (HeightOneSpectrum A)) (a : Ideal A) : Prop :=
  a ≠ ⊥ ∧ ∀ v : HeightOneSpectrum A, a ≤ v.asIdeal → v ∈ T

private def iii46Sc_SL (T : Set (HeightOneSpectrum A)) (N : Type) [AddCommGroup N] [Module B N] :
    Submodule B (∀ a : {I : Ideal A // iii46Sc_IsSupp T I},
      N ⧸ ((a.val.map (algebraMap A B)) • (⊤ : Submodule B N))) where
  carrier := {x | ∀ (a b : {I : Ideal A // iii46Sc_IsSupp T I}) (hba : b.val ≤ a.val),
    Submodule.factor (Submodule.smul_mono_left (Ideal.map_mono hba)) (x b) = x a}
  zero_mem' := fun a b hba ↦ by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun {x y} hx hy a b hba ↦ by
    simp only [Pi.add_apply, map_add, hx a b hba, hy a b hba]
  smul_mem' := fun r {x} hx a b hba ↦ by
    simp only [Pi.smul_apply, map_smul, hx a b hba]

private theorem iii46Sc_isSupp_mul {T : Set (HeightOneSpectrum A)} {a b : Ideal A} (ha : iii46Sc_IsSupp T a)
    (hb : iii46Sc_IsSupp T b) : iii46Sc_IsSupp T (a * b) := by
  refine ⟨mul_ne_zero ha.1 hb.1, fun v hv => ?_⟩
  rcases (Ideal.IsPrime.mul_le v.isPrime).1 hv with h | h
  · exact ha.2 v h
  · exact hb.2 v h

private theorem iii46Sc_isSupp_pow {T : Set (HeightOneSpectrum A)} {v : HeightOneSpectrum A} (hv : v ∈ T)
    (k : ℕ) : iii46Sc_IsSupp T (v.asIdeal ^ k) := by
  refine ⟨pow_ne_zero k v.ne_bot, fun p hp => ?_⟩
  have h1 : v.asIdeal ≤ p.asIdeal := p.isPrime.le_of_pow_le hp
  have : v = p := HeightOneSpectrum.ext (v.isMaximal.eq_of_le p.isPrime.ne_top h1)
  exact this ▸ hv

private theorem iii46Sc_map_ne_bot' (hinj : Function.Injective (algebraMap A B)) {a : Ideal A} (ha : a ≠ ⊥) :
    a.map (algebraMap A B) ≠ ⊥ := by
  intro h
  apply ha
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  have : algebraMap A B x ∈ a.map (algebraMap A B) := Ideal.mem_map_of_mem _ hx
  rw [h, Ideal.mem_bot] at this
  exact hinj (by simpa using this)

private theorem iii46Sc_exists_over {T : Set (HeightOneSpectrum A)} {a : Ideal A} (ha : iii46Sc_IsSupp T a)
    (w : HeightOneSpectrum B) (hw : a.map (algebraMap A B) ≤ w.asIdeal) :
    ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal := by
  have h1 : a ≤ w.asIdeal.comap (algebraMap A B) := Ideal.map_le_iff_le_comap.1 hw
  have hne : w.asIdeal.comap (algebraMap A B) ≠ ⊥ := fun h => ha.1 (le_bot_iff.1 (h ▸ h1))
  refine ⟨⟨w.asIdeal.comap (algebraMap A B), inferInstance, hne⟩, ha.2 _ h1, ⟨rfl⟩⟩

private theorem iii46Sc_map_pow_le {v : HeightOneSpectrum A} {w : HeightOneSpectrum B}
    (h : w.asIdeal.LiesOver v.asIdeal) (k : ℕ) :
    (v.asIdeal ^ k).map (algebraMap A B) ≤ w.asIdeal ^ k := by
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ k
  rw [Ideal.map_le_iff_le_comap]
  exact (h.over).le

end Main

section Phi
variable {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] (T : Set (HeightOneSpectrum A)) (N : Type) [AddCommGroup N] [Module B N]

private noncomputable def iii46Sc_vOf (w : {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) :
    HeightOneSpectrum A := w.2.choose

private theorem iii46Sc_vOf_mem (w : {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) :
    iii46Sc_vOf T w ∈ T := w.2.choose_spec.1

private theorem iii46Sc_vOf_lies (w : {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) :
    w.1.asIdeal.LiesOver (iii46Sc_vOf T w).asIdeal := w.2.choose_spec.2

private theorem iii46Sc_factor_eq_of_compat {x : ∀ a : {I : Ideal A // iii46Sc_IsSupp T I},
      N ⧸ ((a.val.map (algebraMap A B)) • (⊤ : Submodule B N))} (hx : x ∈ iii46Sc_SL (B := B) T N)
    (a b : {I : Ideal A // iii46Sc_IsSupp T I}) (w : HeightOneSpectrum B) (k : ℕ)
    (ha : a.val.map (algebraMap A B) ≤ w.asIdeal ^ k)
    (hb : b.val.map (algebraMap A B) ≤ w.asIdeal ^ k) :
    Submodule.factor (Submodule.smul_mono_left ha) (x a) =
      Submodule.factor (Submodule.smul_mono_left hb) (x b) := by
  let c : {I : Ideal A // iii46Sc_IsSupp T I} := ⟨a.val * b.val, iii46Sc_isSupp_mul a.2 b.2⟩
  have hca : c.val ≤ a.val := Ideal.mul_le_left
  have hcb : c.val ≤ b.val := Ideal.mul_le_right
  have h1 := hx a c hca
  have h2 := hx b c hcb
  rw [← h1, ← h2, Submodule.factor_comp_apply, Submodule.factor_comp_apply]

private theorem iii46Sc_compat_aux (w : {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal})
    (x : iii46Sc_SL (B := B) T N) {m n : ℕ} (hmn : m ≤ n) :
    Submodule.factorPow w.1.asIdeal N hmn (Submodule.factor (Submodule.smul_mono_left
      (iii46Sc_map_pow_le (iii46Sc_vOf_lies T w) n))
      (x.1 ⟨(iii46Sc_vOf T w).asIdeal ^ n, iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w) n⟩)) =
    Submodule.factor (Submodule.smul_mono_left (iii46Sc_map_pow_le (iii46Sc_vOf_lies T w) m))
      (x.1 ⟨(iii46Sc_vOf T w).asIdeal ^ m, iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w) m⟩) := by
  have h := x.2 ⟨(iii46Sc_vOf T w).asIdeal ^ m, iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w) m⟩
    ⟨(iii46Sc_vOf T w).asIdeal ^ n, iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w) n⟩ (Ideal.pow_le_pow_right hmn)
  rw [Submodule.factorPow, Submodule.factor_comp_apply, ← h, Submodule.factor_comp_apply]

private noncomputable def iii46Sc_phiW (w : {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) :
    iii46Sc_SL (B := B) T N →ₗ[B] AdicCompletion w.1.asIdeal N where
  toFun x := ⟨fun k => Submodule.factor (Submodule.smul_mono_left
      (iii46Sc_map_pow_le (iii46Sc_vOf_lies T w) k))
      (x.1 ⟨(iii46Sc_vOf T w).asIdeal ^ k, iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w) k⟩),
    fun hmn => iii46Sc_compat_aux T N w x hmn⟩
  map_add' x y := by
    refine Subtype.ext (funext fun k => ?_)
    exact LinearMap.map_add _ _ _
  map_smul' r x := by
    refine Subtype.ext (funext fun k => ?_)
    exact LinearMap.map_smul _ _ _

private theorem iii46Sc_phiW_val (w : {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal})
    (x : iii46Sc_SL (B := B) T N) (k : ℕ) :
    (iii46Sc_phiW T N w x).val k = Submodule.factor (Submodule.smul_mono_left
      (iii46Sc_map_pow_le (iii46Sc_vOf_lies T w) k))
      (x.1 ⟨(iii46Sc_vOf T w).asIdeal ^ k, iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w) k⟩) := rfl

end Phi

section Inj
variable {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] (T : Set (HeightOneSpectrum A)) (N : Type) [AddCommGroup N] [Module B N]

private theorem iii46Sc_phi_inj (hinj : Function.Injective (algebraMap A B)) (x : iii46Sc_SL (B := B) T N)
    (hx : ∀ w, iii46Sc_phiW T N w x = 0) : x = 0 := by
  refine Subtype.ext (funext fun a => ?_)
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 a)
  have hJ := iii46Sc_map_ne_bot' hinj a.2.1
  show x.1 a = 0
  rw [← hn, Submodule.Quotient.mk_eq_zero]
  refine iii46Sc_crtJ_mem hJ n fun w => ?_
  have hJle : a.val.map (algebraMap A B) ≤ w.1.asIdeal := (Ideal.dvd_iff_le).1 w.2
  obtain ⟨v, hvT, hvl⟩ := iii46Sc_exists_over a.2 w.1 hJle
  let w' : {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal} :=
    ⟨w.1, v, hvT, hvl⟩
  have h0 := congrArg (fun z : AdicCompletion w'.1.asIdeal N =>
    z.val (multiplicity w.1.asIdeal (a.val.map (algebraMap A B)))) (hx w')
  have key := iii46Sc_factor_eq_of_compat T N x.2 a ⟨(iii46Sc_vOf T w').asIdeal ^
      (multiplicity w.1.asIdeal (a.val.map (algebraMap A B))), iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w') _⟩
    w.1 _ (iii46Sc_le_pow_mult w.1 hJ) (iii46Sc_map_pow_le (iii46Sc_vOf_lies T w') _)
  simp only [iii46Sc_phiW_val] at h0
  rw [← hn] at key
  simp only [AdicCompletion.val_zero_apply] at h0
  exact (Submodule.Quotient.mk_eq_zero _).1 (key.trans h0)

end Inj

section Surj
variable {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] (T : Set (HeightOneSpectrum A)) (N : Type) [AddCommGroup N] [Module B N]

private theorem iii46Sc_phi_surj (hinj : Function.Injective (algebraMap A B))
    (y : ∀ w : {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal},
      AdicCompletion w.1.asIdeal N) :
    ∃ x : iii46Sc_SL (B := B) T N, ∀ w, iii46Sc_phiW T N w x = y w := by
  classical
  have hJ : ∀ a : {I : Ideal A // iii46Sc_IsSupp T I}, a.val.map (algebraMap A B) ≠ ⊥ :=
    fun a => iii46Sc_map_ne_bot' hinj a.2.1
  choose r hr using fun (p : Submodule B N) (z : N ⧸ p) => Submodule.Quotient.mk_surjective p z
  let Wof : ∀ a : {I : Ideal A // iii46Sc_IsSupp T I},
      {w : HeightOneSpectrum B // w.asIdeal ∣ a.val.map (algebraMap A B)} →
      {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal} :=
    fun a w => ⟨w.1, iii46Sc_exists_over a.2 w.1 (Ideal.dvd_iff_le.1 w.2)⟩
  choose n hn using fun a : {I : Ideal A // iii46Sc_IsSupp T I} =>
    iii46Sc_crtJ_exists (N := N) (hJ a) (fun w => r _ ((y (Wof a w)).val
      (multiplicity w.1.asIdeal (a.val.map (algebraMap A B)))))
  have hcompat : ∀ (a b : {I : Ideal A // iii46Sc_IsSupp T I}) (hba : b.val ≤ a.val),
      Submodule.factor (Submodule.smul_mono_left (Ideal.map_mono hba))
        (Submodule.Quotient.mk (n b) : N ⧸ ((b.val.map (algebraMap A B)) •
          (⊤ : Submodule B N))) = Submodule.Quotient.mk (n a) := by
    intro a b hba
    show Submodule.Quotient.mk (n b) = Submodule.Quotient.mk (n a)
    rw [Submodule.Quotient.eq]
    refine iii46Sc_crtJ_mem (hJ a) _ fun w => ?_
    have hJb : b.val.map (algebraMap A B) ≤ a.val.map (algebraMap A B) := Ideal.map_mono hba
    have hJle : a.val.map (algebraMap A B) ≤ w.1.asIdeal := (Ideal.dvd_iff_le).1 w.2
    let wb : {w : HeightOneSpectrum B // w.asIdeal ∣ b.val.map (algebraMap A B)} :=
      ⟨w.1, (Ideal.dvd_iff_le).2 (hJb.trans hJle)⟩
    have hE : multiplicity w.1.asIdeal (a.val.map (algebraMap A B)) ≤
        multiplicity w.1.asIdeal (b.val.map (algebraMap A B)) :=
      HeightOneSpectrum.multiplicity_le_of_ideal_ge w.1 hJb (hJ b)
    have hb := hn b wb
    have ha := hn a w
    have hY : Submodule.Quotient.mk (r _ ((y (Wof a w)).val
          (multiplicity w.1.asIdeal (b.val.map (algebraMap A B))))) =
        (Submodule.Quotient.mk (r _ ((y (Wof a w)).val
          (multiplicity w.1.asIdeal (a.val.map (algebraMap A B))))) :
          N ⧸ ((w.1.asIdeal ^ multiplicity w.1.asIdeal (a.val.map (algebraMap A B))) •
            (⊤ : Submodule B N))) := by
      have h := (y (Wof a w)).2 hE
      calc (Submodule.Quotient.mk (r _ ((y (Wof a w)).val
            (multiplicity w.1.asIdeal (b.val.map (algebraMap A B))))) :
            N ⧸ ((w.1.asIdeal ^ multiplicity w.1.asIdeal (a.val.map (algebraMap A B))) •
              (⊤ : Submodule B N)))
          = Submodule.factorPow w.1.asIdeal N hE (Submodule.Quotient.mk (r _ ((y (Wof a w)).val
            (multiplicity w.1.asIdeal (b.val.map (algebraMap A B)))))) := rfl
        _ = Submodule.factorPow w.1.asIdeal N hE ((y (Wof a w)).val
            (multiplicity w.1.asIdeal (b.val.map (algebraMap A B)))) := by rw [hr]
        _ = (y (Wof a w)).val (multiplicity w.1.asIdeal (a.val.map (algebraMap A B))) := h
        _ = _ := (hr _ _).symm
    have hY' := (Submodule.Quotient.eq _).1 hY
    have hb' := Submodule.smul_mono_left (Ideal.pow_le_pow_right hE) hb
    have hsum := sub_mem (add_mem hb' hY') ha
    convert hsum using 1
    abel
  refine ⟨⟨fun a => Submodule.Quotient.mk (n a), hcompat⟩, fun w => ?_⟩
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ ((y w).val k)
  rw [iii46Sc_phiW_val, ← hz]
  let a : {I : Ideal A // iii46Sc_IsSupp T I} := ⟨(iii46Sc_vOf T w).asIdeal ^ k, iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w) k⟩
  show Submodule.Quotient.mk (n a) = Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp only [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  · have hJle : a.val.map (algebraMap A B) ≤ w.1.asIdeal ^ k := iii46Sc_map_pow_le (iii46Sc_vOf_lies T w) k
    have hJw : a.val.map (algebraMap A B) ≤ w.1.asIdeal :=
      hJle.trans (Ideal.pow_le_self hk0.ne')
    let wa : {w : HeightOneSpectrum B // w.asIdeal ∣ a.val.map (algebraMap A B)} :=
      ⟨w.1, (Ideal.dvd_iff_le).2 hJw⟩
    have hk : k ≤ multiplicity w.1.asIdeal (a.val.map (algebraMap A B)) :=
      (iii46Sc_le_pow_iff w.1 (hJ a) k).1 hJle
    have ha := hn a wa
    have hwa : Wof a wa = w := rfl
    have h := (y w).2 hk
    have hY : (Submodule.Quotient.mk (r _ ((y w).val
          (multiplicity w.1.asIdeal (a.val.map (algebraMap A B))))) :
          N ⧸ ((w.1.asIdeal ^ k) • (⊤ : Submodule B N))) = Submodule.Quotient.mk z := by
      calc (Submodule.Quotient.mk (r _ ((y w).val
          (multiplicity w.1.asIdeal (a.val.map (algebraMap A B))))) :
          N ⧸ ((w.1.asIdeal ^ k) • (⊤ : Submodule B N)))
          = Submodule.factorPow w.1.asIdeal N hk (Submodule.Quotient.mk (r _ ((y w).val
            (multiplicity w.1.asIdeal (a.val.map (algebraMap A B)))))) := rfl
        _ = Submodule.factorPow w.1.asIdeal N hk ((y w).val
            (multiplicity w.1.asIdeal (a.val.map (algebraMap A B)))) := by rw [hr]
        _ = (y w).val k := h
        _ = _ := hz.symm
    have hY' := (Submodule.Quotient.eq _).1 hY
    have ha' := Submodule.smul_mono_left (Ideal.pow_le_pow_right hk) ha
    have hsum := add_mem ha' hY'
    convert hsum using 1
    abel

end Surj

end iii46Sc_Helpers

section iii46Sc_Quot

variable {B : Type} [CommRing B]

/-- The quotient complex `P / J P`. -/
private noncomputable def iii46Sc_Ecx (P : CochainComplex (ModuleCat.{0} B) ℤ) (J : Ideal B) :
    CochainComplex (ModuleCat.{0} B) ℤ where
  X i := ModuleCat.of B (P.X i ⧸ (J • (⊤ : Submodule B (P.X i))))
  d i j := ModuleCat.ofHom (Submodule.mapQ _ _ (P.d i j).hom
    (Submodule.smul_top_le_comap_smul_top J (P.d i j).hom))
  shape i j h := by
    ext x
    simp only [LinearMap.comp_apply, ModuleCat.hom_ofHom, Submodule.mkQ_apply,
      Submodule.mapQ_apply, P.shape i j h, ModuleCat.hom_zero, LinearMap.zero_apply,
      Submodule.Quotient.mk_zero]
  d_comp_d' i j k _ _ := by
    ext x
    have h2 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (P.d_comp_d i j k)) x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h2
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, h2, ModuleCat.hom_zero, LinearMap.zero_apply,
      Submodule.Quotient.mk_zero]

private noncomputable def iii46Sc_Emap (P : CochainComplex (ModuleCat.{0} B) ℤ) {J J' : Ideal B}
    (h : J ≤ J') : iii46Sc_Ecx P J ⟶ iii46Sc_Ecx P J' where
  f i := ModuleCat.ofHom (Submodule.factor (Submodule.smul_mono_left h))
  comm' i j _ := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    rfl

private noncomputable def iii46Sc_E (P : CochainComplex (ModuleCat.{0} B) ℤ) :
    Ideal B ⥤ CochainComplex (ModuleCat.{0} B) ℤ where
  obj J := iii46Sc_Ecx P J
  map {J J'} f := iii46Sc_Emap P (CategoryTheory.leOfHom f)
  map_id J := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    rfl
  map_comp {J J' J''} f g := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    rfl

private noncomputable def iii46Sc_q (P : CochainComplex (ModuleCat.{0} B) ℤ) :
    (CategoryTheory.Functor.const (Ideal B)).obj P ⟶ iii46Sc_E P where
  app J :=
    { f := fun i => ModuleCat.ofHom (Submodule.mkQ _)
      comm' := fun i j _ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        rfl }
  naturality {J J'} f := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rfl

end iii46Sc_Quot

section iii46Sc_Lim

open CategoryTheory Limits

variable {B : Type} [CommRing B] {J : Type} [Category.{0} J]
  (D : J ⥤ CochainComplex (ModuleCat.{0} B) ℤ) [HasLimit D] (i : ℤ)

private theorem iii46Sc_lim_π (z : (limit D).X i) (j : J) :
    (limit.π (D ⋙ HomologicalComplex.eval (ModuleCat.{0} B) (ComplexShape.up ℤ) i) j).hom
      ((preservesLimitIso (HomologicalComplex.eval (ModuleCat.{0} B) (ComplexShape.up ℤ) i) D).hom.hom z) =
    ((limit.π D j).f i).hom z := by
  have := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (preservesLimitIso_hom_π (HomologicalComplex.eval (ModuleCat.{0} B) (ComplexShape.up ℤ) i) D j)) z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

private theorem iii46Sc_lim_ext (x y : (limit D).X i)
    (h : ∀ j, ((limit.π D j).f i).hom x = ((limit.π D j).f i).hom y) : x = y := by
  have h2 : (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{0} B)
        (ComplexShape.up ℤ) i) D).hom.hom x =
      (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{0} B)
        (ComplexShape.up ℤ) i) D).hom.hom y :=
    Concrete.limit_ext _ _ _ fun j =>
      (iii46Sc_lim_π D i x j).trans ((h j).trans (iii46Sc_lim_π D i y j).symm)
  exact (ConcreteCategory.bijective_of_isIso (preservesLimitIso (HomologicalComplex.eval
    (ModuleCat.{0} B) (ComplexShape.up ℤ) i) D).hom).1 h2

private theorem iii46Sc_lim_surj (s : ∀ j, (D.obj j).X i)
    (hs : ∀ (j j' : J) (f : j ⟶ j'), ((D.map f).f i).hom (s j) = s j') :
    ∃ x : (limit D).X i, ∀ j, ((limit.π D j).f i).hom x = s j := by
  let G := D ⋙ HomologicalComplex.eval (ModuleCat.{0} B) (ComplexShape.up ℤ) i
  let c : Cone G :=
    { pt := ModuleCat.of B B
      π :=
        { app := fun j => ModuleCat.ofHom (LinearMap.toSpanSingleton B _ (s j))
          naturality := fun j j' f => by
            refine ModuleCat.hom_ext (LinearMap.ext fun (r : B) => ?_)
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
              ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
              LinearMap.toSpanSingleton_apply, map_smul]
            exact congrArg (fun z : (D.obj j').X i => r • z) (hs j j' f).symm } }
  refine ⟨(preservesLimitIso (HomologicalComplex.eval (ModuleCat.{0} B) (ComplexShape.up ℤ) i)
    D).inv.hom ((limit.lift G c).hom 1), fun j => ?_⟩
  have h1 := iii46Sc_lim_π D i
    ((preservesLimitIso (HomologicalComplex.eval (ModuleCat.{0} B) (ComplexShape.up ℤ) i)
      D).inv.hom ((limit.lift G c).hom 1)) j
  have h2 : (preservesLimitIso (HomologicalComplex.eval (ModuleCat.{0} B) (ComplexShape.up ℤ) i)
      D).hom.hom ((preservesLimitIso (HomologicalComplex.eval (ModuleCat.{0} B)
        (ComplexShape.up ℤ) i) D).inv.hom ((limit.lift G c).hom 1)) = (limit.lift G c).hom 1 := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]; rfl
  rw [h2] at h1
  rw [← h1, ← ModuleCat.comp_apply, limit.lift_π]
  simp [c]

end iii46Sc_Lim

section SimultaneousCompletion

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.2), p. 359. The nonzero ideals `𝔞` of `A` supported in
the set `T` of finite places: every prime containing `𝔞` lies in `T`. -/
def IsSupportedIn (T : Set (HeightOneSpectrum (𝓞 F))) (a : Ideal (𝓞 F)) : Prop :=
  a ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 F), a ≤ v.asIdeal → v ∈ T

/-- Characterizing equation for `IsSupportedIn`. -/
theorem isSupportedIn_def (T : Set (HeightOneSpectrum (𝓞 F))) (a : Ideal (𝓞 F)) :
    IsSupportedIn T a ↔ a ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 F), a ≤ v.asIdeal → v ∈ T := by
  rfl

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.2), p. 359. The inverse limit
`lim_𝔞 (N ⊗_B B/𝔞B) = lim_𝔞 N/𝔞N`, `𝔞` ranging over the nonzero ideals of `A` supported in `T`,
ordered by divisibility: the compatible families `(x_𝔞)` of the quotients `N/𝔞B N`.

Deviation: this is the degree-zero (underived) limit of the underived tensor products, i.e. the
printed `R lim_𝔞 (M ⊗ᴸ_B B/𝔞B)` for a **flat** module `M` placed in one degree (the transition
maps are surjective). It is only a helper: for non-flat modules or complexes the derived operations
matter (e.g. `M = ℤ[1/p]/ℤ`), and the displayed statement for complexes is `derivedCRT`. -/
@[expose] def supportedLimit (T : Set (HeightOneSpectrum (𝓞 F))) (N : Type) [AddCommGroup N]
    [Module (𝓞 H) N] :
    Submodule (𝓞 H) (∀ a : {I : Ideal (𝓞 F) // IsSupportedIn T I},
      N ⧸ ((a.val.map (algebraMap (𝓞 F) (𝓞 H))) • (⊤ : Submodule (𝓞 H) N))) where
  carrier := {x | ∀ (a b : {I : Ideal (𝓞 F) // IsSupportedIn T I}) (hba : b.val ≤ a.val),
    Submodule.factor (Submodule.smul_mono_left (Ideal.map_mono hba)) (x b) = x a}
  zero_mem' := fun a b hba ↦ by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun {x y} hx hy a b hba ↦ by
    simp only [Pi.add_apply, map_add, hx a b hba, hy a b hba]
  smul_mem' := fun r {x} hx a b hba ↦ by
    simp only [Pi.smul_apply, map_smul, hx a b hba]

/-- Characterizing equation for `supportedLimit`: membership is compatibility of the family. -/
theorem mem_supportedLimit_iff (T : Set (HeightOneSpectrum (𝓞 F))) (N : Type) [AddCommGroup N]
    [Module (𝓞 H) N] (x : ∀ a : {I : Ideal (𝓞 F) // IsSupportedIn T I},
      N ⧸ ((a.val.map (algebraMap (𝓞 F) (𝓞 H))) • (⊤ : Submodule (𝓞 H) N))) :
    x ∈ supportedLimit (H := H) T N ↔
      ∀ (a b : {I : Ideal (𝓞 F) // IsSupportedIn T I}) (hba : b.val ≤ a.val),
        Submodule.factor (Submodule.smul_mono_left (Ideal.map_mono hba)) (x b) = x a := by
  rfl

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.2), p. 359. The Chinese remainder theorem identifies the
limit over the ideals supported in `T` with the product of the `w`-adic completions over all
places `w` of `H` above a place of `T`: `lim_𝔞 N/𝔞N ≃ ∏_{v ∈ T} ∏_{w ∣ v} N^∧_w`, first for a
finite set and then by taking the limit over finite subsets. Flat-module helper (see
`supportedLimit`); the statement for complexes is `derivedCRT`. -/
theorem supportedLimit_equiv (T : Set (HeightOneSpectrum (𝓞 F))) (N : Type) [AddCommGroup N]
    [Module (𝓞 H) N] :
    Nonempty (supportedLimit (H := H) T N ≃ₗ[𝓞 H]
      (∀ w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal},
        AdicCompletion w.val.asIdeal N)) := by
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 H)) :=
    FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H)
  let Φ : iii46Sc_SL (B := 𝓞 H) T N →ₗ[𝓞 H]
      (∀ w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal},
        AdicCompletion w.val.asIdeal N) := LinearMap.pi (iii46Sc_phiW T N)
  have hΦ : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun x hx =>
      iii46Sc_phi_inj T N hinj x (fun w => congrFun hx w), fun y => ?_⟩
    obtain ⟨x, hx⟩ := iii46Sc_phi_surj T N hinj y
    exact ⟨x, funext hx⟩
  exact ⟨LinearEquiv.ofBijective Φ hΦ⟩

section iii46Sc_Diagrams

open CategoryTheory Limits

private noncomputable def iii46Sc_A (T : Set (HeightOneSpectrum (𝓞 F))) :
    {I : Ideal (𝓞 F) // IsSupportedIn T I} ⥤ Ideal (𝓞 H) :=
  Monotone.functor (f := fun a => a.val.map (algebraMap (𝓞 F) (𝓞 H)))
    (fun _ _ h => Ideal.map_mono h)

private noncomputable def iii46Sc_L (T : Set (HeightOneSpectrum (𝓞 F)))
    (w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) :
    ℕᵒᵈ ⥤ Ideal (𝓞 H) :=
  Monotone.functor (f := fun n : ℕᵒᵈ => w.val.asIdeal ^ (OrderDual.ofDual n + 1))
    (fun _ _ h => Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))

private noncomputable def iii46Sc_a (T : Set (HeightOneSpectrum (𝓞 F)))
    (w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) (n : ℕᵒᵈ) :
    {I : Ideal (𝓞 F) // IsSupportedIn T I} :=
  ⟨(iii46Sc_vOf T w).asIdeal ^ (OrderDual.ofDual n + 1),
    iii46Sc_isSupp_pow (iii46Sc_vOf_mem T w) _⟩

private theorem iii46Sc_a_le (T : Set (HeightOneSpectrum (𝓞 F)))
    (w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) (n : ℕᵒᵈ) :
    (iii46Sc_A (H := H) T).obj (iii46Sc_a T w n) ≤ (iii46Sc_L T w).obj n :=
  iii46Sc_map_pow_le (iii46Sc_vOf_lies T w) _

private theorem iii46Sc_proj_indep (T : Set (HeightOneSpectrum (𝓞 F)))
    (P : CochainComplex (ModuleCat.{0} (𝓞 H)) ℤ) (a a' : {I : Ideal (𝓞 F) // IsSupportedIn T I})
    (J' : Ideal (𝓞 H)) (h : (iii46Sc_A (H := H) T).obj a ≤ J')
    (h' : (iii46Sc_A (H := H) T).obj a' ≤ J') :
    limit.π (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) a ≫ (iii46Sc_E P).map (homOfLE h) =
      limit.π (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) a' ≫ (iii46Sc_E P).map (homOfLE h') := by
  let c : {I : Ideal (𝓞 F) // IsSupportedIn T I} :=
    ⟨a.val * a'.val, iii46Sc_isSupp_mul a.2 a'.2⟩
  have hca : c ≤ a := Ideal.mul_le_left
  have hca' : c ≤ a' := Ideal.mul_le_right
  have e1 := limit.w (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) (homOfLE hca)
  have e2 := limit.w (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) (homOfLE hca')
  rw [← e1, ← e2]
  simp only [Category.assoc, Functor.comp_map, ← Functor.map_comp]
  rfl

private noncomputable def iii46Sc_m (T : Set (HeightOneSpectrum (𝓞 F)))
    (P : CochainComplex (ModuleCat.{0} (𝓞 H)) ℤ) :
    limit (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) ⟶
      ∏ᶜ fun w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal} =>
        limit (iii46Sc_L T w ⋙ iii46Sc_E P) :=
  Pi.lift fun w => limit.lift (iii46Sc_L T w ⋙ iii46Sc_E P)
    { pt := limit (iii46Sc_A (H := H) T ⋙ iii46Sc_E P)
      π :=
        { app := fun n => limit.π _ (iii46Sc_a T w n) ≫
            (iii46Sc_E P).map (homOfLE (iii46Sc_a_le T w n))
          naturality := fun n n' g => by
            have hle : (iii46Sc_A (H := H) T).obj (iii46Sc_a T w n) ≤
                (iii46Sc_L T w).obj n' :=
              (iii46Sc_a_le T w n).trans (leOfHom ((iii46Sc_L T w).map g))
            have := iii46Sc_proj_indep T P (iii46Sc_a T w n) (iii46Sc_a T w n') _ hle
              (iii46Sc_a_le T w n')
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
              Functor.comp_map, ← Category.assoc]
            rw [Category.assoc, ← Functor.map_comp]
            exact this.symm } }

private theorem iii46Sc_m_proj (T : Set (HeightOneSpectrum (𝓞 F)))
    (P : CochainComplex (ModuleCat.{0} (𝓞 H)) ℤ)
    (w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) (n : ℕᵒᵈ) :
    iii46Sc_m T P ≫ Pi.π _ w ≫ limit.π (iii46Sc_L T w ⋙ iii46Sc_E P) n =
      limit.π (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) (iii46Sc_a T w n) ≫
        (iii46Sc_E P).map (homOfLE (iii46Sc_a_le T w n)) := by
  simp only [iii46Sc_m, Pi.lift_comp_π_assoc, limit.lift_π]

private theorem iii46Sc_sub0 {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] (I : Ideal R)
    (z : N ⧸ ((I ^ 0) • (⊤ : Submodule R N))) : z = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [Submodule.Quotient.mk_eq_zero]
  simp only [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
  exact Submodule.mem_top

private theorem iii46Sc_m_apply (T : Set (HeightOneSpectrum (𝓞 F)))
    (P : CochainComplex (ModuleCat.{0} (𝓞 H)) ℤ)
    (w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}) (n : ℕᵒᵈ) (i : ℤ)
    (u : (limit (iii46Sc_A (H := H) T ⋙ iii46Sc_E P)).X i) :
    ((limit.π (iii46Sc_L T w ⋙ iii46Sc_E P) n).f i).hom
        (((Pi.π (fun w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal} =>
          limit (iii46Sc_L T w ⋙ iii46Sc_E P)) w).f i).hom (((iii46Sc_m T P).f i).hom u)) =
      Submodule.factor (Submodule.smul_mono_left (iii46Sc_a_le T w n))
        (((limit.π (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) (iii46Sc_a T w n)).f i).hom u) := by
  have := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (congrArg (fun φ => φ.f i) (iii46Sc_m_proj T P w n))) u
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

private theorem iii46Sc_m_inj (T : Set (HeightOneSpectrum (𝓞 F)))
    (P : CochainComplex (ModuleCat.{0} (𝓞 H)) ℤ) (i : ℤ) :
    Function.Injective ((iii46Sc_m T P).f i).hom := by
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 H)) :=
    FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H)
  rw [injective_iff_map_eq_zero]
  intro u hu
  let sec : iii46Sc_SL (B := 𝓞 H) T (P.X i) :=
    ⟨fun a => ((limit.π (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) a).f i).hom u,
      fun a b hba => LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
        (congrArg (fun φ => φ.f i)
          (limit.w (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) (homOfLE hba)))) u⟩
  have h0 : sec = 0 := by
    refine iii46Sc_phi_inj T (P.X i) hinj sec (fun w => ?_)
    refine Subtype.ext (funext fun k => ?_)
    cases k with
    | zero => exact iii46Sc_sub0 _ _
    | succ n =>
      have := iii46Sc_m_apply T P w (OrderDual.toDual n) i u
      rw [hu, map_zero, map_zero] at this
      exact this.symm
  refine iii46Sc_lim_ext (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) i u 0 (fun a => ?_)
  rw [map_zero]
  exact congrArg (fun z : iii46Sc_SL (B := 𝓞 H) T (P.X i) => z.1 a) h0

private theorem iii46Sc_m_surj (T : Set (HeightOneSpectrum (𝓞 F)))
    (P : CochainComplex (ModuleCat.{0} (𝓞 H)) ℤ) (i : ℤ) :
    Function.Surjective ((iii46Sc_m T P).f i).hom := by
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 H)) :=
    FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H)
  intro y
  let Fam := fun w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal} =>
    limit (iii46Sc_L T w ⋙ iii46Sc_E P)
  let yw := fun w => ((Pi.π Fam w).f i).hom y
  let t := fun w (n : ℕᵒᵈ) => ((limit.π (iii46Sc_L T w ⋙ iii46Sc_E P) n).f i).hom (yw w)
  have ht : ∀ w (n n' : ℕᵒᵈ) (g : n ⟶ n'),
      ((((iii46Sc_L T w ⋙ iii46Sc_E P).map g).f i).hom (t w n)) = t w n' := fun w n n' g =>
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg (fun φ => φ.f i)
      (limit.w (iii46Sc_L T w ⋙ iii46Sc_E P) g))) (yw w)
  let Y : ∀ w : {w : HeightOneSpectrum (𝓞 H) // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal},
      AdicCompletion w.1.asIdeal (P.X i) := fun w =>
    ⟨fun k => match k with
      | 0 => 0
      | n + 1 => t w (OrderDual.toDual n), by
      intro k l hkl
      cases k with
      | zero => exact iii46Sc_sub0 _ _
      | succ n =>
        cases l with
        | zero => omega
        | succ m =>
          exact ht w (OrderDual.toDual m) (OrderDual.toDual n)
            (homOfLE (OrderDual.toDual_le_toDual.mpr (Nat.le_of_succ_le_succ hkl)))⟩
  obtain ⟨xs, hxs⟩ := iii46Sc_phi_surj T (P.X i) hinj Y
  obtain ⟨x, hx⟩ := iii46Sc_lim_surj (iii46Sc_A (H := H) T ⋙ iii46Sc_E P) i (fun a => xs.1 a)
    (fun a a' f => xs.2 a' a (leOfHom f))
  refine ⟨x, ?_⟩
  refine iii46Sc_lim_ext (Discrete.functor Fam) i _ _ (fun ⟨w⟩ => ?_)
  refine iii46Sc_lim_ext (iii46Sc_L T w ⋙ iii46Sc_E P) i _ _ (fun n => ?_)
  have h1 := iii46Sc_m_apply T P w n i x
  rw [hx] at h1
  have h2 := congrArg (fun z : AdicCompletion w.1.asIdeal (P.X i) => z.val (OrderDual.ofDual n + 1)) (hxs w)
  exact h1.trans h2

private theorem iii46Sc_m_isIso (T : Set (HeightOneSpectrum (𝓞 F)))
    (P : CochainComplex (ModuleCat.{0} (𝓞 H)) ℤ) : IsIso (iii46Sc_m T P) := by
  have : ∀ i, IsIso ((iii46Sc_m T P).f i) := fun i => by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨iii46Sc_m_inj T P i, iii46Sc_m_surj T P i⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end iii46Sc_Diagrams

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.2) (`3lt:set`), p. 359. The simultaneous completion at a set
`T` of finite places, **for complexes**: for every complex `K` of `B`-modules, `B = 𝒪_H`, there is a
termwise flat replacement `P ≅ K` in the derived category with quotient complexes `E(J) = P / J P`
(surjective transitions, `J` ranging over the ideals of `B`) such that the limit over the ideals
`𝔞 B`, `𝔞` supported in `T` (ordered by divisibility), is the product over the places `w` of `H`
above `T` of the limits over the powers `𝔭_w^{n+1}`. Since each `B/J` has flat dimension at most one
and both indexing systems have countable cofinal towers, these complex limits compute the derived
limits, `R lim_𝔞 (K ⊗ᴸ_B B/𝔞B) ≃ ∏_{w ∣ T} R lim_n (K ⊗ᴸ_B B/𝔭_w^{n+1})`.

The counterexample to the underived version is `B = ℤ`, `T = {p}`, `K = ℤ[1/p]/ℤ` placed in
degree `0`: every ordinary quotient `K/𝔞K` vanishes, but the derived reductions have `H⁻¹ = K[pⁿ]`,
with limit `ℤ_p` in degree `-1`. -/
theorem derivedCRT (T : Set (HeightOneSpectrum (𝓞 F)))
    (K : CochainComplex (ModuleCat.{0} (𝓞 H)) ℤ) :
    let B := 𝓞 H
    let C := CochainComplex (ModuleCat.{0} B) ℤ
    let I := {a : Ideal (𝓞 F) // IsSupportedIn T a}
    let W := {w : HeightOneSpectrum B // ∃ v ∈ T, w.asIdeal.LiesOver v.asIdeal}
    ∃ (P : C) (_ : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj K)
      (E : Ideal B ⥤ C) (q : (Functor.const (Ideal B)).obj P ⟶ E),
      (∀ i, Module.Flat B (P.X i)) ∧
      (∀ J i, Function.Surjective ((q.app J).f i).hom ∧
        LinearMap.ker ((q.app J).f i).hom = J • (⊤ : Submodule B (P.X i))) ∧
      ∃ (A : I ⥤ Ideal B) (L : W → ℕᵒᵈ ⥤ Ideal B),
        (∀ a, A.obj a = a.val.map (algebraMap (𝓞 F) B)) ∧
        (∀ w n, (L w).obj n = w.val.asIdeal ^ (OrderDual.ofDual n + 1)) ∧
        ∃ e : limit (A ⋙ E) ≅ ∏ᶜ fun w ↦ limit (L w ⋙ E),
          ∀ w n a (h : A.obj a ≤ (L w).obj n),
            e.hom ≫ Pi.π _ w ≫ limit.π (L w ⋙ E) n =
              limit.π (A ⋙ E) a ≫ E.map (homOfLE h) := by
  intro B C I W
  obtain ⟨P, f, hP, hflat, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0, 0} K
  have : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  have := iii46Sc_m_isIso T P
  refine ⟨P, asIso (DerivedCategory.Q.map f), iii46Sc_E P, iii46Sc_q P, hflat,
    fun J i => ⟨Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩, iii46Sc_A T, iii46Sc_L T,
    fun a => rfl, fun w n => rfl, asIso (iii46Sc_m T P), fun w n a h => ?_⟩
  rw [asIso_hom, iii46Sc_m_proj]
  exact iii46Sc_proj_indep T P _ a _ (iii46Sc_a_le T w n) h

end SimultaneousCompletion

end Masullo.ADIII
