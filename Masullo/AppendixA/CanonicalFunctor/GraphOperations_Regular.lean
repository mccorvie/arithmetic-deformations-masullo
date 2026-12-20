module

public import Masullo.AppendixA.CanonicalFunctor.ArithmeticFibreMaps
import Masullo.AppendixA.CanonicalFunctor.GraphOperations_Regular_Imports

/-! Complete, proof of Lemma A.7.2.3, p. 574.
Transfer scalar regularity from the jointly completed toric coefficient ring
to the prime-local envelope. Prime-to-p integer denominators disappear at
each diagonal precision. -/

noncomputable section
namespace Masullo.ADI.Scholze.GraphRegularity
open Masullo.ADII
open Masullo.ADI.Primewise
open TauCeti
open scoped TensorProduct nonZeroDivisors
local notation "S" => Polynomial ℤ

private theorem scalar_denominator {P : Type*} [CommRing P] [Algebra S P] (L : Masullo.ADII.Ambient P)
    (p : Nat.Primes) (s : P) (hs : s ∈ L.denoms p) :
    ∃ t : S, algebraMap S P t = s ∧ t.eval 1 ≠ 0 := by
  let T : Submonoid P :=
    { carrier := {s | ∃ t : S, algebraMap S P t = s ∧ t.eval 1 ≠ 0}
      one_mem' := ⟨1, map_one _, by rw [Polynomial.eval_one]; exact one_ne_zero⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, map_mul _ _ _, by rw [Polynomial.eval_mul]; exact mul_ne_zero ha hb⟩ }
  have H : L.denoms p ≤ T := by
    refine sup_le ?_ ?_
    · rintro _ ⟨n, hn, rfl⟩
      refine ⟨Polynomial.C n, by rw [eq_intCast Polynomial.C, map_intCast]; rfl, ?_⟩
      rw [Polynomial.eval_C]
      exact nonZeroDivisors.ne_zero hn
    · rw [Submonoid.closure_le]
      rintro _ ⟨j, rfl⟩
      have he (t : S) : L.lambda.adams p.val (algebraMap S P t) = algebraMap S P
          (t.comp (Polynomial.X ^ p.val)) := by
        let f := L.special.adamsRingHom p.property.ne_zero
        have hφ : f.comp (algebraMap S P) = (algebraMap S P).comp (Polynomial.compRingHom (Polynomial.X ^ p.val)) := by
          apply Polynomial.ringHom_ext' (RingHom.ext_int _ _)
          simp only [RingHom.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.X_comp, map_pow,
            f, L.special.coe_adamsRingHom, L.adams_q _ p.property.ne_zero]
        exact (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) _).symm.trans
          (RingHom.congr_fun hφ t)
      induction j with
      | zero =>
        refine ⟨qInt p.val, rfl, ?_⟩
        rw [Masullo.ADII.qInt_eq_sum]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
          Finset.sum_const, Finset.card_range, nsmul_one]
        exact Nat.cast_ne_zero.mpr p.property.ne_zero
      | succ j ih =>
        obtain ⟨t, ht, hne⟩ := ih
        refine ⟨t.comp (Polynomial.X ^ p.val), ?_, ?_⟩
        · dsimp only at ht ⊢
          rw [Function.iterate_succ_apply', ← ht, he]
        · rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
          exact hne
  exact H hs

private theorem augS_surj (P : ZPres) : Function.Surjective P.augS := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin P.n) ℤ S
  let f := Algebra.TensorProduct.lTensor («S» := S) S P.ε
  have he : P.augS = f.comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [ZPres.augS, MvPolynomial.aeval_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [show e.symm (MvPolynomial.X i) = (1 : S) ⊗ₜ[ℤ] MvPolynomial.X i from MvPolynomial.algebraTensorAlgEquiv_symm_X ℤ S i]
    rfl
  rw [he]
  exact (Algebra.TensorProduct.map_surjective (AlgHom.id ℤ S) P.ε Function.surjective_id P.surj).comp e.symm.surjective

private theorem idealAt_map (p : Nat.Primes) (P : ZPres) :
    P.idealAt p = P.ideal.map (toSp p P.n).toRingHom := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin P.n) S (Sp p)
  let f := Algebra.TensorProduct.lTensor («S» := Sp p) (Sp p) P.augS
  have he : P.augAt p = f.comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [ZPres.augAt, MvPolynomial.aeval_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [show e.symm (MvPolynomial.X i) = (1 : Sp p) ⊗ₜ[S] MvPolynomial.X i from MvPolynomial.algebraTensorAlgEquiv_symm_X S (Sp p) i]
    rfl
  have hker : P.idealAt p = (RingHom.ker f.toRingHom).map e.toRingHom := by
    rw [ZPres.idealAt, ← Ideal.map_comap_of_surjective e.toRingHom e.surjective (RingHom.ker (P.augAt p).toRingHom), RingHom.comap_ker]
    congr 1
    ext x
    change P.augAt p (e x) = 0 ↔ f x = 0
    rw [(DFunLike.congr_fun he (e x)).trans (congrArg f (e.symm_apply_apply x))]
  rw [hker]
  have h := Algebra.TensorProduct.lTensor_ker (A := Sp p) P.augS (augS_surj P)
  change RingHom.ker f.toRingHom = _ at h
  rw [h]
  change Ideal.map e.toRingHom (Ideal.map (Algebra.TensorProduct.includeRight (R := S) (A := Sp p)).toRingHom
    (RingHom.ker P.augS.toRingHom)) = _
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro x
  change e ((1 : Sp p) ⊗ₜ[S] x) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rfl

private theorem toric_presentation (P : ZPres) :
    ∃ U : ToricPresentation P.n (S ⊗[ℤ] P.R.ring), U.ε = P.augS := by
  let : Algebra.Smooth ℤ P.R.ring := P.R.smooth
  exact ToricPresentation.exists_of_eval inferInstance P.augS (augS_surj P)

section Comparison
variable (p : Nat.Primes) (e : ℕ)
local notation "R₀" => MvPolynomial (Fin e) S
local notation "R₁" => MvPolynomial (Fin e) (Sp p)
local notation "j" => AlgHom.toRingHom (toSp p e)
local notation "M" => Submonoid.map (MvPolynomial.C (σ := Fin e)) (primeToDenoms p)

private theorem toSp_inj : Function.Injective j := by
  apply MvPolynomial.map_injective
  apply IsLocalization.injective («M» := primeToDenoms p) (Sp p)
  intro x hx
  obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p x).mp hx
  apply mem_nonZeroDivisors_of_ne_zero
  intro hz
  exact hn (by rw [Int.cast_eq_zero.mp hz]; exact dvd_zero _)

variable (A0 : Ambient (MvPolynomial (Fin e) S)) (ht : A0.IsToric)
include A0 ht
local notation "L₁" => toricAmbient p e

private theorem adams_toSp (x : R₀) :
    j (A0.lambda.adams p.val x) = (toricAmbient p e).lambda.adams p.val (j x) := by
  let F := A0.special.adamsRingHom p.property.ne_zero
  let G := (toricAmbient p e).special.adamsRingHom p.property.ne_zero
  have hF : (F : R₀ → R₀) = A0.lambda.adams p.val := A0.special.coe_adamsRingHom p.property.ne_zero
  have hG : (G : R₁ → R₁) = (toricAmbient p e).lambda.adams p.val :=
    (toricAmbient p e).special.coe_adamsRingHom p.property.ne_zero
  have he : (j).comp F = G.comp j := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext' (RingHom.ext_int _ _)
      have hq₀ : F (MvPolynomial.C Polynomial.X) = (MvPolynomial.C Polynomial.X : R₀) ^ p.val :=
        (congrFun hF _).trans (A0.adams_q p.val p.property.ne_zero)
      have hq₁ : G (algebraMap S R₁ Polynomial.X) = (algebraMap S R₁ Polynomial.X) ^ p.val :=
        (congrFun hG _).trans ((toricAmbient p e).adams_q p.val p.property.ne_zero)
      change j (F (MvPolynomial.C Polynomial.X)) = G (j (MvPolynomial.C Polynomial.X))
      rw [hq₀, map_pow, show j (MvPolynomial.C Polynomial.X) = algebraMap S R₁ Polynomial.X from (toSp p e).commutes _, hq₁]
    · intro i
      have hx₀ : F (MvPolynomial.X i) = MvPolynomial.X i ^ p.val :=
        (congrFun hF _).trans (ht p i)
      have hx₁ : G (MvPolynomial.X i) = MvPolynomial.X i ^ p.val :=
        (congrFun hG _).trans ((toricAmbient_isLine p e i).adams_eq_pow p.property.ne_zero)
      change j (F (MvPolynomial.X i)) = G (j (MvPolynomial.X i))
      rw [hx₀, map_pow, show j (MvPolynomial.X i) = MvPolynomial.X i from MvPolynomial.map_X _ _, hx₁]
  exact (congrArg j (congrFun hF x)).symm.trans ((RingHom.congr_fun he x).trans (congrFun hG _))

private theorem denoms_toSp : A0.denoms p ≤ ((toricAmbient p e).denoms p).comap j := by
  rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    apply (le_sup_left : _ ≤ (toricAmbient p e).denoms p)
    exact ⟨z, hz, (map_intCast j z).symm⟩
  · rintro _ ⟨n, rfl⟩
    have hc : Function.Semiconj j (A0.lambda.adams p.val) ((toricAmbient p e).lambda.adams p.val) :=
      adams_toSp p e A0 ht
    apply (le_sup_right : _ ≤ (toricAmbient p e).denoms p)
    exact Submonoid.subset_closure ⟨n, by
      rw [← (toSp p e).commutes (qInt p.val)]
      exact (hc.iterate_right n _).symm⟩

local notation "Q₀" => Localization (Ambient.denoms A0 p)
local notation "Q₁" => Localization (Ambient.denoms (toricAmbient p e) p)
local notation "ι₀" => algebraMap R₀ Q₀
local notation "ι₁" => algebraMap R₁ Q₁

private def mapQ : Q₀ →+* Q₁ :=
  IsLocalization.map Q₁ j (denoms_toSp p e A0 ht)

private theorem mapQ_coeff (x : R₀) : mapQ p e A0 ht (ι₀ x) = ι₁ (j x) :=
  IsLocalization.map_eq (denoms_toSp p e A0 ht) x

private theorem mapQ_delta (x : Q₀) :
    mapQ p e A0 ht ((A0.localizationDelta p).delta x) =
      ((toricAmbient p e).localizationDelta p).delta (mapQ p e A0 ht x) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := A0.localizationDelta p
  let := (toricAmbient p e).localizationDelta p
  have hu : IsUnit (p.val : Q₁) := by
    rw [← map_natCast ι₁]
    exact IsLocalization.map_units Q₁ (⟨_, (le_sup_left : _ ≤ (toricAmbient p e).denoms p)
      ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero), Int.cast_natCast _⟩⟩ : (toricAmbient p e).denoms p)
  let f := mapQ p e A0 ht
  apply ((DeltaRing.isDeltaMap_iff_comp_frobenius hu.isRegular f).mpr ?_).map_delta
  apply IsLocalization.ringHom_ext (A0.denoms p)
  apply RingHom.ext
  intro a
  let := A0.deltaRing p
  let := (toricAmbient p e).deltaRing p
  change mapQ p e A0 ht (DeltaRing.frobenius p.val Q₀ (ι₀ a)) =
    DeltaRing.frobenius p.val Q₁ (mapQ p e A0 ht (ι₀ a))
  rw [← (A0.localizationCoeff_isDeltaMap p).map_frobenius,
    mapQ_coeff, mapQ_coeff, ← ((toricAmbient p e).localizationCoeff_isDeltaMap p).map_frobenius,
    A0.frobenius_deltaRing, (toricAmbient p e).frobenius_deltaRing, adams_toSp p e A0 ht]

private theorem mapQ_fraction (x : R₀) :
    mapQ p e A0 ht (A0.fraction p x) = (toricAmbient p e).fraction p (j x) := by
  rw [Ambient.fraction, Ambient.fraction, Localization.mk_eq_mk', Localization.mk_eq_mk', mapQ,
    IsLocalization.map_mk']
  congr 1
  · exact adams_toSp p e A0 ht x
  · apply Subtype.ext
    exact (toSp p e).commutes (qInt p.val)

local notation "E₀[" J "]" => Ambient.Ef A0 J p
local notation "E₁[" J "]" => envelopeAlg p (Ideal.map j J)

private theorem mapQ_iterate (x : R₀) (n : ℕ) :
    mapQ p e A0 ht (A0.fractionIterate p x n) =
      (toricAmbient p e).fractionIterate p (j x) n := by
  induction n with
  | zero => exact mapQ_fraction p e A0 ht x
  | succ n ih =>
    rw [Ambient.fractionIterate, Ambient.fractionIterate, Function.iterate_succ_apply',
      Function.iterate_succ_apply', mapQ_delta]
    exact congrArg ((toricAmbient p e).localizationDelta p).delta ih

private theorem env_mem (J : Ideal R₀) (x : E₀[J]) : mapQ p e A0 ht x.val ∈ E₁[J] := by
  refine Algebra.adjoin_induction (x := x.val) ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨y, hy, n, rfl⟩
    rw [mapQ_iterate, envelopeAlg_eq_adjoin]
    exact Algebra.subset_adjoin ⟨j y, Ideal.mem_map_of_mem _ hy, n, rfl⟩
  · intro y
    rw [mapQ_coeff]
    exact (E₁[J]).algebraMap_mem _
  · intro y z _ _ hy hz
    rw [(mapQ p e A0 ht).map_add]
    exact (E₁[J]).add_mem hy hz
  · intro y z _ _ hy hz
    rw [(mapQ p e A0 ht).map_mul]
    exact (E₁[J]).mul_mem hy hz

private def envMap (J : Ideal R₀) : E₀[J] →+* E₁[J] :=
  ((mapQ p e A0 ht).comp (E₀[J]).val.toRingHom).codRestrict (E₁[J]).toSubring (env_mem p e A0 ht J)

private theorem envMap_coeff (J : Ideal R₀) (x : R₀) :
    envMap p e A0 ht J (algebraMap R₀ (E₀[J]) x) = algebraMap R₁ (E₁[J]) (j x) :=
  Subtype.ext (mapQ_coeff p e A0 ht x)

private theorem envMap_rep (J : Ideal R₀) (x : E₁[J]) :
    ∃ n : ℤ, ¬ (p.val : ℤ) ∣ n ∧ ∃ y : E₀[J], (n : E₁[J]) * x = envMap p e A0 ht J y := by
  let k := mapQ p e A0 ht
  let I : Ideal R₁ := J.map j
  let T : Set Q₁ := {z | ∃ n : ℤ, ¬ (p.val : ℤ) ∣ n ∧ ∃ y : E₀[J], (n : Q₁) * z = k y.val}
  have hp : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  have hmul : ∀ n m : ℤ, ¬ (p.val : ℤ) ∣ n → ¬ (p.val : ℤ) ∣ m → ¬ (p.val : ℤ) ∣ n*m :=
    fun n m hn hm hd => (hp.dvd_or_dvd hd).elim hn hm
  have hgen : Ideal.span (j '' (J : Set R₀)) = I := by
    rw [← Ideal.map_span, Ideal.span_eq]
  have hx : x.val ∈ Algebra.adjoin R₁ {z | ∃ y ∈ j '' (J : Set R₀), ∃ n,
      ((toricAmbient p e).localizationDelta p).delta^[n] ((toricAmbient p e).fraction p y) = z} := by
    rw [envelopeAlg_of_span p I _ hgen]
    exact x.property
  have hx' : x.val ∈ T := by
    refine Algebra.adjoin_induction (p := fun z _ => z ∈ T) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, n, rfl⟩
      refine ⟨1, fun hd => hp.not_isUnit (isUnit_of_dvd_one hd), (A0.fractionGenerator J p y hy n), ?_⟩
      rw [Int.cast_one, one_mul]
      exact (mapQ_iterate p e A0 ht y n).symm
    · intro b
      let : Algebra R₀ R₁ := MvPolynomial.algebraMvPolynomial
      have : IsLocalization M R₁ := MvPolynomial.isLocalization _ _
      obtain ⟨⟨c,s⟩, hs⟩ := IsLocalization.surj M b
      obtain ⟨t, ht', hs'⟩ := s.property
      obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p t).mp ht'
      have he : (n : R₁) * b = j c := by
        change b * j s.val = j c at hs
        rw [← hs', show MvPolynomial.C (n : S) = (n : R₀) from map_intCast MvPolynomial.C n,
          map_intCast, mul_comm] at hs
        exact hs
      refine ⟨n, hn, algebraMap R₀ (E₀[J]) c, ?_⟩
      rw [Subalgebra.coe_algebraMap, mapQ_coeff, ← map_intCast ι₁, ← map_mul, he]
    · intro y z _ _ hy hz
      obtain ⟨n, hn, y₀, hy₀⟩ := hy
      obtain ⟨m, hm, z₀, hz₀⟩ := hz
      refine ⟨n*m, hmul _ _ hn hm, (m : E₀[J]) * y₀ + (n : E₀[J]) * z₀, ?_⟩
      change ((n*m : ℤ) : Q₁) * (y+z) = k ((m : Q₀) * y₀.val + (n : Q₀) * z₀.val)
      rw [k.map_add, k.map_mul, k.map_mul, map_intCast, map_intCast, ← hy₀, ← hz₀, Int.cast_mul]
      ring
    · intro y z _ _ hy hz
      obtain ⟨n, hn, y₀, hy₀⟩ := hy
      obtain ⟨m, hm, z₀, hz₀⟩ := hz
      refine ⟨n*m, hmul _ _ hn hm, y₀*z₀, ?_⟩
      rw [Subalgebra.coe_mul, k.map_mul, ← hy₀, ← hz₀, Int.cast_mul]
      ring
  obtain ⟨n, hn, y, hy⟩ := hx'
  exact ⟨n, hn, y, Subtype.ext hy⟩

omit A0 ht in
private theorem Q1_inj : Function.Injective ι₁ := by
  have hS : primeToDenoms p ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p x).mp hx
    exact mem_nonZeroDivisors_of_ne_zero (fun hz => hn (by rw [Int.cast_eq_zero.mp hz]; exact dvd_zero _))
  let : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hS
  apply IsLocalization.injective («M» := (toricAmbient p e).denoms p) Q₁
  intro s hs
  obtain ⟨t, ht, hne⟩ := scalar_denominator (toricAmbient p e) p s hs
  rw [← ht]
  apply mem_nonZeroDivisors_of_ne_zero
  intro hz
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.C_eq_zero] at hz
  have hz' := (IsLocalization.injective (Sp p) hS) (hz.trans (map_zero (algebraMap S (Sp p))).symm)
  exact hne (by rw [hz', Polynomial.eval_zero])

private theorem mapQ_inj : Function.Injective (mapQ p e A0 ht) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (A0.denoms p) _).mpr
  intro x y
  constructor
  · exact congrArg _
  · rw [mapQ_coeff, mapQ_coeff]
    intro hxy
    exact congrArg ι₀ ((toSp_inj p e) ((Q1_inj p e) hxy))

private theorem envMap_inj (J : Ideal R₀) : Function.Injective (envMap p e A0 ht J) := by
  intro x y hxy
  apply Subtype.ext
  apply mapQ_inj p e A0 ht
  exact congrArg Subtype.val hxy

end Comparison

private theorem rect_int_unit (p : Nat.Primes) {A : Type*} [CommRing A] [Algebra S A]
    (n : ℕ) (m : ℤ) (hm : ¬ (p.val : ℤ) ∣ m) : IsUnit (m : A ⧸ rectIdeal p A n n) := by
  let π := Ideal.Quotient.mk (rectIdeal p A n n)
  let Q := A ⧸ rectIdeal p A n n
  have hp := Nat.prime_iff_prime_int.mp p.property
  have hc : IsCoprime m ((p.val : ℤ)^n) := ((hp.coprime_iff_not_dvd.mpr hm).symm).pow_right
  have hc' := hc.map (Int.castRingHom Q)
  obtain ⟨a,b,hab⟩ := hc'
  have hz : (p.val : Q)^n = 0 := by
    rw [← map_natCast π, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  change a * (m : Q) + b * (((p.val : ℤ)^n : ℤ) : Q) = 1 at hab
  rw [Int.cast_pow, Int.cast_natCast, hz, mul_zero, add_zero] at hab
  exact isUnit_iff_exists_inv.mpr ⟨a, (mul_comm _ _).trans hab⟩

private theorem rect_bijective (p : Nat.Primes) {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (f : A →+* B) (hf : Function.Injective f)
    (hF : f (algebraMap S A h) = algebraMap S B h)
    (hsurj : ∀ x : B, ∃ m : ℤ, ¬ (p.val : ℤ) ∣ m ∧ ∃ y : A, (m : B) * x = f y)
    (n : ℕ) : Function.Bijective (Ideal.quotientMap (rectIdeal p B n n) f (rectIdeal_le_comap p A f hF n n)) := by
  let Q := Ideal.quotientMap (rectIdeal p B n n) f (rectIdeal_le_comap p A f hF n n)
  let πA := Ideal.Quotient.mk (rectIdeal p A n n)
  let πB := Ideal.Quotient.mk (rectIdeal p B n n)
  have hQ (a : A) : Q (πA a) = πB (f a) := rfl
  constructor
  · apply (injective_iff_map_eq_zero Q).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hQ, Ideal.Quotient.eq_zero_iff_mem, rectIdeal, Ideal.mem_span_pair] at hx
    obtain ⟨u,v,huv⟩ := hx
    obtain ⟨m,hm,u₀,hu⟩ := hsurj u
    obtain ⟨k,hk,v₀,hv⟩ := hsurj v
    have he : f (((m*k : ℤ) : A)*y) = f ((k : A)*u₀*(p.val : A)^n + (m : A)*v₀*(algebraMap S A h)^n) := by
      rw [map_mul, map_intCast, Int.cast_mul, ← huv, map_add, map_mul, map_mul, map_mul, map_mul,
        map_intCast, map_intCast, map_pow, map_pow, map_natCast, hF, ← hu, ← hv]
      ring
    have hmem : ((m*k : ℤ) : A)*y ∈ rectIdeal p A n n := by
      rw [hf he, rectIdeal, Ideal.mem_span_pair]
      exact ⟨(k : A)*u₀, (m : A)*v₀, rfl⟩
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_mul, map_intCast, Int.cast_mul] at hz
    have hu := (rect_int_unit p (A := A) n m hm).mul (rect_int_unit p (A := A) n k hk)
    exact hu.mul_left_cancel (hz.trans (mul_zero _).symm)
  · intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨m,hm,y,hy⟩ := hsurj b
    let u := (rect_int_unit p (A := A) n m hm).unit
    let v := (rect_int_unit p (A := B) n m hm).unit
    have huv : Units.map Q.toMonoidHom u = v := by
      apply Units.ext
      change Q (u : _) = (v : _)
      rw [IsUnit.unit_spec, IsUnit.unit_spec, map_intCast]
    refine ⟨(u⁻¹ : _) * πA y, ?_⟩
    rw [Q.map_mul, hQ]
    have he : Q ((u⁻¹ : _ˣ) : _) = ((v⁻¹ : _ˣ) : _) := by
      change (Units.map Q.toMonoidHom u⁻¹).val = _
      rw [map_inv, huv]
    rw [he, ← hy, πB.map_mul, map_intCast, ← (rect_int_unit p (A := B) n m hm).unit_spec, ← mul_assoc, Units.inv_mul, one_mul]

section
variable {A B : Type*} [CommRing A] [CommRing B]
private theorem map_bijective (F : Masullo.System A) (G : Masullo.System B) (f : A →+* B)
    (h : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (hb : ∀ n, Function.Bijective (Ideal.quotientMap (G.level n) f (h n))) :
    Function.Bijective (F.map G f id monotone_id h) := by
  refine ⟨fun x y hxy => Subtype.ext (funext fun n => (hb n).1 ?_), fun y => ?_⟩
  · exact congrFun (congrArg Subtype.val hxy) n
  · choose x hx using fun n => (hb n).2 (y.val n)
    have hmem : (x : ∀ n, A ⧸ F.level n) ∈ F.limit := by
      unfold Masullo.System.limit
      rw [TauCeti.mem_ringTowerLimit]
      intro n
      apply (hb n).1
      rw [hx n, ← G.compat y (Nat.le_succ n), ← hx (n + 1)]
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x (n + 1))
      rw [← hb]
      rfl
    exact ⟨⟨x, hmem⟩, Subtype.ext (funext hx)⟩

end

open Masullo.ADII.Scholze Masullo.ADII.Affine

section Transfer

-- A retraction into each rectangular quotient detects zero in the diagonal
-- limit. We only need injectivity into the joint completion.
private theorem completion_injection (p : Nat.Primes) {A B : Type} [CommRing A] [CommRing B]
    [Algebra S A] (f : A →+* B) (I : Ideal B)
    (hi : I = Ideal.span {(p.val : B), f (algebraMap S A h)})
    (he : ∀ n, ∃ g : B →+* A ⧸ rectIdeal p A n n,
      ∀ x, g (f x) = Ideal.Quotient.mk _ x) :
    ∃ F : (diagSystem p A).limit →+* AdicCompletion I B,
      Function.Injective F ∧ ∀ x, F ((diagSystem p A).of x) = algebraMap B _ (f x) := by
  let T := diagSystem p A
  have hm (n : ℕ) : T.level n ≤ (I ^ n).comap f := by
    change rectIdeal p A n n ≤ _
    rw [rectIdeal, Ideal.span_le, hi]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, map_natCast]
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_pow]
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) n
  let π (n : ℕ) : T.limit →+* A ⧸ T.level n := (Pi.evalRingHom _ n).comp T.limit.subtype
  let L (n : ℕ) := (Ideal.quotientMap _ f (hm n)).comp (π n)
  have hl (n : ℕ) (x : T.limit) (a : A) (ha : Ideal.Quotient.mk _ a = x.val n) :
      L n x = Ideal.Quotient.mk _ (f a) := by
    change Ideal.quotientMap _ f (hm n) (x.val n) = _
    rw [← ha, Ideal.quotientMap_mk]
  have hc {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow I hmn).comp (L n) = L m := by
    apply RingHom.ext
    intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    have hma : Ideal.Quotient.mk _ a = x.val m := by
      rw [← T.compat x hmn, ← ha]
      rfl
    rw [RingHom.comp_apply, hl n x a ha, hl m x a hma]
    rfl
  let F := AdicCompletion.liftRingHom I L hc
  have hev (n : ℕ) (x : T.limit) : AdicCompletion.evalₐ I n (F x) = L n x :=
    AdicCompletion.evalₐ_liftRingHom I L hc n x
  refine ⟨F, (injective_iff_map_eq_zero F).mpr ?_, fun x => ?_⟩
  · intro x hx
    refine Subtype.ext (funext fun n => ?_)
    obtain ⟨g, hg⟩ := he n
    have hp : IsNilpotent (p.val : A ⧸ rectIdeal p A n n) := by
      refine ⟨n, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have ht : IsNilpotent (g (f (algebraMap S A h))) := by
      rw [hg]
      refine ⟨n, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    obtain ⟨k, hk⟩ := PrimeAction.kills_power p _ g hp ht
    rw [← hi] at hk
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+k))
    have hka : Ideal.Quotient.mk _ a = x.val k := by
      rw [← T.compat x (Nat.le_add_left k n), ← ha]
      rfl
    have hz : f a ∈ I ^ k := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [← hl k x a hka, ← hev, hx, map_zero])
    have hn : x.val n = Ideal.Quotient.mk _ a := by
      rw [← T.compat x (Nat.le_add_right n k), ← ha]
      rfl
    exact hn.trans ((hg a).symm.trans (hk hz))
  · refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [hev, hl n _ x rfl, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
      AdicCompletion.evalₐ_of]

variable (p : Nat.Primes) {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
local notation "P[" n "]" => MvPolynomial (Fin n) S

private theorem toric_regular (U : ToricPresentation e R) (s : S) (hs : s.eval 1 ≠ 0) :
    let A := U.Ef U.J p
    Function.Injective (((diagSystem p A).of (algebraMap S A s)) * ·) := by
  let A := U.Ef U.J p
  let f : A →+* coefficient U := PrimeAction.includeAt U p
  let I := primeIdeal p (coefficient U)
  have hi : I = Ideal.span {(p.val : coefficient U), f (algebraMap S A h)} := by
    have hh : f (algebraMap S A h) = parameter (coefficient U) :=
      PrimeAction.includeAt_scalar U p h
    rw [hh]
    rfl
  have he (n : ℕ) : ∃ g : coefficient U →+* A ⧸ rectIdeal p A n n,
      ∀ x, g (f x) = Ideal.Quotient.mk _ x := by
    let π := Ideal.Quotient.mk (rectIdeal p A n n)
    apply PrimeAction.extendAt U p π
    · refine ⟨n, ?_⟩
      rw [← map_natCast π, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · refine ⟨n, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨F, hinj, hF⟩ := completion_injection p f I hi he
  have hscalar : F ((diagSystem p A).of (algebraMap S A s)) =
      PrimeAction.toricPolynomial U p (MvPolynomial.C s) := by
    rw [hF]
    exact PrimeAction.toricUnit_includeAt_polynomial U p _
  dsimp only
  intro x y hxy
  apply hinj
  apply PrimeAction.toric_scalar_regular U p s hs
  rw [← hscalar]
  exact (F.map_mul _ x).symm.trans ((congrArg F hxy).trans (F.map_mul _ y))

private theorem local_regular (U : ToricPresentation e R) (s : S) (hs : s.eval 1 ≠ 0) :
    IsRegular (algebraMap S (envelopeComplete p (U.J.map (toSp p e).toRingHom)) s) := by
  let A := U.Ef U.J p
  let B := envelopeAlg p (U.J.map (toSp p e).toRingHom)
  let f : A →+* B := envMap p e U.toAmbient U.toric U.J
  have hf (t : S) : f (algebraMap S A t) = algebraMap S B t := by
    rw [IsScalarTower.algebraMap_apply S P[e] A]
    exact (envMap_coeff p e U.toAmbient U.toric U.J _).trans
      (congrArg (algebraMap _ B) ((toSp p e).commutes t))
  let X := diagSystem p A
  let Y := diagSystem p B
  let ht (n : ℕ) := rectIdeal_le_comap p A f (hf h) n n
  let F := X.map Y f id monotone_id ht
  have hb : Function.Bijective F := map_bijective X Y f ht (rect_bijective p f
    (envMap_inj p e U.toAmbient U.toric U.J) (hf h) (envMap_rep p e U.toAmbient U.toric U.J))
  have hscalar : F (X.of (algebraMap S A s)) = Y.of (algebraMap S B s) :=
    (X.map_of Y f id monotone_id ht _).trans (congrArg Y.of (hf s))
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  obtain ⟨a, rfl⟩ := hb.2 x
  obtain ⟨b, rfl⟩ := hb.2 y
  apply congrArg F
  apply toric_regular p U s hs
  apply hb.1
  rw [F.map_mul, F.map_mul, hscalar]
  exact hxy

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574. A scalar with nonzero value at one
can be cancelled in the completed envelope of a constant presentation. -/
private theorem regular_scalar (P : ZPres) (s : S) (hs : s.eval 1 ≠ 0) :
    IsRegular (algebraMap S (envelopeComplete p (P.idealAt p)) s) := by
  obtain ⟨U, hU⟩ := toric_presentation P
  have he : U.J = P.ideal := congrArg (fun f => RingHom.ker (AlgHom.toRingHom f)) hU
  rw [idealAt_map, ← he]
  exact local_regular p U s hs

end Transfer
section Extensionality
private def proj (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p))) (n : ℕ) :
    envelopeComplete p I →+* envelopeAlg p I ⧸ rectIdeal p (envelopeAlg p I) n n :=
  { toFun := fun x => x.val n
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }

private theorem proj_ker (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p))) (n : ℕ) :
    RingHom.ker (proj p I n) = rectIdeal p (envelopeComplete p I) n n := by
  have he : (hPrecToRect p I n n).comp (completeToHPrec p I n) = proj p I n := by
    apply RingHom.ext
    intro x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (n+n))
    change Ideal.quotientMap _ (RingHom.id _) (rectIdeal_anti p (envelopeAlg p I) (Nat.le_add_right n n) (Nat.le_add_left n n)) (x.val (n+n)) = x.val n
    rw [← hy]
    change Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n n) y = x.val n
    have hc := (diagSystem p (envelopeAlg p I)).compat x (Nat.le_add_right n n)
    rw [← hy] at hc
    exact hc
  rw [← he]
  exact (KoszulReduction.rect p I n n).2

private theorem additive_dense (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (F G : envelopeComplete p I →+ envelopeComplete p I')
    (hF : ∀ n x, x.val n = 0 → (F x).val n = 0)
    (hG : ∀ n x, x.val n = 0 → (G x).val n = 0)
    (hFG : ∀ y, F ((diagSystem p (envelopeAlg p I)).of y) = G ((diagSystem p (envelopeAlg p I)).of y)) : F = G := by
  apply AddMonoidHom.ext
  intro x
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  let z : envelopeComplete p I := (diagSystem p (envelopeAlg p I)).of y
  have hz : (x-z).val n = 0 := by
    change x.val n - Ideal.Quotient.mk _ y = 0
    rw [hy, sub_self]
  have h1 := hF n _ hz
  have h2 := hG n _ hz
  rw [map_sub] at h1 h2
  change (F x).val n - (F z).val n = 0 at h1
  change (G x).val n - (G z).val n = 0 at h2
  rw [sub_eq_zero] at h1 h2
  exact h1.trans ((congrArg (fun w : envelopeComplete p I' => w.val n) (hFG y)).trans h2.symm)

private theorem additive_fraction_ext (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (F G : envelopeComplete p I →+ envelopeComplete p I') (H : S →+* envelopeComplete p I')
    (hF : ∀ n x, x.val n = 0 → (F x).val n = 0)
    (hG : ∀ n x, x.val n = 0 → (G x).val n = 0)
    (hFs : ∀ s x, F (algebraMap S (envelopeComplete p I) s * x) = H s * F x)
    (hGs : ∀ s x, G (algebraMap S (envelopeComplete p I) s * x) = H s * G x)
    (hreg : ∀ s, s.eval 1 ≠ 0 → IsRegular (H s))
    (hpoly : ∀ y : MvPolynomial (Fin e) (Sp p),
      F ((diagSystem p (envelopeAlg p I)).of (algebraMap _ (envelopeAlg p I) y)) =
      G ((diagSystem p (envelopeAlg p I)).of (algebraMap _ (envelopeAlg p I) y))) : F = G := by
  apply additive_dense p I I' F G hF hG
  intro x
  let R := MvPolynomial (Fin e) (Sp p)
  let E := envelopeAlg p I
  let L := Localization ((toricAmbient p e).denoms p)
  let ι : E →+* envelopeComplete p I := (diagSystem p E).of
  obtain ⟨⟨a,s⟩, hs⟩ := IsLocalization.surj ((toricAmbient p e).denoms p) (x.val : L)
  obtain ⟨t, ht, htne⟩ := scalar_denominator (toricAmbient p e) p s.val s.property
  have hclear : algebraMap S E t * x = algebraMap R E a := by
    apply Subtype.ext
    rw [IsScalarTower.algebraMap_apply S R E, ht, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      Subalgebra.coe_algebraMap, mul_comm]
    exact hs
  have h1 := congrArg (fun z : E => F (ι z)) hclear
  have h2 := congrArg (fun z : E => G (ι z)) hclear
  change F (ι (algebraMap S E t * x)) = _ at h1
  change G (ι (algebraMap S E t * x)) = _ at h2
  rw [ι.map_mul, show ι (algebraMap S E t) = algebraMap S (envelopeComplete p I) t from rfl, hFs] at h1
  rw [ι.map_mul, show ι (algebraMap S E t) = algebraMap S (envelopeComplete p I) t from rfl, hGs] at h2
  exact (hreg t htne).left (h1.trans ((hpoly a).trans h2.symm))

local notation "E[" p "," P "]" => envelopeComplete p (ZPres.idealAt p P)
local notation "R[" p "," P "]" => MvPolynomial (Fin (ZPres.n P)) (Sp p)
/-- The polynomial coordinates in a completed constant graph. -/
@[expose] public def polynomial (p : Nat.Primes) (P : ZPres) : R[p,P] →+* E[p,P] :=
  (diagSystem p (envelopeAlg p (P.idealAt p))).of.comp
    (algebraMap R[p,P] (envelopeAlg p (P.idealAt p)))

local notation "ι[" p "," P "]" => polynomial p P

variable (p : Nat.Primes) (P P' : ZPres)

private theorem preserves_diag (F : E[p,P] →+ E[p,P']) (H : S →+* E[p,P'])
    (hh : algebraMap S E[p,P'] h ∣ H h)
    (hs : ∀ s x, F (algebraMap S E[p,P] s * x) = H s * F x)
    (n : ℕ) (x : E[p,P]) (hx : x.val n = 0) : (F x).val n = 0 := by
  have hmem : x ∈ RingHom.ker (proj p (P.idealAt p) n) := hx
  rw [proj_ker, rectIdeal, Ideal.mem_span_pair] at hmem
  obtain ⟨u, v, huv⟩ := hmem
  suffices hmem' : F x ∈ rectIdeal p E[p,P'] n n by
    rw [← proj_ker] at hmem'
    exact hmem'
  obtain ⟨w, hw⟩ := hh
  rw [rectIdeal, Ideal.mem_span_pair]
  refine ⟨F u, F v * w ^ n, ?_⟩
  rw [← huv, map_add, mul_comm u, mul_comm v, ← map_natCast (algebraMap S E[p,P]),
    ← map_pow (algebraMap S E[p,P]), ← map_pow (algebraMap S E[p,P]), hs, hs,
    H.map_pow, H.map_pow, map_natCast, hw, mul_pow]
  ring

-- Clear the prime-to-p denominator in a monomial coefficient.
private theorem monomial_clear (m : Fin P.n →₀ ℕ) (c : Sp p) :
    ∃ s t : S, s.eval 1 ≠ 0 ∧
      algebraMap S E[p,P] s * ι[p,P] (MvPolynomial.monomial m c) =
        algebraMap S E[p,P] t * ι[p,P] (MvPolynomial.monomial m 1) := by
  obtain ⟨⟨t, s⟩, ht⟩ := IsLocalization.surj (primeToDenoms p) c
  obtain ⟨n, hn, he⟩ := (mem_primeToDenoms p s.val).mp s.property
  refine ⟨s.val, t, ?_, ?_⟩
  · rw [← he, Polynomial.eval_intCast]
    exact fun h0 => hn (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  · let j : R[p,P] →+* E[p,P] := ι[p,P]
    have hj (a : S) : algebraMap S E[p,P] a = j (MvPolynomial.C (algebraMap S (Sp p) a)) := rfl
    rw [hj, hj, ← j.map_mul, ← j.map_mul, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
      mul_one, mul_comm _ c, ht]

/-- Paper: Complete proof of Lemma A.7.2.3, p. 574. Semilinear additive maps with
a common scalar action preserving (h) agree if they agree on pure monomials.
The proof clears denominators before passing to diagonal residues. -/
public theorem semilinear_ext (F G : E[p,P] →+ E[p,P']) (σ : E[p,P'] ≃+* E[p,P'])
    (hh : algebraMap S E[p,P'] h ∣ σ (algebraMap S E[p,P'] h))
    (hf : ∀ s x, F (algebraMap S E[p,P] s * x) = σ (algebraMap S E[p,P'] s) * F x)
    (hg : ∀ s x, G (algebraMap S E[p,P] s * x) = σ (algebraMap S E[p,P'] s) * G x)
    (hm : ∀ m, F (ι[p,P] (MvPolynomial.monomial m 1)) =
      G (ι[p,P] (MvPolynomial.monomial m 1))) : F = G := by
  let H := σ.toRingHom.comp (algebraMap S E[p,P'])
  have hr (s : S) (hs : s.eval 1 ≠ 0) : IsRegular (H s) := by
    apply isLeftRegular_iff_isRegular.mp
    intro x y hxy
    obtain ⟨x, rfl⟩ := σ.surjective x
    obtain ⟨y, rfl⟩ := σ.surjective y
    apply congrArg σ
    apply (regular_scalar p P' s hs).left
    apply σ.injective
    rw [σ.map_mul, σ.map_mul]
    exact hxy
  refine additive_fraction_ext p (P.idealAt p) (P'.idealAt p) F G H
    (preserves_diag p P P' F H hh hf) (preserves_diag p P P' G H hh hg) hf hg hr ?_
  intro y
  change F (ι[p,P] y) = G (ι[p,P] y)
  induction y using MvPolynomial.induction_on' with
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | monomial m c =>
    obtain ⟨s, t, hs, he⟩ := monomial_clear p P m c
    apply (hr s hs).left
    change σ (algebraMap S E[p,P'] s) * _ = σ (algebraMap S E[p,P'] s) * _
    rw [← hf, ← hg, he, hf, hg, hm]

end Extensionality
end Masullo.ADI.Scholze.GraphRegularity
