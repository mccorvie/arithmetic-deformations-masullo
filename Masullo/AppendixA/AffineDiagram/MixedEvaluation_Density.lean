module

public import Masullo.AppendixA.AffineDiagram.MixedModule
import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Density_Imports

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Approximation by polynomial coefficients after clearing denominators.
The two input filtrations give compatible representatives at each rectangular level,
including after localization at the diagonal lift.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Pₚ[" p "," n "]" => MvPolynomial (Fin n) (Sp p)

open scoped Pointwise

section
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
  {K : ℕ → Submodule A M}

private theorem factor_val {hK : Antitone K} (x : System.sections K hK) {a b : ℕ} (hab : a ≤ b) :
    Submodule.factor (hK hab) (x.val b) = x.val a := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val a)
    rw [← hv, Submodule.factor_mk]
  | succ b hab ih =>
    rw [← ih, ← x.2 b, Submodule.factor_comp_apply]

private def series (hK : Antitone K) (u : ℕ → M) (hu : ∀ n, u n ∈ K n) :
    System.sections K hK :=
  ⟨fun n ↦ (K n).mkQ (∑ i ∈ Finset.range n, u i), fun n ↦ by
    rw [Submodule.factor_mk, Finset.sum_range_succ, map_add,
      show (K n).mkQ (u n) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (hu n), add_zero]⟩

-- Split successive differences before summing them. This ensures the two
-- divided series are themselves convergent for the original filtration.
private theorem dense_of_shrink {hK : Antitone K} (x : System.sections K hK) (c d : A)
    (l : ℕ → ℕ) (hl : ∀ n, n ≤ l n) (hmono : ∀ n, l n ≤ l (n+1))
    (h : ∀ n, K (l n) ≤ c • K n ⊔ d • K n) :
    ∃ (b : M) (y z : System.sections K hK), ∀ n,
      x.val n = (K n).mkQ b + c • y.val n + d • z.val n := by
  choose w hw using fun n ↦ (K (l n)).mkQ_surjective (x.val (l n))
  have step (n) : ∃ u ∈ K n, ∃ v ∈ K n, w (n+1) - w n = c • u + d • v := by
    have hmem : w (n+1) - w n ∈ K (l n) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
        sub_eq_zero, hw n, ← factor_val x (hmono n), ← hw, Submodule.factor_mk]
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp (h n hmem)
    obtain ⟨u, hu', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨v, hv', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    exact ⟨u, hu', v, hv', he.symm⟩
  choose u hu v hv he using step
  refine ⟨w 0, series hK u hu, series hK v hv, fun n ↦ ?_⟩
  have hw' : w n = w 0 + c • (∑ i ∈ Finset.range n, u i) + d • (∑ i ∈ Finset.range n, v i) := by
    rw [Finset.smul_sum, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
    simp only [← he, Finset.sum_range_sub, add_sub_cancel]
  rw [← factor_val x (hl n), ← hw n, Submodule.factor_mk, hw', map_add, map_add, map_smul, map_smul]
  rfl
end

section
open Masullo.ADII (d)
private theorem qInt_eval_one (a : ℕ) : (qInt a).eval 1 = (a : ℤ) := by
  simp only [Masullo.ADII.qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]

private theorem qInt_dvd_multiple (a b : ℕ) : qInt a ∣ qInt (a * b) := by
  let c := TauCeti.QCrys.qInteger (Polynomial.X ^ a : S) b
  refine ⟨c, ?_⟩
  have hh : h ≠ 0 := by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hbase (n : ℕ) : qInt n * h = Polynomial.X ^ n - 1 := by
    rw [Masullo.ADII.qInt_eq_sum, h]
    exact geom_sum_mul _ _
  apply mul_right_cancel₀ hh
  rw [mul_right_comm, hbase, hbase, mul_comm _ c]
  symm
  rw [pow_mul]
  exact TauCeti.QCrys.qInteger_mul_sub_one _ _

private theorem factorial_dvd {n k : ℕ} (hnk : n ≤ k) : d n ∣ d k := by
  simp only [Masullo.ADII.d_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hnk)

private theorem tail_dvd (n a m : ℕ) (ha : 0 < a) :
    d n * qInt a ^ m ∣ d ((n + m) * a) := by
  induction m with
  | zero => rw [pow_zero, mul_one]; exact factorial_dvd (Nat.le_mul_of_pos_right _ ha)
  | succ m ih =>
    have ht := Nat.mul_pos (Nat.succ_pos (n+m)) ha
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have hle : (n+m)*a ≤ k := by rw [Nat.succ_mul] at hk; omega
    have hs : d ((n + m.succ)*a) = d k * qInt ((n+m).succ*a) := by
      rw [Nat.add_succ, hk, ADII.d_eq_prod, Finset.prod_range_succ, ← ADII.d_eq_prod]
    rw [hs, pow_succ, ← mul_assoc]
    exact mul_dvd_mul (ih.trans (factorial_dvd hle))
      (by rw [Nat.mul_comm]; exact qInt_dvd_multiple _ _)

variable {A B : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    (U : Presentation A B) (p : Nat.Primes) (m a : ℕ)

private theorem tail_mem (n : ℕ) :
    ∃ c ∈ rectIdeal p A a m, algebraMap S A (d ((n + m) * p.val ^ a)) =
      c * algebraMap S A (d n) := by
  obtain ⟨w, hw⟩ := tail_dvd n (p.val ^ a) m (pow_pos p.property.pos _)
  have hd : h ∣ qInt (p.val ^ a) - ((p.val ^ a : ℕ) : S) := by
    simpa only [ADII.h, qInt_eval_one, map_one, eq_intCast, Int.cast_natCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := qInt (p.val ^ a)))
  obtain ⟨t, ht⟩ := hd
  have hq : qInt (p.val ^ a) = ((p.val ^ a : ℕ) : S) + h * t := (sub_eq_iff_eq_add'.mp ht)
  obtain ⟨u, hu⟩ := sub_dvd_pow_sub_pow (qInt (p.val ^ a)) (h * t) m
  rw [show qInt (p.val ^ a) - h * t = ((p.val ^ a : ℕ) : S) by rw [hq, add_sub_cancel_right],
    mul_pow] at hu
  refine ⟨algebraMap S A (qInt (p.val ^ a) ^ m * w), ?_, by rw [hw, mul_assoc, mul_comm, map_mul]⟩
  rw [map_mul]
  apply Ideal.mul_mem_right
  rw [sub_eq_iff_eq_add.mp hu, map_add, map_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]
  exact Ideal.add_mem _
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem shrink (n : ℕ) {k : ℕ} (hk : (n+1+m) * (p.val ^ a) ≤ k+1) :
    U.level (k+1) (k+1) ≤ rectIdeal p A a m • U.level (n+1) (n+1) := by
  have hn : n+1+m ≤ k+1 := le_trans (Nat.le_mul_of_pos_right _ (pow_pos p.property.pos _)) hk
  apply sup_le
  · rintro x hx
    obtain ⟨v, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [← pow_mul_pow_sub _ hn, pow_add, mul_comm (_ ^ (n+1)), mul_assoc, mul_smul]
    apply Submodule.smul_mem_smul
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · rw [mul_smul]
      exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨c, hc, he⟩ := tail_mem (A := A) p m a (n+1)
    obtain ⟨u, hu⟩ := factorial_dvd hk
    rw [hu, map_mul, he, mul_assoc, mul_smul, mul_smul]
    apply Submodule.smul_mem_smul hc
    refine Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ ?_)
    have hle : U.tail (k+1) ≤ U.tail (n+1) :=
      Submodule.span_mono (Set.image_mono fun _ hν ↦ le_trans (by omega : n+1 ≤ k+1) hν)
    exact Submodule.smul_mem _ _ (hle hv)

/-- Paper: Complete Proposition A.4.1.11, p. 511. Every chosen coefficient modulo
`(pᵃ, hᵐ)` has a representative in the algebraic span of the mixed symbols. -/
public theorem chosen_dense (x : U.completedModule) :
    ∃ b : U.mixedSpan, x - U.toCompleted b ∈
      rectIdeal p A a m • (⊤ : Submodule A U.completedModule) := by
  let l (n : ℕ) := (n+1+m) * p.val ^ a
  have hl (n) : n ≤ l n :=
    le_trans (by omega : n ≤ n+1+m) (Nat.le_mul_of_pos_right _ (pow_pos p.property.pos _))
  have hmono (n) : l n ≤ l (n+1) := Nat.mul_le_mul_right _ (by omega)
  have he (N : Submodule A U.mixedSpan) :
      rectIdeal p A a m • N = (p.val : A)^a • N ⊔ (algebraMap S A h)^m • N := by
    rw [rectIdeal, Ideal.span_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul,
      Submodule.ideal_span_singleton_smul]
  obtain ⟨b, y, z, hz⟩ := dense_of_shrink x ((p.val : A)^a) (algebraMap S A h ^ m)
    l hl hmono (fun n ↦ (shrink U p m a n (Nat.le_succ (l n))).trans (he _).le)
  have hx : x - U.toCompleted b = (p.val : A)^a • y + (algebraMap S A h)^m • z := by
    apply Subtype.ext
    funext n
    change x.val n - (U.level (n+1) (n+1)).mkQ b = (p.val : A)^a • y.val n + (algebraMap S A h)^m • z.val n
    rw [hz n, add_assoc, add_sub_cancel_left]
  refine ⟨b, ?_⟩
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert _ _)) Submodule.mem_top)
    (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) Submodule.mem_top)

end

section
variable {A B : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    (U : Presentation A B) (p : Nat.Primes) (a m : ℕ)

-- The image of a graph equation is a PD element on the special fibre.
private theorem chosen_pow (hr : U.RegularEquations) (b : A) (hb : b ∈ RingHom.ker U.ε.toRingHom)
    (x : U.completedModule) :
    ∃ y z : U.completedModule, b ^ (p.val ^ a) • x =
      (p.val : A)^a • y + algebraMap S A h • z := by
  let E := U.classicalEnvelope
  let F := pdSystem E.object.dividedPowers
  let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
  have hb' : red b ∈ E.object.ideal := by
    apply (Crystalline.dividedPowerEnvelope_factorization _ _ _ _ E).1
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hb)
  obtain ⟨ρ, hρ, hk, hs, -⟩ := U.completed_special hr
  let n := p.val ^ a
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (pow_pos p.property.pos a) (le_refl n)
  obtain ⟨y, hy⟩ := hρ (F.of ((t : E.object) * E.object.dividedPowers.dpow n (red b)) * ρ x)
  have hz : ρ (b ^ n • x - (p.val : A)^a • y) = 0 := by
    rw [map_sub, hs, hs, hy]
    change F.of (red (b ^ n)) * _ - F.of (red ((p.val : A)^a)) * _ = 0
    rw [map_pow, ← E.object.dividedPowers.factorial_mul_dpow_eq_pow hb', ht, Nat.cast_mul,
      Nat.cast_pow, map_pow, map_natCast, mul_assoc, map_mul, mul_assoc, sub_self]
  obtain ⟨z, hz⟩ := (hk _).mp hz
  exact ⟨y, z, sub_eq_iff_eq_add'.mp hz⟩

private theorem chosen_nil (hr : U.RegularEquations) (b : A)
    (hb : b ∈ RingHom.ker U.ε.toRingHom) :
    ∃ n : ℕ, ∀ x : U.completedModule ⧸ rectIdeal p A a m • (⊤ : Submodule A U.completedModule),
      b ^ n • x = 0 := by
  let k := p.val ^ a
  have hpow (i : ℕ) (x : U.completedModule) :
      ∃ y z : U.completedModule, b ^ (k * i) • x =
        (p.val : A)^a • y + (algebraMap S A h)^i • z := by
    induction i generalizing x with
    | zero => exact ⟨0, x, by simp only [mul_zero, pow_zero, one_smul, smul_zero, zero_add]⟩
    | succ i ih =>
      obtain ⟨u, v, he⟩ := chosen_pow U p a hr b hb x
      obtain ⟨y, z, hz⟩ := ih v
      refine ⟨b ^ (k * i) • u + algebraMap S A h • y, z, ?_⟩
      rw [Nat.mul_succ, pow_add, mul_smul, he, smul_add, smul_comm _ ((p.val : A)^a),
        smul_comm _ (algebraMap S A h), hz, smul_add, smul_comm (algebraMap S A h) ((p.val : A)^a),
        pow_succ' _ i, mul_smul _ (_ ^ i), smul_add, add_assoc]
  refine ⟨k*m, fun x ↦ ?_⟩
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  obtain ⟨y,z,hz⟩ := hpow m x
  rw [hz]
  exact Submodule.add_mem _
    (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert _ _)) Submodule.mem_top)
    (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) Submodule.mem_top)

-- At fixed h-precision, each algebraic mixed symbol becomes polynomial
-- after multiplication by a nonzero integer.
public theorem chosen_clear (x : U.mixedSpan) (m : ℕ) :
    ∃ (n : ℤ) (b : A), n ≠ 0 ∧
      ∃ y : U.mixedSpan, n • x = b • U.generator 0 + (algebraMap S A h)^m • y := by
  obtain ⟨⟨b,s⟩,hs⟩ := IsLocalization.surj (scalarDenoms A) x.val
  have hd : ∃ t : S, t.eval 1 ≠ 0 ∧ algebraMap S A t = s := by
    refine Submonoid.closure_induction (s := Set.range fun n : ℕ ↦ algebraMap S A (qInt (n+1)))
      (motive := fun u _ ↦ ∃ t : S, t.eval 1 ≠ 0 ∧ algebraMap S A t = u) ?_ ?_ ?_ s.property
    · rintro _ ⟨n,rfl⟩
      exact ⟨_, by rw [qInt_eval_one]; exact Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n), rfl⟩
    · exact ⟨1, by rw [Polynomial.eval_one]; exact one_ne_zero, map_one _⟩
    · rintro _ _ _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      exact ⟨u*v, by rw [Polynomial.eval_mul]; exact mul_ne_zero hu hv, map_mul _ _ _⟩
  obtain ⟨t,ht,hts⟩ := hd
  have he : algebraMap S A t • x = b • U.generator 0 := by
    apply Subtype.ext
    change algebraMap S A t • x.val = b • U.mixed 0
    rw [hts, show U.mixed 0 = 1 from U.mixed_zero, Algebra.smul_def, Algebra.smul_def,
      mul_one, mul_comm]
    exact hs
  have hdiv : h ∣ ((t.eval 1 : ℤ) : S) - t := by
    rw [← neg_sub, dvd_neg]
    simpa only [ADII.h, map_one, eq_intCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := t))
  obtain ⟨v,hv⟩ := hdiv
  obtain ⟨w,hw⟩ := sub_dvd_pow_sub_pow ((t.eval 1 : ℤ) : S) (h*v) m
  rw [show ((t.eval 1 : ℤ) : S) - h*v = t by rw [← hv, sub_sub_cancel], mul_pow] at hw
  refine ⟨t.eval 1 ^ m, algebraMap S A w * b, pow_ne_zero _ ht, algebraMap S A (v ^ m) • x, ?_⟩
  have hw' := congrArg (algebraMap S A) (sub_eq_iff_eq_add.mp hw)
  rw [map_pow, map_intCast, map_add, map_mul, map_mul, map_pow] at hw'
  rw [← Int.cast_smul_eq_zsmul A, Int.cast_pow, hw', add_smul, mul_comm (algebraMap S A t),
    mul_smul, he, mul_smul, mul_smul]

end

section
open TauCeti
local instance instPrimeFactMixedProof (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (p : Nat.Primes)

private theorem h_dvd_qInt_sub : h ∣ qInt p.val - (p.val : S) := by
  rw [ADII.qInt_eq_sum]
  have : (p.val : S) = ∑ _i ∈ Finset.range p.val, (1 : S) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

private theorem fraction_mem (x : MvPolynomial (Fin e) (Sp p)) (hx : x ∈ I) :
    (toricAmbient p e).fraction p x ∈ envelopeAlg p I :=
  Algebra.subset_adjoin ⟨x, hx, 0, rfl⟩

private theorem mul_fraction (x : MvPolynomial (Fin e) (Sp p)) :
    algebraMap _ (Localization ((toricAmbient p e).denoms p))
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val)) *
        (toricAmbient p e).fraction p x =
      algebraMap _ (Localization ((toricAmbient p e).denoms p))
        ((toricAmbient p e).lambda.adams p.val x) := by
  let d : (toricAmbient p e).denoms p := ⟨algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val),
    (le_sup_right : Submonoid.closure _ ≤ (toricAmbient p e).denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  exact (congrArg (algebraMap _ (Localization ((toricAmbient p e).denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply _ d)).trans (IsLocalization.mk'_spec' _ _ d)

private theorem pow_mem_ph (x : MvPolynomial (Fin e) (Sp p)) (hx : x ∈ I) :
    algebraMap _ (envelopeAlg p I) x ^ p.val ∈ phIdeal p (envelopeAlg p I) := by
  let := (toricAmbient p e).deltaRing p
  obtain ⟨c, hc⟩ := h_dvd_qInt_sub p
  let fr : envelopeAlg p I := ⟨_, fraction_mem p I x hx⟩
  let δx : envelopeAlg p I := algebraMap _ _ (DeltaRing.delta p.val x)
  have key : algebraMap _ (envelopeAlg p I) x ^ p.val =
      algebraMap S (envelopeAlg p I) h * (algebraMap S (envelopeAlg p I) c * fr) +
        (p.val : envelopeAlg p I) * (fr - δx) := by
    apply Subtype.ext
    have hfr := mul_fraction p x
    rw [← ADII.Ambient.frobenius_deltaRing, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      map_natCast] at hfr
    have hd := congrArg (fun s : S ↦ algebraMap _ (Localization ((toricAmbient p e).denoms p))
      (algebraMap S (MvPolynomial (Fin e) (Sp p)) s)) hc
    simp only [map_sub, map_natCast, map_mul] at hd
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub,
      SubringClass.coe_natCast, Subalgebra.coe_algebraMap, δx, fr,
      IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p))
        (Localization ((toricAmbient p e).denoms p))]
    linear_combination (-1 : Localization ((toricAmbient p e).denoms p)) * hfr +
      (toricAmbient p e).fraction p x * hd
  rw [key, phIdeal]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

private theorem pow_le_rectA (A : Type*) [CommRing A] [Algebra S A] (n : ℕ) :
    phIdeal p A ^ (2 * n) ≤ rectIdeal p A n n := by
  have hJ : phIdeal p A = Ideal.span {(p.val : A)} ⊔ Ideal.span {algebraMap S A h} := by
    rw [phIdeal, Ideal.span_insert]
  have hR : rectIdeal p A n n =
      Ideal.span {(p.val : A)} ^ n ⊔ Ideal.span {algebraMap S A h} ^ n := by
    rw [rectIdeal, Ideal.span_insert, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  rw [hJ, hR, two_mul]
  exact Ideal.sup_pow_add_le_pow_sup_pow

private theorem prime_nil (a m : ℕ) (x : Pₚ[p,e]) (hx : x ∈ I) :
    ∃ n : ℕ, ∀ z : envelopeAlg p I ⧸ rectIdeal p (envelopeAlg p I) a m, x^n • z = 0 := by
  let E := envelopeAlg p I
  let k := 2 * max a m
  refine ⟨p.val * k, fun z ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have he : algebraMap Pₚ[p,e] E (x^(p.val * k)) ∈ rectIdeal p E a m := by
    rw [map_pow, pow_mul]
    exact rectIdeal_anti p E (le_max_left _ _) (le_max_right _ _) (pow_le_rectA p E _
      (Ideal.pow_mem_pow (pow_mem_ph p I x hx) k))
  have hsm : x ^ (p.val * k) • Ideal.Quotient.mk (rectIdeal p E a m) z =
      Ideal.Quotient.mk (rectIdeal p E a m) (x ^ (p.val * k) • z) :=
    (Submodule.Quotient.mk_smul (rectIdeal p E a m) _ z).symm
  rw [hsm, Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ he
end

section
private theorem scalar_denominator (p : Nat.Primes) {d : ℕ}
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

public theorem clear_base (p : Nat.Primes) {d : ℕ} (z : Pₚ[p,d]) :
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
public theorem clear_envelope (p : Nat.Primes) (m : ℕ) {d : ℕ}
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
  obtain ⟨t, ht, hts⟩ := scalar_denominator p s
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
  obtain ⟨n, b, hn, hb⟩ := clear_base p (algebraMap S Pₚ[p,d] v * z)
  refine ⟨n * t.eval 1 ^ m, b, mul_ne_zero hn (pow_ne_zero _ ht), ?_⟩
  change (n * t.eval 1 ^ m) • ρ w = ρ (inc (toSp p d b))
  rw [mul_smul, hnum]
  exact ((ρ.comp inc).toAddMonoidHom.map_zsmul _ _).symm.trans (congrArg (ρ.comp inc) hb)
end

section
variable {A B R M E : Type} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A R] [Algebra B R] [AddCommGroup M] [Module A M] [AddCommGroup E] [Module B E]

private theorem base_zero (R : Type) [CommRing R] [Algebra A R] (c : A)
    (hc : ∀ z : M, c • z = 0) (x : R ⊗[A] M) :
    algebraMap A R c • x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul b z =>
    rw [TensorProduct.smul_tmul', algebraMap_smul R, TensorProduct.smul_tmul, hc,
      TensorProduct.tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, zero_add]

-- Since s is idempotent modulo the two graph ideals, s-1 is nilpotent
-- on the localization at every rectangular level.
private theorem nil_after_localization (I : Ideal A) (J : Ideal B) (s : R)
    (hs : s*s-s ∈ I.map (algebraMap A R) ⊔ J.map (algebraMap B R))
    (hI : ∀ c ∈ I, ∃ n : ℕ, ∀ z : M, c^n • z = 0)
    (hJ : ∀ c ∈ J, ∃ n : ℕ, ∀ z : E, c^n • z = 0) :
    ∃ n : ℕ, ∀ v : LocalizedModule (Submonoid.powers s) ((R ⊗[A] M) ⊗[R] (R ⊗[B] E)),
      (1-s)^n • v = 0 := by
  let T := (R ⊗[A] M) ⊗[R] (R ⊗[B] E)
  let V := LocalizedModule (Submonoid.powers s) T
  let ρ := algebraMap R (Module.End R V)
  have ht (c : R) (hc : ∀ z : T, c • z = 0) : c ∈ RingHom.ker ρ := by
    apply RingHom.mem_ker.mpr
    refine LinearMap.ext fun v ↦ ?_
    change c • v = 0
    refine LocalizedModule.induction_on (fun z t ↦ ?_) v
    rw [LocalizedModule.smul'_mk, hc, LocalizedModule.zero_mk]
  have hle : I.map (algebraMap A R) ⊔ J.map (algebraMap B R) ≤ (RingHom.ker ρ).radical := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr fun c hc ↦ ?_)
      (Ideal.map_le_iff_le_comap.mpr fun c hc ↦ ?_)
    · obtain ⟨n,hn⟩ := hI c hc
      refine ⟨n, ?_⟩
      rw [← map_pow]
      apply ht
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v => rw [TensorProduct.smul_tmul', base_zero R _ hn, TensorProduct.zero_tmul]
      | add x y hx hy => rw [smul_add, hx, hy, zero_add]
    · obtain ⟨n,hn⟩ := hJ c hc
      refine ⟨n, ?_⟩
      rw [← map_pow]
      apply ht
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v => rw [← TensorProduct.tmul_smul, base_zero R _ hn, TensorProduct.tmul_zero]
      | add x y hx hy => rw [smul_add, hx, hy, zero_add]
  obtain ⟨n,hn⟩ := ((RingHom.ker ρ).radical.neg_mem (hle hs))
  rw [show -(s*s-s) = s*(1-s) by ring, mul_pow, RingHom.mem_ker, map_mul, map_pow] at hn
  have hu : IsUnit (ρ s) :=
    IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers s) T)
      (⟨s, 1, pow_one s⟩ : Submonoid.powers s)
  have hz := (hu.pow n).mul_left_cancel (hn.trans (mul_zero _).symm)
  exact ⟨n, fun x ↦ LinearMap.congr_fun hz x⟩

private theorem localized_span (s : R)
    (W : Submodule R (LocalizedModule (Submonoid.powers s) ((R ⊗[A] M) ⊗[R] (R ⊗[B] E))))
    (hnil : ∃ n : ℕ, ∀ x, (1-s)^n • x ∈ W)
    (h : ∀ (z : M) (w : E), LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)) 1 ∈ W) : ∀ x, x ∈ W := by
  let T := (R ⊗[A] M) ⊗[R] (R ⊗[B] E)
  let V := LocalizedModule (Submonoid.powers s) T
  let L := LocalizedModule.mkLinearMap (Submonoid.powers s) T
  have ht (u : R ⊗[A] M) (v : R ⊗[B] E) : L (u ⊗ₜ[R] v) ∈ W := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add]; exact W.add_mem hx hy
    | tmul b z =>
      induction v using TensorProduct.inductionOn with
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add]; exact W.add_mem hx hy
      | tmul c w =>
        have he : (b ⊗ₜ[A] z) ⊗ₜ[R] (c ⊗ₜ[B] w) =
            (b*c) • (((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)) := by
          rw [← TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
            smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        rw [he, map_smul]
        exact W.smul_mem _ (h z w)
  have hL (x : T) : L x ∈ W := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact W.add_mem hx hy
    | tmul u v => exact ht u v
  obtain ⟨n,hn⟩ := hnil
  have cancel (x : V) (hx : s • x ∈ W) : x ∈ W := by
    have he (k : ℕ) : (1-s)^k • W.mkQ x = W.mkQ x := by
      induction k with
      | zero => rw [pow_zero, one_smul]
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, sub_smul, one_smul, ← map_smul,
          show W.mkQ (s • x) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx, sub_zero]
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← he n, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hn x)
  have cancel_pow (j : ℕ) (x : V) (hx : s^j • x ∈ W) : x ∈ W := by
    induction j with
    | zero => simpa only [pow_zero, one_smul] using hx
    | succ j ih => rw [pow_succ', mul_smul] at hx; exact ih (cancel _ hx)
  refine LocalizedModule.induction_on (fun z t ↦ ?_)
  obtain ⟨j,hj⟩ := t.property
  apply cancel_pow j
  change s ^ j = t.val at hj
  rw [hj, LocalizedModule.smul'_mk]
  change LocalizedModule.mk (t • z) t ∈ W
  rw [LocalizedModule.mk_cancel]
  exact hL z
end

section
variable {A B R M E : Type} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A R] [Algebra B R] [AddCommGroup M] [Module A M] [AddCommGroup E] [Module B E]

private def fractions {V : Type} [AddCommGroup V] [Module R V] (u : V) : Submodule R V where
  carrier := {v | ∃ (n : ℤ) (c : R), n ≠ 0 ∧ n • v = c • u}
  zero_mem' := ⟨1,0,one_ne_zero,by rw [smul_zero, zero_smul]⟩
  add_mem' := by
    rintro v w ⟨n,b,hn,hb⟩ ⟨k,c,hk,hc⟩
    refine ⟨n*k, k • b + n • c, mul_ne_zero hn hk, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm n k v, hb, hc, add_smul, smul_assoc, smul_assoc]
  smul_mem' := by
    rintro r v ⟨n,b,hn,hb⟩
    exact ⟨n,r*b,hn,by rw [smul_comm n, hb, mul_smul]⟩

private theorem atom_smul (s : R) (z z₀ : M) (w w₀ : E) (n k : ℤ) (b : A) (c : B)
    (hz : n • z = b • z₀) (hw : k • w = c • w₀) :
    (n*k) • LocalizedModule.mk (((1 : R) ⊗ₜ[A] z) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w)) (1 : Submonoid.powers s) =
      (algebraMap A R b * algebraMap B R c) •
        LocalizedModule.mk (((1 : R) ⊗ₜ[A] z₀) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w₀)) (1 : Submonoid.powers s) := by
  let L := LocalizedModule.mkLinearMap (Submonoid.powers s) ((R ⊗[A] M) ⊗[R] (R ⊗[B] E))
  have ha : n • ((1 : R) ⊗ₜ[A] z) = algebraMap A R b • ((1 : R) ⊗ₜ[A] z₀) := by
    rw [← TensorProduct.tmul_smul, hz, TensorProduct.smul_tmul', algebraMap_smul R,
      TensorProduct.smul_tmul]
  have hb : k • ((1 : R) ⊗ₜ[B] w) = algebraMap B R c • ((1 : R) ⊗ₜ[B] w₀) := by
    rw [← TensorProduct.tmul_smul, hw, TensorProduct.smul_tmul', algebraMap_smul R,
      TensorProduct.smul_tmul]
  change (n*k) • L _ = _ • L _
  rw [← map_zsmul, ← map_smul, mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    ha, hb, TensorProduct.smul_tmul_smul]
end

/-- The target special-fibre hypothesis, shared by both blocks
of the mixed evaluation. -/
public structure Situation (Y : AffObj) : Type where
  nonempty : SpecialNonempty Y

section
variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y) (aF : Situation Y) (p : Nat.Primes) (m : ℕ)
variable (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f aF.nonempty p U)
local notation "R" => Pmix Ch f aF.nonempty p U
local notation "A" => P[U.vars]
local notation "B" => MvPolynomial (Fin (vars Ch (ofHom f) aF.nonempty)) (Sp p)
local notation "E" => envelopeAlg p (idealAt Ch p (ofHom f) aF.nonempty)
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A U.data.completedModule)
local notation "V" => nLim Ch f aF.nonempty p m U s
local notation "H" => envelopeHPrec p (idealAt Ch p (ofHom f) aF.nonempty) m
local notation "π" => nLimProj Ch f aF.nonempty p m U s
local notation "nn" => vars Ch (ofHom f) aF.nonempty + U.data.arity

private theorem clear_left (x : U.data.mixedSpan) :
    ∃ (n : ℤ) (b : A), n ≠ 0 ∧ ∀ a, n • (Q a).mkQ (U.data.toCompleted x) =
      b • (Q a).mkQ (U.coeff 1) := by
  obtain ⟨n,b,hn,y,hy⟩ := chosen_clear U.data x m
  refine ⟨n,b,hn,fun a ↦ ?_⟩
  have hz : (Q a).mkQ ((algebraMap S A h)^m • U.data.toCompleted y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) Submodule.mem_top)
  rw [← map_zsmul, ← map_zsmul, hy, map_add, map_smul, map_smul, map_add, hz, add_zero, map_smul]
  rw [PolynomialPresentation.coeff, one_smul]
  rfl

private theorem clear_right (x : E) :
    ∃ (n : ℤ) (b : B), n ≠ 0 ∧ ∀ a, n • Ideal.Quotient.mk (rectIdeal p E a m) x =
      b • (1 : E ⧸ rectIdeal p E a m) := by
  obtain ⟨n,b,hn,hb⟩ := clear_envelope p m (idealAt Ch p (ofHom f) aF.nonempty) x
  let c := toSp p _ b
  refine ⟨n,c,hn,fun a ↦ ?_⟩
  let proj := hPrecToRect p (idealAt Ch p (ofHom f) aF.nonempty) m a
  have he := congrArg proj hb
  refine he.trans ?_
  let q := Ideal.Quotient.mk (rectIdeal p E a m)
  change q (algebraMap B E c) = c • (1 : E ⧸ rectIdeal p E a m)
  have hc : q (c • (1 : E)) = c • q 1 := Submodule.Quotient.mk_smul (rectIdeal p E a m) _ _
  rw [Algebra.smul_def, mul_one, map_one] at hc
  exact hc

/-- At each rectangular level, the compatible pairs of chosen and
algebraic envelope coefficients span, even after localization. -/
public theorem pair_dense (hs : IsDiagonalLift Ch f aF.nonempty p U s)
    (pair : U.data.completedModule → H → V)
    (hp : ∀ z w a, π a (pair z w) = LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] ((Q a).mkQ z)) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w.val a)) 1)
    (L : Submodule R V)
    (hL : ∀ x : U.data.mixedSpan, ∀ y : E, pair (U.data.toCompleted x) ((rectSystem p E m).of y) ∈ L)
    (a : ℕ) (v : V) : ∃ x ∈ L, π a x = π a v := by
  let W := L.map (π a)
  have hW : ∀ w, w ∈ W := by
    let : Module B (E ⧸ rectIdeal p E a m) := Submodule.Quotient.module' («S» := B) (rectIdeal p E a m)
    refine localized_span (M := U.data.completedModule ⧸ (Q a)) («E» := E ⧸ rectIdeal p E a m)
      s W ?_ ?_
    · obtain ⟨n, hn⟩ := nil_after_localization (RingHom.ker U.data.ε.toRingHom)
        (idealAt Ch p (ofHom f) aF.nonempty) s hs.2.1 (chosen_nil U.data p a m U.regular)
        (prime_nil p (idealAt Ch p (ofHom f) aF.nonempty) a m)
      exact ⟨n, fun x ↦ (hn x).symm ▸ W.zero_mem⟩
    intro z w
    obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x,hx⟩ := chosen_dense U.data p m a z
    have hz : (Q a).mkQ z = (Q a).mkQ (U.data.toCompleted x) :=
      sub_eq_zero.mp ((map_sub (Q a).mkQ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hx))
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective w
    let t := pair (U.data.toCompleted x) ((rectSystem p E m).of y)
    refine ⟨t, hL x y, ?_⟩
    rw [hz]
    exact hp _ _ a
  exact hW (π a v)

/-- Paper: Complete Lemma A.4.2.21, p. 523. At each rectangular precision,
one can approximate a mixed coefficient by a compatible family having a
nonzero integer multiple in the mixed polynomial ambient. The integer
clears the chosen and primewise symbols before passage to the limit. -/
public theorem mixed_dense (hs : IsDiagonalLift Ch f aF.nonempty p U s)
    (pair : U.data.completedModule → H → V)
    (hp : ∀ z w a, π a (pair z w) = LocalizedModule.mk
      (((1 : R) ⊗ₜ[A] ((Q a).mkQ z)) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] w.val a)) 1)
    (a : ℕ) (v : V) : ∃ (x : V) (l : ℤ) (b : P[nn]), l ≠ 0 ∧
      l • x = (show R from toSp p nn b) • pair (U.coeff 1) 1 ∧ π a x = π a v := by
  let u := pair (U.coeff 1) 1
  have hL (x : U.data.mixedSpan) (y : E) :
      pair (U.data.toCompleted x) ((rectSystem p E m).of y) ∈ fractions («R» := R) u := by
    let t := pair (U.data.toCompleted x) ((rectSystem p E m).of y)
    obtain ⟨n,b,hn,hb⟩ := clear_left Ch p m U x
    obtain ⟨k,c,hk,hc⟩ := clear_right Ch f aF p m y
    refine ⟨n*k,algebraMap A R b * algebraMap B R c,mul_ne_zero hn hk,?_⟩
    apply Subtype.ext
    funext i
    change π i ((n*k) • t) = π i ((algebraMap A R b * algebraMap B R c) • u)
    rw [map_zsmul, map_smul]
    dsimp only [t,u]
    erw [hp _ ((rectSystem p E m).of y) i, hp _ 1 i]
    let : Module B (E ⧸ rectIdeal p E i m) := Submodule.Quotient.module' («S» := B) (rectIdeal p E i m)
    exact atom_smul s _ _ _ _ n k b c (hb i) (hc i)
  obtain ⟨x,⟨n,c,hn,hc⟩,hx⟩ := pair_dense Ch f aF p m U s hs pair hp _ hL a v
  obtain ⟨k,b,hk,hb⟩ := clear_base p c
  refine ⟨x,k*n,b,mul_ne_zero hk hn,?_,hx⟩
  rw [mul_smul, hc, ← smul_assoc k c]
  exact congrArg (fun r : R ↦ r • u) hb
end
end Masullo.ADI.AffineDiagram.MixedProof
