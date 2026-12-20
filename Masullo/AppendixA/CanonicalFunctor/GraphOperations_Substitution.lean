module

public import Masullo.AppendixA.Primewise.Envelope

/-! Complete, Lemma A.7.2.3, p. 574. Change of parameter in the primewise envelope.
First invert scalars whose value at one is prime to p. Compare both substitutions
inside the localization at scalars with nonzero value at one. -/

noncomputable section
namespace Masullo.ADI.Scholze.GraphSubstitution
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open Masullo.ADII
open TauCeti DeltaRing
local notation "S" => Polynomial ℤ

section ScalarLocalization

private def signedSum {M : Type*} [Ring M] (a : ℤ) (u : Mˣ) : M :=
  if 0 ≤ a then ∑ k ∈ Finset.range a.toNat, ((u ^ k : Mˣ) : M)
  else -∑ k ∈ Finset.range (-a).toNat, ((u ^ (-((k : ℤ) + 1)) : Mˣ) : M)

private theorem primeToDenoms_regular (p : Nat.Primes) : primeToDenoms p ≤ nonZeroDivisors S := by
  intro s hs
  obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p s).mp hs
  exact mem_nonZeroDivisors_of_ne_zero (by intro hz; exact hn (by simp only [Int.cast_eq_zero.mp hz, dvd_zero]))

private def scalars (p : Nat.Primes) : Submonoid S :=
  (nonZeroDivisors (ZMod p.val)).comap ((Int.castRingHom (ZMod p.val)).comp (Polynomial.evalRingHom 1))

private theorem scalars_mem (p : Nat.Primes) (s : S) :
    s ∈ scalars p ↔ ¬ (p.val : ℤ) ∣ s.eval 1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  change ((s.eval 1 : ℤ) : ZMod p.val) ∈ nonZeroDivisors _ ↔ _
  rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem scalar_stable (p : Nat.Primes) (s : S) (hs : s ∈ scalars p) :
    s.comp (Polynomial.X ^ p.val) ∈ scalars p := by
  rw [scalars_mem, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
  exact (scalars_mem p s).mp hs

private theorem toric_ext (p : Nat.Primes) {e : ℕ} {B : Type*} [CommRing B]
    {f g : MvPolynomial (Fin e) (Sp p) →+* B}
    (hq : f (algebraMap S _ Polynomial.X) = g (algebraMap S _ Polynomial.X))
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  apply MvPolynomial.ringHom_ext' _ hx
  apply IsLocalization.ringHom_ext (primeToDenoms p)
  apply Polynomial.ringHom_ext' (RingHom.ext_int _ _)
  exact hq

private theorem qInt_eval (n : ℕ) (s : ℕ) :
    ((qInt n).comp (Polynomial.X ^ s)).eval 1 = (n : ℤ) := by
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow, qInt_eq_sum]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_one]

private theorem signed_geom {T : Type*} [CommRing T] (q : Tˣ) (a : ℤ) :
    (q.val - 1) * signedSum a q = (q ^ a : Tˣ).val - 1 := by
  -- Direct evaluation of the signed geometric sum.
  classical
  cases a with
  | ofNat n =>
    simp only [signedSum, Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true, Int.toNat_natCast,
      Units.val_pow_eq_pow_val, zpow_natCast]
    exact mul_geom_sum q.val n
  | negSucc n =>
    have hn : ¬ (0 : ℤ) ≤ -((n+1 : ℕ) : ℤ) := by omega
    change (q.val - 1) * signedSum (-((n+1 : ℕ) : ℤ)) q = _
    rw [signedSum, ite_eq_right hn, neg_neg, Int.toNat_natCast, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have ht (k : ℕ) : -((q.val - 1) * (q ^ (-((k : ℤ) + 1)) : Tˣ).val) =
        (q ^ (-((k+1 : ℕ) : ℤ)) : Tˣ).val - (q ^ (-(k : ℤ)) : Tˣ).val := by
      rw [sub_mul, one_mul, neg_sub, ← Units.val_mul]
      have he : q * q ^ (-((k : ℤ) + 1)) = q ^ (-(k : ℤ)) := by
        calc
          _ = q ^ (1 : ℤ) * q ^ (-((k : ℤ) + 1)) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add]; congr 1; omega
      rw [he, Nat.cast_add, Nat.cast_one]
    simp_rw [ht]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ (q ^ (-(k : ℤ)) : Tˣ).val), Nat.cast_zero, neg_zero, zpow_zero, Units.val_one]
    rfl

private theorem qInt_map {T U : Type*} [CommRing T] [CommRing U] (f : T →+* U) (q : Tˣ) (a : ℤ) :
    f (signedSum a q) = signedSum a (Units.map f.toMonoidHom q) := by
  unfold signedSum
  split_ifs
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg Units.val (map_pow (Units.map f.toMonoidHom) q k)
  · rw [map_neg, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg Units.val (map_zpow (Units.map f.toMonoidHom) q (-((k : ℤ) + 1)))

private theorem qInt_unit {T : Type*} [CommRing T] (q : Tˣ) (a : ℤ)
    (hu : IsUnit (∑ k ∈ Finset.range a.natAbs, q.val ^ k)) : IsUnit (signedSum a q) := by
  cases a with
  | ofNat n => simpa only [signedSum, Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true,
      Int.toNat_natCast, Units.val_pow_eq_pow_val, Int.natAbs_natCast] using hu
  | negSucc n =>
    have hn : ¬ (0 : ℤ) ≤ -((n+1 : ℕ) : ℤ) := by omega
    have he : signedSum (-((n+1 : ℕ) : ℤ)) q =
        -((q ^ (-(n+1 : ℕ) : ℤ) : Tˣ) : T) * ∑ i ∈ Finset.range (n + 1), q.val ^ i := by
      rw [signedSum, ite_eq_right hn, neg_neg, Int.toNat_natCast, neg_mul, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast q i, ← zpow_add]
      congr 2
      omega
    exact he ▸ ((Units.isUnit _).neg.mul hu)

section LocalizedPolynomials
variable (p : Nat.Primes) (e : ℕ)
local notation "R" => MvPolynomial (Fin e) (Sp p)
local notation "c" => algebraMap S R
local notation "M" => Submonoid.map c (scalars p)
local notation "LP" => Localization M
local notation "j" => algebraMap R LP
local notation "L" => toricAmbient p e
local notation "φ" => PreLambdaStructure.IsSpecial.adamsRingHom (Ambient.special (toricAmbient p e)) (Nat.Prime.ne_zero (Subtype.property p))

private theorem domain_R : IsDomain R := by
  let : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (primeToDenoms_regular p)
  infer_instance

private theorem inj_c : Function.Injective c := by
  intro x y hxy
  apply IsLocalization.injective (Sp p) (primeToDenoms_regular p)
  apply MvPolynomial.C_injective (Fin e) (Sp p)
  exact hxy

private theorem regular_M : M ≤ nonZeroDivisors R := by
  let := domain_R p e
  rintro _ ⟨s, hs, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (fun hz => (scalars_mem p s).mp hs (by
    rw [(inj_c p e) (hz.trans (map_zero c).symm), Polynomial.eval_zero]
    exact dvd_zero _))

private theorem unit_q : IsUnit (j (c Polynomial.X)) :=
  IsLocalization.map_units LP (⟨_, Polynomial.X, (scalars_mem p _).mpr (by
    rw [Polynomial.eval_X]; exact fun hd => p.property.not_dvd_one (Int.natCast_dvd_natCast.mp (show (p.val : ℤ) ∣ (1 : ℕ) from hd))), rfl⟩ : M)

private theorem unit_weight (a : ℤ) (ha : ¬ (p.val : ℤ) ∣ a) (s : ℕ) :
    IsUnit (signedSum a ((unit_q p e).unit ^ s)) := by
  apply qInt_unit
  have hs : (qInt a.natAbs).comp (Polynomial.X ^ s) ∈ scalars p := by
    rw [scalars_mem, qInt_eval]
    exact fun hd => ha (Int.dvd_natAbs.mp hd)
  have hu : IsUnit (j (c ((qInt a.natAbs).comp (Polynomial.X ^ s)))) :=
    IsLocalization.map_units LP (⟨_, (qInt a.natAbs).comp (Polynomial.X ^ s), hs, rfl⟩ : M)
  rw [qInt_eq_sum, Polynomial.sum_comp, map_sum, map_sum] at hu
  simpa only [Polynomial.pow_comp, Polynomial.X_comp, map_pow, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec] using hu

private def subst (a : ℤ) : R →+* LP :=
  MvPolynomial.eval₂Hom (IsLocalization.lift («M» := primeToDenoms p) («S» := Sp p)
    (g := Polynomial.eval₂RingHom (Int.castRingHom LP) ((unit_q p e).unit ^ a).val)
    (fun s => by
      obtain ⟨n, hn, hz⟩ := (mem_primeToDenoms p s.val).mp s.property
      rw [← hz, map_intCast, ← map_intCast j, ← map_intCast c]
      exact IsLocalization.map_units LP (⟨_, (n : S), (scalars_mem p _).mpr (by simpa using hn), rfl⟩ : M)))
    (fun i => j (MvPolynomial.X i))

private theorem subst_X (a : ℤ) (i : Fin e) :
    subst p e a (MvPolynomial.X i) = j (MvPolynomial.X i) := MvPolynomial.eval₂Hom_X' _ _ _

private theorem subst_q (a : ℤ) :
    subst p e a (c Polynomial.X) = ((unit_q p e).unit ^ a).val := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap S (Sp p) Polynomial.X)) = _
  rw [MvPolynomial.eval₂Hom_C, IsLocalization.lift_eq]
  exact Polynomial.eval₂_X _ _

private theorem subst_h (a : ℤ) :
    subst p e a (c h) = j (c h) * signedSum a (unit_q p e).unit := by
  rw [h, map_sub, map_one, map_sub, map_one, subst_q, map_sub, map_one]
  exact (signed_geom (unit_q p e).unit a).symm.trans (congrArg (fun t => (t - 1) * signedSum a (unit_q p e).unit) (unit_q p e).unit_spec)

private theorem adams (x : R) : φ x = (toricAmbient p e).lambda.adams p.val x :=
  congrFun ((toricAmbient p e).special.coe_adamsRingHom p.property.ne_zero) x

private theorem adams_q : φ (c Polynomial.X) = c Polynomial.X ^ p.val :=
  (adams p e _).trans ((toricAmbient p e).adams_q _ p.property.ne_zero)

private theorem adams_scalar (s : S) : φ (c s) = c (s.comp (Polynomial.X ^ p.val)) := by
  have he : (φ).comp c = (c).comp (Polynomial.compRingHom (Polynomial.X ^ p.val)) := by
    apply Polynomial.ringHom_ext' (RingHom.ext_int _ _)
    simp only [RingHom.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.X_comp, adams_q, map_pow]
  exact RingHom.congr_fun he s

private theorem stable (x : R) (hx : x ∈ M) : φ x ∈ M := by
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨_, scalar_stable p s hs, (adams_scalar p e s).symm⟩

private theorem subst_sub (a : ℤ) (x : R) : j (c h) ∣ subst p e a x - j x := by
  let π := Ideal.Quotient.mk (Ideal.span {j (c h)})
  have hz : π (j (c h)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he : π.comp (subst p e a) = π.comp j := by
    apply toric_ext p
    · have hX : c Polynomial.X = c h + 1 := by rw [h, map_sub, map_one, sub_add_cancel]
      rw [hX]
      simp only [RingHom.comp_apply, map_add, map_one, subst_h, map_mul, hz, zero_mul]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, subst_X]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (RingHom.congr_fun he x))

private theorem subst_d (a : ℤ) (ha : ¬ (p.val : ℤ) ∣ a) :
    ∃ v : LPˣ, subst p e a (c (qInt p.val)) = j (c (qInt p.val)) * v ∧
      j (c h) ∣ (v : LP) - 1 := by
  let q := (unit_q p e).unit
  have hu := unit_weight p e a ha 1
  rw [pow_one] at hu
  have hw := unit_weight p e a ha p.val
  let := domain_R p e
  let : IsDomain LP := IsLocalization.isDomain_of_le_nonZeroDivisors _ (regular_M p e)
  have hh : q.val - 1 ≠ 0 := by
    rw [show q.val = j (c Polynomial.X) from (unit_q p e).unit_spec, ← map_one j, ← map_sub,
      ← map_one c, ← map_sub]
    exact (map_ne_zero_iff _ (IsLocalization.injective _ (regular_M p e))).mpr
      ((map_ne_zero_iff _ (inj_c p e)).mpr (Polynomial.X_sub_C_ne_zero (1 : ℤ)))
  have he : signedSum (p.val : ℤ) (q ^ a) * signedSum a q =
      signedSum a (q ^ p.val) * signedSum (p.val : ℤ) q := by
    apply mul_left_cancel₀ hh
    calc
      _ = ((q ^ a : LPˣ) ^ (p.val : ℤ)).val - 1 := by
        rw [mul_comm (signedSum (p.val : ℤ) _) _, ← mul_assoc, signed_geom, signed_geom]
      _ = ((q ^ p.val : LPˣ) ^ a).val - 1 := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      _ = _ := by rw [mul_comm (signedSum a _) _, ← mul_assoc, signed_geom, ← zpow_natCast, signed_geom]
  have hsum (f : R →+* LP) (v : LPˣ) (hv : v.val = f (c Polynomial.X)) :
      f (c (qInt p.val)) = signedSum (p.val : ℤ) v := by
    rw [qInt_eq_sum, map_sum, map_sum, signedSum]
    simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast, map_pow, Units.val_pow_eq_pow_val, hv]
  refine ⟨hw.unit * hu.unit⁻¹, ?_, ?_⟩
  · rw [hsum (subst p e a) (q ^ a) (subst_q p e a).symm, hsum j q rfl, Units.val_mul,
      hw.unit_spec, ← mul_assoc, mul_comm _ (signedSum a _), ← he, mul_assoc]
    rw [show signedSum a q * (↑hu.unit⁻¹ : LP) = 1 from Units.mul_inv hu.unit, mul_one]
  · let π := Ideal.Quotient.mk (Ideal.span {j (c h)})
    have hq : Units.map π.toMonoidHom q = 1 := by
      apply Units.ext
      change π (j (c Polynomial.X)) = 1
      have hX : c Polynomial.X = c h + 1 := by rw [h, map_sub, map_one, sub_add_cancel]
      rw [hX, map_add, map_one, map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_add]
    have heq : π (hw.unit : LP) = π (hu.unit : LP) := by
      rw [hw.unit_spec, hu.unit_spec, qInt_map, qInt_map, map_pow, hq, one_pow]
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    change π ((hw.unit * hu.unit⁻¹ : LPˣ) : LP) = π 1
    rw [Units.val_mul, map_mul, heq, ← map_mul, Units.mul_inv]

end LocalizedPolynomials

section Range
variable {D E T : Type*} [CommRing D] [CommRing E] [CommRing T]

private theorem in_range_of_mul (f : E →+* T) {x : T} {s : E}
    (hs : IsUnit s) (hx : f s * x ∈ f.range) : x ∈ f.range := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨↑hs.unit⁻¹ * a, ?_⟩
  rw [map_mul, ha, ← mul_assoc, ← map_mul]
  change f ((↑hs.unit⁻¹ : E) * hs.unit) * x = x
  rw [Units.inv_mul, map_one, one_mul]

-- The quotient rule for δ, after clearing a scalar denominator in the factor.
private theorem range_delta (p : ℕ) (M : Submonoid D) [Algebra D E] [IsLocalization M E]
    (f : E →+* T) (F : T →+* T) (hp : IsUnit (p : T))
    (hd : ∀ y : D, ∃ z : D, F (f (algebraMap D E y)) =
      f (algebraMap D E y) ^ p + p * f (algebraMap D E z))
    (hu : ∀ s : M, ∃ v : E, IsUnit v ∧ F (f (algebraMap D E s)) = f v)
    {x dx : T} (he : F x = x ^ p + p * dx) (hx : x ∈ f.range) : dx ∈ f.range := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalization.surj M a
  change a * algebraMap D E s = algebraMap D E y at hs
  obtain ⟨z, hz⟩ := hd y
  obtain ⟨w, hw⟩ := hd s
  obtain ⟨v, hv, hfv⟩ := hu s
  rw [← hs, map_mul, ha, map_mul, he, mul_pow] at hz
  apply in_range_of_mul f hv
  refine ⟨algebraMap D E z - a ^ p * algebraMap D E w, ?_⟩
  rw [map_sub, map_mul, map_pow, ha, ← hfv]
  apply hp.mul_right_inj.mp
  linear_combination -hz + x ^ p * hw

-- The Frobenius equation on the localization gives an integral δ there.
private theorem localized_delta (p : ℕ) (M : Submonoid D) [Algebra D E] [IsLocalization M E]
    (f : E →+* T) (F : T →+* T) (hp : IsUnit (p : T))
    (hd : ∀ y : D, ∃ z : D, F (f (algebraMap D E y)) =
      f (algebraMap D E y) ^ p + p * f (algebraMap D E z))
    (hu : ∀ s : M, ∃ v : E, IsUnit v ∧ F (f (algebraMap D E s)) = f v)
    (x : E) : ∃ z : E, F (f x) = f x ^ p + p * f z := by
  let w := (↑hp.unit⁻¹ : T) * (F (f x) - f x ^ p)
  have he : F (f x) = f x ^ p + p * w := by
    dsimp only [w]
    rw [← mul_assoc, show (p : T) * ↑hp.unit⁻¹ = 1 from Units.mul_inv hp.unit, one_mul, add_sub_cancel]
  obtain ⟨z, hz⟩ := range_delta p M f F hp hd hu he ⟨x, rfl⟩
  exact ⟨z, by rw [hz]; exact he⟩

-- If F(1+t) = (1+t)^p, then δ(t) = -Cₚ(t,1) is itself divisible by t.
-- Use the addition formula once more to compare δ(x + t z) and δ(x).
private theorem delta_congr (p : ℕ) [Fact p.Prime] (u : E →+* T) (F : T →+* T)
    (hp : IsUnit (p : T)) (t : E) (ht : F (u t) = (u t + 1)^p - 1)
    (hd : ∀ y, ∃ z, F (u y) = u y ^ p + p * u z)
    (x y dx dy : T) (hx : F x = x ^ p + p * dx) (hy : F y = y ^ p + p * dy)
    (hx' : x ∈ u.range) (hxy : ∃ z, y - x = u t * u z) :
    ∃ z, dy - dx = u t * u z := by
  obtain ⟨a, rfl⟩ := hx'
  obtain ⟨z, hz⟩ := hxy
  obtain ⟨dz, hdz⟩ := hd z
  let dt := -addCorrection p t 1
  have hdt : F (u t) = u t ^ p + p * u dt := by
    dsimp only [dt]
    rw [map_neg, map_addCorrection, map_one, mul_neg, natCast_mul_addCorrection, one_pow, ht]
    ring
  let w := t ^ p * dz + z ^ p * dt + p * dt * dz + addCorrection p (t*z) a
  have hw : t ∣ w := by
    have ht' : t ∣ dt := dvd_neg.mpr (Ideal.mem_span_singleton.mp
      (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self t)))
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (Fact.out : p.Prime).ne_zero) _)
      (dvd_mul_of_dvd_right ht' _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht' _) _))
      (Ideal.mem_span_singleton.mp (addCorrection_mem_of_mem_left a
        (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))))
  obtain ⟨v, hv⟩ := hw
  refine ⟨v, ?_⟩
  rw [← map_mul, ← hv]
  apply hp.mul_right_inj.mp
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_mul, hx, hdt, hdz] at hy
  dsimp only [w]
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_natCast, map_pow,
    map_pow, map_addCorrection, map_mul, mul_sub, mul_add, natCast_mul_addCorrection, mul_pow]
  linear_combination -hy

private theorem factor_range (f : E →+* T) (hf : Function.Injective f)
    (g : D →+* T) (hg : ∀ x, g x ∈ f.range) : ∃ k : D →+* E, ∀ x, f (k x) = g x := by
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hf)
  exact ⟨e.symm.toRingHom.comp (g.codRestrict f.range hg),
    fun x => congrArg Subtype.val (e.apply_symm_apply ⟨g x, hg x⟩)⟩
end Range

section LargeLocalization
variable (p : Nat.Primes) (e : ℕ)
local notation "R" => MvPolynomial (Fin e) (Sp p)
local notation "c" => algebraMap S R
local notation "L" => toricAmbient p e
local notation "φ" => PreLambdaStructure.IsSpecial.adamsRingHom (Ambient.special (toricAmbient p e)) (Nat.Prime.ne_zero (Subtype.property p))
local notation "M" => Submonoid.map c (scalars p)
local notation "LP" => Localization M
local notation "j" => algebraMap R LP
private def largeScalars : Submonoid S := (nonZeroDivisors ℤ).comap (Polynomial.evalRingHom 1)
local notation "large" => Submonoid.map c largeScalars
local notation "W" => Localization large
local notation "iP" => algebraMap R W
local notation "Q" => Localization (Ambient.denoms (toricAmbient p e) p)
local notation "iQ" => algebraMap R Q

private theorem regular_large : large ≤ nonZeroDivisors R := by
  let := domain_R p e
  rintro _ ⟨s, hs, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  intro hz
  have hs' : s.eval 1 ≠ 0 := nonZeroDivisors.ne_zero (show s.eval 1 ∈ nonZeroDivisors ℤ from hs)
  exact hs' (by rw [(inj_c p e) (hz.trans (map_zero c).symm), Polynomial.eval_zero])

private theorem small_le : M ≤ large := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, mem_nonZeroDivisors_of_ne_zero (fun hz => (scalars_mem p s).mp hs (by change s.eval 1 = 0 at hz; rw [hz]; exact dvd_zero _)), rfl⟩

private theorem stable_large (x : R) (hx : x ∈ large) : φ x ∈ large := by
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨_, ?_, (adams_scalar p e s).symm⟩
  change (s.comp (Polynomial.X ^ p.val)).eval 1 ∈ nonZeroDivisors ℤ
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
  exact hs

private theorem denoms_le : (toricAmbient p e).denoms p ≤ large := by
  rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
  constructor
  · rintro _ ⟨n, hn, rfl⟩
    have hn' := nonZeroDivisors.ne_zero hn
    refine ⟨Polynomial.C n, ?_, ?_⟩
    · apply mem_nonZeroDivisors_of_ne_zero
      exact (Polynomial.eval_C : (Polynomial.C n).eval 1 = n).trans_ne hn'
    · rw [eq_intCast Polynomial.C, map_intCast]
      rfl
  · rintro _ ⟨n, rfl⟩
    induction n with
    | zero =>
      refine ⟨qInt p.val, ?_, rfl⟩
      apply mem_nonZeroDivisors_of_ne_zero
      change Polynomial.eval 1 (qInt p.val) ≠ 0
      simp only [qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
      exact Nat.cast_ne_zero.mpr p.property.ne_zero
    | succ n ih =>
      dsimp only
      rw [Function.iterate_succ_apply', ← adams p e]
      exact stable_large p e _ ih

private theorem adams_comm (b : ℤ)
    (l : LP →+* W) (hl : ∀ x, l (j x) = iP x)
    (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x)) :
    (l.comp (subst p e b)).comp φ = F.comp (l.comp (subst p e b)) := by
  apply toric_ext p
  · simp only [RingHom.comp_apply, adams_q, map_pow, subst_q]
    let u := (unit_q p e).unit
    have he : Units.map F.toMonoidHom (Units.map l.toMonoidHom u) =
        (Units.map l.toMonoidHom u) ^ p.val := by
      apply Units.ext
      change F (l (j (c Polynomial.X))) = (l (j (c Polynomial.X))) ^ p.val
      rw [hl, hF, adams_q, map_pow]
    change ((Units.map l.toMonoidHom (u ^ b) : Wˣ) : W) ^ p.val =
      ↑(Units.map F.toMonoidHom (Units.map l.toMonoidHom (u ^ b)))
    rw [map_zpow, map_zpow, he, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]
  · intro k
    simp only [RingHom.comp_apply, adams, (toricAmbient_isLine p e _).adams_eq_pow p.property.ne_zero, map_pow, subst_X, hl, hF]

private theorem extend_Q (t : R →+* W) (F : W →+* W)
    (hF : t.comp φ = F.comp t) (ht : IsUnit (t (c (qInt p.val)))) :
    ∃ f : Q →+* W, (∀ x, f (iQ x) = t x) ∧
      ∀ x, F (f x) = f ((toricAmbient p e).localizationFrobenius p x) := by
  have hu : (toricAmbient p e).denoms p ≤ (IsUnit.submonoid W).comap t := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨n, hn, rfl⟩
      change IsUnit (t (n : R))
      rw [map_intCast, ← map_intCast iP]
      exact IsLocalization.map_units W (⟨_, denoms_le p e
        ((le_sup_left : _ ≤ (toricAmbient p e).denoms p) ⟨n, hn, rfl⟩)⟩ : large)
    · rintro _ ⟨n, rfl⟩
      change IsUnit (t (((toricAmbient p e).lambda.adams p.val)^[n] (c (qInt p.val))))
      induction n with
      | zero => exact ht
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← adams p e, ← RingHom.comp_apply, hF]
        exact ih.map F
  let f : Q →+* W := IsLocalization.lift (g := t) (fun x : (toricAmbient p e).denoms p => hu x.property)
  have hf (x : R) : f (iQ x) = t x := IsLocalization.lift_eq _ _
  have hcomm : F.comp f = f.comp ((toricAmbient p e).localizationFrobenius p) := by
    apply IsLocalization.ringHom_ext ((toricAmbient p e).denoms p)
    apply RingHom.ext
    intro x
    have hφ : (toricAmbient p e).localizationFrobenius p (iQ x) = iQ (φ x) := by
      have : Fact p.val.Prime := ⟨p.property⟩
      let := (toricAmbient p e).deltaRing p
      exact (IsLocalization.map_eq («M» := (toricAmbient p e).denoms p) (T := (toricAmbient p e).denoms p)
        («S» := Q) («Q» := Q) (g := DeltaRing.frobenius p.val R)
        (fun {_} hx => (toricAmbient p e).denoms_stable p _ hx) x).trans
        (congrArg iQ (((toricAmbient p e).frobenius_deltaRing p x).trans (adams p e x).symm))
    simp only [RingHom.comp_apply, hφ, hf]
    exact (RingHom.congr_fun hF x).symm
  exact ⟨f, hf, RingHom.congr_fun hcomm⟩

local notation "E[" J "]" => envelopeAlg p J
local notation "mE[" J "]" => Submonoid.map (algebraMap R (E[J])) M
local notation "LE[" J "]" => Localization (mE[J])
local notation "jE[" J "]" => algebraMap (E[J]) (LE[J])
private theorem frac_eq (x : R) :
    iQ (c (qInt p.val)) * (toricAmbient p e).fraction p x = iQ (φ x) := by
  rw [adams, Ambient.fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' Q _ _

private theorem delta_eq (F : W →+* W) (f : Q →+* W)
    (hf : ∀ x, F (f x) = f ((toricAmbient p e).localizationFrobenius p x)) (x : Q) :
    F (f x) = (f x) ^ p.val + p.val * f (((toricAmbient p e).localizationDelta p).delta x) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := (toricAmbient p e).localizationDelta p
  have hφ : DeltaRing.frobenius p.val Q = (toricAmbient p e).localizationFrobenius p := by
    apply IsLocalization.ringHom_ext ((toricAmbient p e).denoms p)
    apply RingHom.ext
    intro z
    let := (toricAmbient p e).deltaRing p
    rw [RingHom.comp_apply, RingHom.comp_apply, ← ((toricAmbient p e).localizationCoeff_isDeltaMap p).map_frobenius]
    symm
    exact IsLocalization.map_eq («M» := (toricAmbient p e).denoms p) (T := (toricAmbient p e).denoms p)
      («S» := Q) («Q» := Q) (g := DeltaRing.frobenius p.val R)
      (fun {_} hx => (toricAmbient p e).denoms_stable p _ hx) z
  rw [hf, ← hφ, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast]

private theorem iter_congr (J : Ideal R) (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x))
    (f g : Q →+* W) (hf : ∀ x, F (f x) = f ((toricAmbient p e).localizationFrobenius p x))
    (hg : ∀ x, F (g x) = g ((toricAmbient p e).localizationFrobenius p x))
    (u : (LE[J]) →+* W) (hu : ∀ y : (E[J]), u ((jE[J]) y) = f y)
    (huP : ∀ x, u ((jE[J]) (algebraMap R (E[J]) x)) = iP x) (x : R) (hx : x ∈ J)
    (h0 : ∃ z, g ((toricAmbient p e).fraction p x) - f ((toricAmbient p e).fraction p x) = iP (c h) * u z)
    (n : ℕ) : ∃ z, g ((toricAmbient p e).fractionIterate p x n) -
      f ((toricAmbient p e).fractionIterate p x n) = iP (c h) * u z := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Ambient.fractionIterate, Function.iterate_succ_apply']
    have hp : IsUnit (p.val : W) := by
      rw [← map_natCast iP]
      exact IsLocalization.map_units W (⟨_, denoms_le p e
        ((le_sup_left : _ ≤ (toricAmbient p e).denoms p) ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero
          (Int.natCast_ne_zero.mpr p.property.ne_zero), Int.cast_natCast _⟩)⟩ : large)
    let t := jE[J] (algebraMap R (E[J]) (c h))
    have ht : u t = iP (c h) := huP _
    have hft : F (u t) = (u t + 1)^p.val - 1 := by
      rw [ht, hF]
      simp only [h, map_sub, map_one, adams_q, map_pow, sub_add_cancel]
    let _ : Fact p.val.Prime := ⟨p.property⟩
    rw [← ht] at ih ⊢
    refine delta_congr p.val u F hp t hft ?_ _ _ _ _ (delta_eq p e F f hf _)
      (delta_eq p e F g hg _) ⟨jE[J] ((toricAmbient p e).fractionGenerator J p x hx n), hu _⟩ ih
    apply localized_delta p.val (mE[J]) u F hp
    · intro y
      refine ⟨⟨_, (toricAmbient p e).delta_mem_Ef J p y y.property⟩, ?_⟩
      rw [hu, hu]
      exact delta_eq p e F f hf y
    · rintro ⟨_, s, hs, rfl⟩
      refine ⟨(jE[J]) (algebraMap R (E[J]) (φ s)),
        IsLocalization.map_units (LE[J]) (⟨_, _, stable p e s hs, rfl⟩ : (mE[J])), ?_⟩
      change F (u ((jE[J]) (algebraMap R (E[J]) s))) = _
      rw [huP, hF, huP]

-- For x in J the difference between its substitution and x is divisible
-- by h. Since φ(h) = h d, the same holds after dividing by d.
private theorem first_congr (J : Ideal R) (b : ℤ) (hb : ¬ (p.val : ℤ) ∣ b)
    (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x))
    (l : LP →+* W) (hl : ∀ x, l (j x) = iP x)
    (hcomm : (l.comp (subst p e b)).comp φ = F.comp (l.comp (subst p e b)))
    (f g : Q →+* W) (hf : ∀ x, f (iQ x) = iP x) (hg : ∀ x, g (iQ x) = l (subst p e b x))
    (u : (LE[J]) →+* W) (hu : ∀ y : (E[J]), u ((jE[J]) y) = f y)
    (k : LP →+* (LE[J])) (hk : ∀ x, u (k x) = l x)
    (x : R) (hx : x ∈ J) :
    ∃ z, g ((toricAmbient p e).fraction p x) - f ((toricAmbient p e).fraction p x) = iP (c h) * u z := by
  obtain ⟨v, hv, hvmod⟩ := subst_d p e b hb
  obtain ⟨y, hy⟩ := subst_sub p e b x
  let r : LP →+* LP := IsLocalization.map («M» := M) (T := M) LP φ (fun {_} => stable p e _)
  have hr : F.comp l = l.comp r := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro z
    have he : r (j z) = j (φ z) :=
      IsLocalization.map_eq («M» := M) (T := M) (g := φ) (fun {_} => stable p e _) z
    simp only [RingHom.comp_apply, hl, he, hF]
  have he : F (l (subst p e b x)) = iP (φ x) + iP (φ (c h)) * l (r y) := by
    rw [sub_eq_iff_eq_add'.mp hy, map_add, map_mul, hl, hl, map_add, map_mul, hF, hF]
    exact congrArg (fun t => iP (φ x) + iP (φ (c h)) * t) (RingHom.congr_fun hr y)
  have hx' : f ((toricAmbient p e).fraction p x) ∈ u.range :=
    ⟨(jE[J]) ((toricAmbient p e).fractionGenerator J p x hx 0), hu _⟩
  have hφh : φ (c h) = c (qInt p.val) * c h := by
    rw [mul_comm, ← map_mul, h_mul_qInt, h, add_sub_cancel]
    simp only [map_sub, map_one, adams_q, map_pow]
  have hunit : IsUnit (iP (c (qInt p.val))) :=
    IsLocalization.map_units W (⟨_, denoms_le p e ((le_sup_right : _ ≤ (toricAmbient p e).denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩))⟩ : large)
  have heq : l v * g ((toricAmbient p e).fraction p x) =
      f ((toricAmbient p e).fraction p x) + iP (c h) * l (r y) := by
    apply hunit.mul_right_inj.mp
    have h1 := congrArg g (frac_eq p e x)
    have h2 := congrArg f (frac_eq p e x)
    rw [hφh, map_mul] at he
    rw [map_mul, hg, hv, map_mul, hl, hg,
      show l (subst p e b (φ x)) = F (l (subst p e b x)) from RingHom.congr_fun hcomm x, he] at h1
    simp only [map_mul, hf] at h2
    rw [← mul_assoc, h1, mul_add, ← mul_assoc, h2, mul_assoc]
  obtain ⟨a, ha⟩ := hx'
  obtain ⟨w, hw⟩ := hvmod
  have hw' := congrArg l hw
  rw [map_sub, map_one, map_mul, hl] at hw'
  refine ⟨k (↑v⁻¹) * (k (r y) - k w * a), ?_⟩
  rw [u.map_mul, u.map_sub, u.map_mul, hk, hk, hk, ha]
  apply (v.isUnit.map l).mul_right_inj.mp
  rw [mul_sub, heq, mul_left_comm (l v.val) (iP (c h)), ← mul_assoc (l v.val), ← map_mul, Units.mul_inv,
    map_one, one_mul]
  linear_combination -f ((toricAmbient p e).fraction p x) * hw'

private theorem loc_inj {D T : Type*} [CommRing D] [CommRing T] {N : Submonoid D}
    (f : Localization N →+* T) (hf : Function.Injective (f.comp (algebraMap D _))) :
    Function.Injective f := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq N f).mpr
  intro x y
  exact ⟨congrArg f, fun hxy => congrArg _ (hf hxy)⟩

-- The prime factor embeds into the common comparison ring after localization.
private theorem embed_factor (J : Ideal R) (f : Q →+* W) (hf : ∀ x, f (iQ x) = iP x) :
    ∃ u : (LE[J]) →+* W, Function.Injective u ∧ ∀ y : (E[J]), u ((jE[J]) y) = f y := by
  let fE := f.comp ((E[J])).val.toRingHom
  have hunit : ∀ s : (mE[J]), IsUnit (fE s) := by
    rintro ⟨_, x, hx, rfl⟩
    change IsUnit (f (iQ x))
    rw [hf]
    exact IsLocalization.map_units W (⟨_, small_le p e hx⟩ : large)
  let u : (LE[J]) →+* W := IsLocalization.lift hunit
  have hu (y : (E[J])) : u ((jE[J]) y) = f y := IsLocalization.lift_eq _ _
  have hfi : Function.Injective f := loc_inj f (by
    rw [show f.comp iQ = iP from RingHom.ext hf]
    exact IsLocalization.injective W (regular_large p e))
  have hui : Function.Injective u := loc_inj u (by
    rw [show u.comp (jE[J]) = fE from RingHom.ext hu]
    exact hfi.comp (fun _ _ h => Subtype.ext h))
  exact ⟨u, hui, hu⟩

/-- Substitution on one prime's actual algebra, with scalar denominators cleared. -/
private theorem exists_E (J : Ideal R) (b : ℤ) (hb : ¬ (p.val : ℤ) ∣ b)
    (k : LP →+* (LE[J])) (hk : ∀ x, k (j x) = (jE[J]) (algebraMap R (E[J]) x)) :
    ∃ v : (E[J]) →+* (LE[J]), (∀ x, v (algebraMap R (E[J]) x) = k (subst p e b x)) ∧
      ∀ x, jE[J] (algebraMap R (E[J]) (c h)) ∣ v x - jE[J] x := by
  let F := IsLocalization.map («M» := large) («S» := W) (T := large)
    W φ (fun {_} => stable_large p e _)
  have hF (x) : F (iP x) = iP (φ x) :=
    IsLocalization.map_eq («M» := large) (T := large) (g := φ) (fun {_} => stable_large p e _) x
  let l : LP →+* W := IsLocalization.lift (g := iP)
    (fun s : M => IsLocalization.map_units W (⟨_, small_le p e s.property⟩ : large))
  have hl (x) : l (j x) = iP x := IsLocalization.lift_eq _ _
  have hcomm := adams_comm p e b l hl F hF
  have hq : IsUnit (iP (c (qInt p.val))) :=
    IsLocalization.map_units W (⟨_, denoms_le p e ((le_sup_right : _ ≤ (toricAmbient p e).denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩))⟩ : large)
  obtain ⟨f, hf, hf'⟩ := extend_Q p e iP F (RingHom.ext fun x => (hF x).symm) hq
  have hq' : IsUnit ((l.comp (subst p e b)) (c (qInt p.val))) := by
    obtain ⟨v, hv, hvmod⟩ := subst_d p e b hb
    rw [RingHom.comp_apply, hv, map_mul, hl]
    exact hq.mul (v.isUnit.map l)
  obtain ⟨g, hg, hg'⟩ := extend_Q p e _ F hcomm hq'
  obtain ⟨u, hui, hu⟩ := embed_factor p e J f hf
  have huP (x) : u ((jE[J]) (algebraMap R (E[J]) x)) = iP x := (hu _).trans (hf x)
  have hul : u.comp k = l := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, hk, huP, hl]
  have hc (x : E[J]) : ∃ z, g x - f x = iP (c h) * u z := by
    refine Algebra.adjoin_induction (p := fun x _ => ∃ z, g x - f x = iP (c h) * u z)
      ?_ ?_ ?_ ?_ x.property
    · rintro _ ⟨y, hy, n, rfl⟩
      exact iter_congr p e J F hF f g hf' hg' u hu huP y hy
        (first_congr p e J b hb F hF l hl hcomm f g hf hg u hu k
          (RingHom.congr_fun hul) y hy) n
    · intro a
      obtain ⟨y, hy⟩ := subst_sub p e b a
      refine ⟨k y, ?_⟩
      rw [hg, RingHom.comp_apply, hf, sub_eq_iff_eq_add'.mp hy, map_add, map_mul, hl, hl, add_sub_cancel_left]
      exact congrArg (iP (c h) * ·) (RingHom.congr_fun hul y).symm
    · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨a+b, ?_⟩
      rw [g.map_add, f.map_add, u.map_add]
      linear_combination ha + hb
    · rintro x y hx hy ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨a * jE[J] ⟨y, hy⟩ + (jE[J] ⟨x, hx⟩ + jE[J] (algebraMap R (E[J]) (c h)) * a) * b, ?_⟩
      rw [g.map_mul, f.map_mul, u.map_add, u.map_mul, u.map_mul, u.map_add, u.map_mul, huP, hu, hu]
      rw [sub_eq_iff_eq_add.mp ha, sub_eq_iff_eq_add.mp hb]
      ring
  have hr (x : E[J]) : g x ∈ u.range := by
    obtain ⟨z, hz⟩ := hc x
    exact ⟨jE[J] (algebraMap R (E[J]) (c h)) * z + jE[J] x, by
      rw [u.map_add, u.map_mul, huP, hu, ← hz, sub_add_cancel]⟩
  obtain ⟨v, hv⟩ := factor_range u hui (g.comp (E[J]).val.toRingHom) hr
  refine ⟨v, fun x => hui ((hv _).trans ((hg x).trans (RingHom.congr_fun hul _).symm)), fun x => ?_⟩
  obtain ⟨z, hz⟩ := hc x
  exact ⟨z, hui (by rw [u.map_sub, hv, hu, u.map_mul, huP]; exact hz)⟩

end LargeLocalization

section Completion

-- An endomorphism fixing the special fibre and multiplying its parameter
-- by a unit is invertible at nilpotent precision.
private theorem bijective_of_nilpotent {T : Type*} [CommRing T]
    (f : T →+* T) (t : T) (m : ℕ) (hn : t ^ m = 0)
    (u : Tˣ) (hu : f t = t * u) (hmod : ∀ x, t ∣ f x - x) :
    Function.Bijective f := by
  have hpow (n : ℕ) : f (t ^ n) = t ^ n * (u : T) ^ n := by
    rw [map_pow, hu, mul_pow]
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    suffices H : ∀ n : ℕ, t ^ n ∣ x by
      obtain ⟨z, hz⟩ := H m
      rwa [hn, zero_mul] at hz
    intro n
    induction n with
    | zero => rw [pow_zero]; exact one_dvd x
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      have he : t ^ n * f y = 0 := by
        apply ((u ^ n).isUnit).mul_left_cancel
        calc
          _ = f x := by rw [hy, map_mul f, hpow]; simp only [Units.val_pow_eq_pow_val]; ring
          _ = _ := by rw [hx, mul_zero]
      obtain ⟨z, hz⟩ := hmod y
      exact ⟨-z, by rw [hy, pow_succ]; linear_combination he - t ^ n * hz⟩
  · intro x
    suffices H : ∀ n : ℕ, ∃ y, t ^ n ∣ x - f y by
      obtain ⟨y, z, hz⟩ := H m
      rw [hn, zero_mul, sub_eq_zero] at hz
      exact ⟨y, hz.symm⟩
    intro n
    induction n with
    | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
    | succ n ih =>
      obtain ⟨y, z, hz⟩ := ih
      let v : T := ↑((u ^ n)⁻¹) * z
      have hv : (u : T) ^ n * v = z := by
        change (u : T) ^ n * (↑((u ^ n)⁻¹) * z) = z
        rw [← mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_mul]
      obtain ⟨w, hw⟩ := hmod v
      refine ⟨y + t ^ n * v, (-(u : T) ^ n * w), ?_⟩
      rw [map_add, map_mul, hpow, pow_succ]
      linear_combination hz - t ^ n * (u : T) ^ n * hw - t ^ n * hv

private theorem limit_bijective {R : Type*} [CommRing R] (T : System R)
    (f : ∀ n, R ⧸ T.level n →+* R ⧸ T.level n)
    (hf : ∀ n, Function.Bijective (f n))
    (hc : ∀ n x, T.step n (f (n+1) x) = f n (T.step n x)) :
    ∃ σ : T.limit ≃+* T.limit, ∀ (x : T.limit) n, (σ x).val n = f n (x.val n) := by
  let g : ∀ n, R ⧸ T.level n ≃+* R ⧸ T.level n := fun n => RingEquiv.ofBijective (f n) (hf n)
  have hg (n : ℕ) (x : R ⧸ T.level (n+1)) :
      T.step n ((g (n+1)).symm x) = (g n).symm (T.step n x) := by
    apply (g n).injective
    rw [RingEquiv.apply_symm_apply]
    show f n (T.step n ((g (n+1)).symm x)) = T.step n x
    rw [← hc]
    exact congrArg (T.step n) ((g (n+1)).apply_symm_apply x)
  let F : T.limit →+* T.limit :=
    { toFun := fun x => ⟨fun n => f n (x.val n), by
        unfold System.limit
        rw [TauCeti.mem_ringTowerLimit]
        intro n
        exact (hc n _).trans (congrArg (f n) (T.compat x (Nat.le_succ n)))⟩
      map_one' := Subtype.ext (funext fun n => map_one _)
      map_zero' := Subtype.ext (funext fun n => map_zero _)
      map_add' := fun x y => Subtype.ext (funext fun n => map_add _ _ _)
      map_mul' := fun x y => Subtype.ext (funext fun n => map_mul _ _ _) }
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      exact Subtype.ext (funext fun n => (hf n).1 (congrArg (fun z : T.limit => z.val n) hxy))
    · intro x
      let y : T.limit := ⟨fun n => (g n).symm (x.val n), by
        unfold System.limit
        rw [TauCeti.mem_ringTowerLimit]
        intro n
        exact (hg n _).trans (congrArg (g n).symm (T.compat x (Nat.le_succ n)))⟩
      refine ⟨y, Subtype.ext (funext fun n => ?_)⟩
      exact (g n).apply_symm_apply (x.val n)
  exact ⟨RingEquiv.ofBijective F hF, fun x n => rfl⟩

variable (p : Nat.Primes) {A : Type*} [CommRing A] [Algebra S A]

private theorem rect_nil (n : ℕ) :
    Ideal.Quotient.mk (rectIdeal p A n n) (algebraMap S A h) ^ n = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem rect_scalar_unit (n : ℕ) (s : S) (hs : s ∈ scalars p) :
    IsUnit (Ideal.Quotient.mk (rectIdeal p A n n) (algebraMap S A s)) := by
  let π := Ideal.Quotient.mk (rectIdeal p A n n)
  let B := A ⧸ rectIdeal p A n n
  have hc := ((Nat.prime_iff_prime_int.mp p.property).coprime_iff_not_dvd.mpr
    ((scalars_mem p s).mp hs)).map (Int.castRingHom B)
  change IsCoprime (((p.val : ℤ) : B)) ((s.eval 1 : ℤ) : B) at hc
  rw [Int.cast_natCast] at hc
  obtain ⟨a,b,hab⟩ := hc
  have hu : IsUnit ((s.eval 1 : ℤ) : B) := by
    have hu : IsUnit (b * ((s.eval 1 : ℤ) : B)) := by
      rw [eq_sub_iff_add_eq'.mpr hab, sub_eq_add_neg]
      have ha : IsNilpotent (a * (p.val : B)) := ⟨n, by
        rw [mul_pow, ← map_natCast π, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
          (show (p.val : A)^n ∈ rectIdeal p A n n from Ideal.subset_span (Set.mem_insert _ _)), mul_zero]⟩
      exact ha.neg.isUnit_one_add
    exact isUnit_of_mul_isUnit_right hu
  have hd : h ∣ s - (s.eval 1 : ℤ) := by
    simpa only [h, map_one, show Polynomial.C (s.eval 1) = (s.eval 1 : ℤ) from
      map_intCast Polynomial.C _] using Polynomial.X_sub_C_dvd_sub_C_eval (p := s) (a := (1 : ℤ))
  obtain ⟨y, hy⟩ := map_dvd (π.comp (algebraMap S A)) hd
  rw [map_sub, map_intCast, RingHom.comp_apply, RingHom.comp_apply] at hy
  rw [sub_eq_iff_eq_add.mp hy]
  have hy : IsNilpotent (π (algebraMap S A h) * y) := ⟨n, by rw [mul_pow, rect_nil, zero_mul]⟩
  exact hy.isUnit_add_right_of_commute hu (Commute.all _ _)

private theorem complete_equiv (M : Submonoid A)
    (hu : ∀ n (s : M), IsUnit (Ideal.Quotient.mk (rectIdeal p A n n) s.val))
    (v : A →+* Localization M)
    (hmod : ∀ x, algebraMap A (Localization M) (algebraMap S A h) ∣
      v x - algebraMap A (Localization M) x)
    (w : (Localization M)ˣ)
    (hw : v (algebraMap S A h) = algebraMap A (Localization M) (algebraMap S A h) * w) :
    let T := diagSystem p A
    ∃ σ : T.limit ≃+* T.limit, ∀ n, ∃ l : Localization M →+* A ⧸ T.level n,
      (∀ x, l (algebraMap A (Localization M) x) = Ideal.Quotient.mk _ x) ∧
      ∀ x, (σ (T.of x)).val n = l (v x) := by
  let T := diagSystem p A
  let π (n : ℕ) := Ideal.Quotient.mk (T.level n)
  let l (n : ℕ) : Localization M →+* A ⧸ T.level n := IsLocalization.lift (g := π n) (hu n)
  have hl (n : ℕ) (x : A) : l n (algebraMap A (Localization M) x) = π n x :=
    IsLocalization.lift_eq _ _
  have ht (n : ℕ) : l n (v (algebraMap S A h)) = π n (algebraMap S A h) * l n w := by
    rw [hw, map_mul, hl]
  have hk (n : ℕ) : T.level n ≤ RingHom.ker ((l n).comp v) := by
    change rectIdeal p A n n ≤ _
    rw [rectIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, map_natCast, ← map_natCast (π n),
        ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, RingHom.comp_apply, ht, mul_pow,
        show π n (algebraMap S A h) ^ n = 0 from rect_nil p n, zero_mul]
  let f (n : ℕ) := Ideal.Quotient.lift (T.level n) ((l n).comp v) (fun _ hx => hk n hx)
  have hf (n : ℕ) (x : A) : f n (π n x) = l n (v x) := rfl
  have hb (n : ℕ) : Function.Bijective (f n) := by
    refine bijective_of_nilpotent (f n) (π n (algebraMap S A h)) n (rect_nil p n)
      (Units.map (l n).toMonoidHom w) (ht n) ?_
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hd := map_dvd (l n) (hmod a)
    rw [map_sub, hl, hl] at hd
    exact hd
  have hc (n : ℕ) (x : A ⧸ T.level (n+1)) : T.step n (f (n+1) x) = f n (T.step n x) := by
    have he : (T.step n).comp (l (n+1)) = l n := by
      apply IsLocalization.ringHom_ext M
      apply RingHom.ext
      intro y
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hl, hl]
      rfl
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun he (v a)
  obtain ⟨σ, hσ⟩ := limit_bijective T f hb hc
  exact ⟨σ, fun n => ⟨l n, hl n, fun x => (hσ _ n).trans (hf n x)⟩⟩

end Completion

section CompleteParameter
variable (p : Nat.Primes) (e : ℕ)
local notation "R" => MvPolynomial (Fin e) (Sp p)
local notation "c" => algebraMap S R
local notation "M" => Submonoid.map c (scalars p)
local notation "LP" => Localization M
local notation "j" => algebraMap R LP

/-- Paper: Complete Lemma A.7.2.3, p. 574. The signed substitution descends to the
diagonal limit. The correction term for a nonconstant equation is divisible by h. -/
public theorem exists_substitution (J : Ideal R) (b : ℤ) (hb : ¬ (p.val : ℤ) ∣ b)
    (hq : IsUnit (algebraMap S (envelopeComplete p J) Polynomial.X)) :
    ∃ σ : envelopeComplete p J ≃+* envelopeComplete p J,
      (∀ i, σ ((diagSystem p (envelopeAlg p J)).of (algebraMap R _ (MvPolynomial.X i))) =
        (diagSystem p (envelopeAlg p J)).of (algebraMap R _ (MvPolynomial.X i))) ∧
      σ (algebraMap S _ Polynomial.X) = (hq.unit ^ b : _ˣ).val := by
  let E := envelopeAlg p J
  let N := Submonoid.map (algebraMap R E) M
  let D := Localization N
  let ι := algebraMap E D
  let T := diagSystem p E
  let k : LP →+* D := IsLocalization.map («M» := M) (T := N) D (algebraMap R E)
    (fun {x} hx => ⟨x, hx, rfl⟩)
  have hk (x) : k (j x) = ι (algebraMap R E x) :=
    IsLocalization.map_eq («M» := M) (T := N) (g := algebraMap R E)
      (fun {x} hx => ⟨x, hx, rfl⟩) x
  obtain ⟨v, hv, hmod⟩ := exists_E p e J b hb k hk
  have hn (n : ℕ) (s : N) : IsUnit (Ideal.Quotient.mk (rectIdeal p E n n) s.val) := by
    obtain ⟨_, _, ⟨a, ha, rfl⟩, rfl⟩ := s
    exact rect_scalar_unit p n a ha
  have hw := unit_weight p e b hb 1
  rw [pow_one] at hw
  have ht : v (algebraMap S E h) = ι (algebraMap S E h) * (hw.map k).unit.val := by
    rw [IsScalarTower.algebraMap_apply S R E, hv, subst_h, k.map_mul, hk, IsUnit.unit_spec]
  obtain ⟨σ, hσ⟩ := complete_equiv p N hn v hmod _ ht
  refine ⟨σ, fun i => Subtype.ext (funext fun n => ?_), Subtype.ext (funext fun n => ?_)⟩
  · obtain ⟨l, hl, hlv⟩ := hσ n
    change (σ (T.of (algebraMap R E (MvPolynomial.X i)))).val n = (T.of (algebraMap R E (MvPolynomial.X i))).val n
    rw [hlv, hv, subst_X, hk, hl]
    rfl
  · obtain ⟨l, hl, hlv⟩ := hσ n
    let π : T.limit →+* E ⧸ T.level n := (Pi.evalRingHom _ n).comp T.limit.subtype
    let q := (unit_q p e).unit
    have he : Units.map (l.comp k).toMonoidHom q = Units.map π.toMonoidHom hq.unit := by
      apply Units.ext
      change l (k (j (c Polynomial.X))) = π hq.unit.val
      rw [hk, hl, IsUnit.unit_spec]
      rfl
    change (σ (T.of (algebraMap R E (c Polynomial.X)))).val n = π (hq.unit ^ b : _ˣ).val
    rw [hlv, hv, subst_q]
    change (Units.map (l.comp k).toMonoidHom (q ^ b)).val =
      (Units.map π.toMonoidHom (hq.unit ^ b)).val
    exact congrArg Units.val ((map_zpow (Units.map (l.comp k).toMonoidHom) q b).trans
      ((congrArg (fun z => z ^ b) he).trans (map_zpow (Units.map π.toMonoidHom) hq.unit b).symm))

end CompleteParameter
end ScalarLocalization
end Masullo.ADI.Scholze.GraphSubstitution
