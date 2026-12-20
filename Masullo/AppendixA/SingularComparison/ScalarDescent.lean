module

public import Masullo.AppendixA.SingularComparison.ElementaryDivisors
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Masullo.AppendixA.SingularComparison.ScalarDescent_Imports

/-! Complete, Appendix A.

ADI v1, §7.5.1 "The support of torsion away from `q = 1`", Part 2b, pp. 99–100 (TeX lines
7431–7487): Example 7.5.1 (display (7.5.10)), faithful flatness of `D_p → A_inf` and
`D_p[1/h] → A_inf[1/μ]`, the scalar-descent helper `betti_scalar_descent` for Lemma 7.5.11
(`lem:i7-betti-descent`), and the joint non-vacuity witness for §7.5 Part 2.

Displays: (7.5.10).

Conventions are in the headers of `Sec7f` and `Sec7g`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h)
open Masullo.ADI.Globalization Masullo.ADI.Comparison Masullo.ADI.Primewise
open Masullo.ADII.Scholze (valuationRing IsRootSystem mu)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct Matrix
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "DpH[" p "]" => Localization.Away (algebraMap S (AdicCompletion (phIdeal p S) S) h)
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)

/-! ### Example 7.5.1: torsion elementary divisors -/

section TorsionExample

/-- Paper: Complete Example A.7.5.11, p. 590, display (ADI 7.5.10). First `2 × 2` differential `diag(2, 2)` over
`ℤ⟦h⟧`. -/
@[expose] def torsionMat0 : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ) :=
  !![2, 0; 0, 2]

/-- Paper: Complete Example A.7.5.11, p. 590, display (ADI 7.5.10). Second `2 × 2` differential `[[2, h], [0, 2]]`
over `ℤ⟦h⟧`. -/
@[expose] def torsionMat1 : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ) :=
  !![2, PowerSeries.X; 0, 2]

section SubstitutionHelpers

private theorem rel344_99_ringHom_ext {R : Type*} [CommRing R]
    (f g : PowerSeries ℤ →+* PowerSeries R) (hX : f PowerSeries.X = g PowerSeries.X)
    (hf : ∀ n : ℕ, Ideal.map f (Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ n) ≤
      Ideal.span {(PowerSeries.X : PowerSeries R)} ^ n)
    (hg : ∀ n : ℕ, Ideal.map g (Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ n) ≤
      Ideal.span {(PowerSeries.X : PowerSeries R)} ^ n) : f = g := by
  have hpoly : f.comp Polynomial.coeToPowerSeries.ringHom =
      g.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro z
      have hz : PowerSeries.C z = (z : PowerSeries ℤ) := map_intCast PowerSeries.C z
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hz, map_intCast]
    · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X] using hX
  ext φ : 1
  apply PowerSeries.ext
  intro n
  let t : PowerSeries ℤ := φ.trunc (n + 1)
  have ht : φ - t ∈ Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ (n + 1) := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hi, sub_self]
  have hcoeff (s : PowerSeries ℤ →+* PowerSeries R)
      (hs : Ideal.map s (Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ (n + 1)) ≤
        Ideal.span {(PowerSeries.X : PowerSeries R)} ^ (n + 1)) :
      PowerSeries.coeff n (s φ) = PowerSeries.coeff n (s t) := by
    have hm := hs (Ideal.mem_map_of_mem s ht)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hm
    simpa only [map_sub, sub_eq_zero] using hm n (Nat.lt_succ_self n)
  rw [hcoeff f (hf _), hcoeff g (hg _)]
  exact congrArg (PowerSeries.coeff n) (DFunLike.congr_fun hpoly (φ.trunc (n + 1)))

end SubstitutionHelpers

/-- Paper: Complete Example A.7.5.11, p. 590. The substitution `s_r(q) = qʳ` on `ℤ⟦h⟧` (`q = 1 + h`),
characterized by `h`-adic continuity and sending `1 + h` to `(1 + h)ʳ` (using that `1 + h` is a
unit of `ℤ⟦h⟧`). -/
theorem exists_psParamSubst (r : ℤ) :
    ∃! s : PowerSeries ℤ →+* PowerSeries ℤ,
      (∃ u : (PowerSeries ℤ)ˣ, (u : PowerSeries ℤ) = 1 + PowerSeries.X ∧
        s (1 + PowerSeries.X) = (u ^ r : (PowerSeries ℤ)ˣ)) ∧
      ∀ n : ℕ, Ideal.map s (Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ n) ≤
        Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ n := by
  obtain ⟨u, hu⟩ : IsUnit (1 + PowerSeries.X : PowerSeries ℤ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one
  let a : PowerSeries ℤ := (↑(u ^ r) : PowerSeries ℤ) - 1
  have ha : a = (↑(u ^ r) : PowerSeries ℤ) - 1 := rfl
  have hu0 : Units.map PowerSeries.constantCoeff.toMonoidHom u = 1 := by
    apply Units.ext
    change PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1
    rw [hu, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
  have ha0 : PowerSeries.constantCoeff a = 0 := by
    have hpow := congrArg Units.val
      (map_zpow (Units.map PowerSeries.constantCoeff.toMonoidHom) u r)
    change PowerSeries.constantCoeff (↑(u ^ r) : PowerSeries ℤ) =
      (↑((Units.map PowerSeries.constantCoeff.toMonoidHom u) ^ r) : ℤ) at hpow
    rw [hu0, one_zpow, Units.val_one] at hpow
    rw [ha, map_sub, hpow, map_one, sub_self]
  let s : PowerSeries ℤ →+* PowerSeries ℤ :=
    (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero ha0)).toRingHom
  have hsX : s PowerSeries.X = a := PowerSeries.substAlgHom_X _
  have hs (n : ℕ) : Ideal.map s (Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ n) ≤
      Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ n := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, hsX]
    apply Ideal.pow_right_mono
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff]
    exact ha0
  refine ⟨s, ⟨⟨u, hu, ?_⟩, hs⟩, ?_⟩
  · rw [map_add, map_one, hsX, ha, add_comm (1 : PowerSeries ℤ), sub_add_cancel]
  · rintro f ⟨⟨v, hv, hf⟩, hfil⟩
    have huv : v = u := Units.ext (hv.trans hu.symm)
    rw [huv, map_add, map_one] at hf
    apply rel344_99_ringHom_ext f s _ hfil hs
    rw [hsX, ha, ← hf, add_sub_cancel_left]

/-- Paper: Complete Example A.7.5.11, p. 590. The substitution `s_r : ℤ⟦h⟧ → ℤ⟦h⟧`, `q ↦ qʳ`. -/
def psParamSubst (r : ℤ) : PowerSeries ℤ →+* PowerSeries ℤ :=
  (exists_psParamSubst r).exists.choose

/-- Paper: Complete Example A.7.5.11, p. 590. `[r]_q = (qʳ − 1)/(q − 1) ∈ ℤ⟦h⟧`, the unique element with
`h · [r]_q = s_r(h)`. -/
theorem exists_psQInt (r : ℤ) :
    ∃! a : PowerSeries ℤ, PowerSeries.X * a = psParamSubst r PowerSeries.X := by
  let I : Ideal (PowerSeries ℤ) := Ideal.span {PowerSeries.X}
  have hm : psParamSubst r PowerSeries.X ∈ I := by
    have hfil := (exists_psParamSubst r).exists.choose_spec.2 1
    rw [pow_one] at hfil
    exact hfil (Ideal.mem_map_of_mem (psParamSubst r) (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨a, ha.symm, fun b hb ↦ ?_⟩
  exact mul_left_cancel₀ PowerSeries.X_ne_zero (hb.trans ha)

/-- Paper: Complete Example A.7.5.11, p. 590. The `q`-integer `[r]_q` in `ℤ⟦h⟧`. -/
def psQInt (r : ℤ) : PowerSeries ℤ :=
  (exists_psQInt r).exists.choose

/-- Paper: Complete Example A.7.5.11, p. 590. The intertwining matrix `L_r = diag(1, [r]_q)`. -/
@[expose] def torsionLr (r : ℤ) : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ) :=
  !![1, 0; 0, psQInt r]

section TorsionSubstitution

open PowerSeries

private theorem sd356_X_mul (r : ℤ) : X * psQInt r = psParamSubst r X :=
  (exists_psQInt r).exists.choose_spec

private theorem sd356_qpow (r : ℤ) (u : (PowerSeries ℤ)ˣ)
    (hu : (u : PowerSeries ℤ) = 1 + X) :
    psParamSubst r (1 + X) = (↑(u ^ r) : PowerSeries ℤ) := by
  obtain ⟨v, hv, h⟩ := (exists_psParamSubst r).exists.choose_spec.1
  exact (Units.ext (hv.trans hu.symm) : v = u) ▸ h

private theorem sd356_qmul (r s : ℤ) :
    psQInt r * psParamSubst r (psQInt s) = psQInt (r * s) := by
  obtain ⟨u, hu, _⟩ := (exists_psParamSubst r).exists.choose_spec.1
  have hm : Units.map (psParamSubst r).toMonoidHom u = u ^ r := by
    apply Units.ext
    exact (congrArg (psParamSubst r) hu).trans (sd356_qpow r u hu)
  apply X_mul_cancel
  rw [← mul_assoc, sd356_X_mul, ← map_mul, sd356_X_mul, sd356_X_mul]
  have he : psParamSubst r (psParamSubst s (1 + X)) = psParamSubst (r * s) (1 + X) := by
    rw [sd356_qpow s u hu, sd356_qpow (r * s) u hu]
    have hp := congrArg Units.val (map_zpow (Units.map (psParamSubst r).toMonoidHom) u s)
    rw [hm, ← zpow_mul] at hp
    exact hp
  simp only [map_add, map_one, add_right_inj] at he
  exact he

private theorem sd356_constant (r : ℤ) : constantCoeff (psQInt r) = r := by
  obtain ⟨u, hu, _⟩ := (exists_psParamSubst r).exists.choose_spec.1
  have hq : 1 + X * psQInt r = (↑(u ^ r) : PowerSeries ℤ) := by
    rw [sd356_X_mul, ← sd356_qpow r u hu, map_add, map_one]
  obtain ⟨n, rfl | rfl⟩ := r.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, hu] at hq
    simpa only [map_add, coeff_one, one_ne_zero, ite_false, coeff_one_mul, coeff_one_X,
      constantCoeff_X, mul_zero, zero_add, add_zero, one_mul, coeff_one_pow, map_one,
      one_pow, mul_one] using congrArg (coeff 1) hq
  · have hprod : (1 + X * psQInt (-(n : ℤ))) * (1 + X) ^ n = (1 : PowerSeries ℤ) := by
      rw [hq, ← hu, zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
    have hc := congrArg (coeff 1) hprod
    simp only [coeff_one_mul, map_add, coeff_one, one_ne_zero, ite_false, coeff_one_X,
      map_pow, map_mul, constantCoeff_X, map_one, coeff_one_pow, one_pow, mul_one,
      zero_mul, mul_zero, zero_add, add_zero, one_mul] at hc
    exact eq_neg_of_add_eq_zero_left hc

private theorem sd356_filtered {R T : Type} [CommRing R] [CommRing T]
    (f : PowerSeries R →+* PowerSeries T) (hf : X ∣ f X) (n : ℕ) :
    Ideal.map f (Ideal.span {(X : PowerSeries R)} ^ n) ≤
      Ideal.span {(X : PowerSeries T)} ^ n := by
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  apply Ideal.pow_right_mono
  rwa [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]

private theorem sd356_ext (r : ℤ)
    (f g : PowerSeries (Localization.Away r) →+* PowerSeries (Localization.Away r))
    (he : f X = g X) (hd : X ∣ f X) : f = g := by
  let R := Localization.Away r
  have hc : f.comp C = g.comp C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    exact Subsingleton.elim _ _
  have hp : f.comp Polynomial.coeToPowerSeries.ringHom =
      g.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro z
      simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C] using RingHom.congr_fun hc z
    · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X] using he
  refine RingHom.ext fun a ↦ PowerSeries.ext fun k ↦ ?_
  let n := k + 1
  have ht := RingHom.congr_fun hp (trunc n a)
  simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] at ht
  have hfa := congrArg f (eq_X_pow_mul_shift_add_trunc n a)
  have hga := congrArg g (eq_X_pow_mul_shift_add_trunc n a)
  have hd' : (X : PowerSeries R) ^ n ∣ f a - g a := by
    rw [hfa, hga, map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← he, ht,
      add_sub_add_right_eq_sub, ← mul_sub]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd n) _
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.mp hd' k (Nat.lt_succ_self k)

private theorem sd356_bijective {R : Type} [CommRing R] (f : PowerSeries R)
    (h₀ : constantCoeff f = 0) (h₁ : IsUnit (coeff 1 f)) :
    Function.Bijective (fun y : PowerSeries R ↦ y.subst f) := by
  let inv := f.substInvOfIsUnit h₁
  have hf := HasSubst.of_constantCoeff_zero' h₀
  have hi : HasSubst inv := HasSubst.substInvOfIsUnit f h₁
  refine ⟨Function.LeftInverse.injective (g := fun y : PowerSeries R ↦ y.subst inv) ?_,
    Function.RightInverse.surjective (g := fun y : PowerSeries R ↦ y.subst inv) ?_⟩
  · intro y
    dsimp only
    rw [subst_comp_subst_apply hf hi, f.subst_substInvOfIsUnit_right h₀ h₁, X_subst]
  · intro y
    dsimp only
    rw [subst_comp_subst_apply hi hf, f.subst_substInvOfIsUnit_left h₀ h₁, X_subst]

private theorem sd356_extension (r : ℤ) :
    let F := PowerSeries.map (algebraMap ℤ (Localization.Away r))
    IsUnit (F (psQInt r)) ∧
      ∃ s : PowerSeries (Localization.Away r) →+* PowerSeries (Localization.Away r),
        s.comp F = F.comp (psParamSubst r) ∧
        (∀ n : ℕ, Ideal.map s (Ideal.span {X} ^ n) ≤ Ideal.span {X} ^ n) ∧
        (∀ s' : PowerSeries (Localization.Away r) →+* PowerSeries (Localization.Away r),
          s'.comp F = F.comp (psParamSubst r) →
          (∀ n : ℕ, Ideal.map s' (Ideal.span {X} ^ n) ≤ Ideal.span {X} ^ n) → s' = s) ∧
        Function.Bijective s := by
  intro F
  have hu : IsUnit (constantCoeff (F (psQInt r))) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, sd356_constant]
    exact IsLocalization.Away.algebraMap_isUnit _
  let a := X * F (psQInt r)
  have ha : constantCoeff a = 0 := by rw [map_mul, constantCoeff_X, zero_mul]
  let s : PowerSeries (Localization.Away r) →+* PowerSeries (Localization.Away r) :=
    (substAlgHom (HasSubst.of_constantCoeff_zero' ha)).toRingHom
  have hs : s X = a := substAlgHom_X _
  have he : s.comp F = F.comp (psParamSubst r) := by
    have hx : (s.comp F) X = (F.comp (psParamSubst r)) X := by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← sd356_X_mul, map_mul, map_X, hs]
    have hd : X ∣ (s.comp F) X := by rw [RingHom.comp_apply, map_X, hs]; exact dvd_mul_right _ _
    exact rel344_99_ringHom_ext _ _ hx (sd356_filtered _ hd) (sd356_filtered _ (hx ▸ hd))
  have hd : X ∣ s X := by rw [hs]; exact dvd_mul_right _ _
  refine ⟨isUnit_iff_constantCoeff.mpr hu, s, he, sd356_filtered _ hd, ?_, ?_⟩
  · intro s' hs' _
    have hx := RingHom.congr_fun (hs'.trans he.symm) X
    rw [RingHom.comp_apply, RingHom.comp_apply, map_X] at hx
    exact sd356_ext r s' s hx (hx.symm ▸ hd)
  · have hfun : ⇑s = (fun y : PowerSeries (Localization.Away r) ↦ y.subst a) :=
      coe_substAlgHom (HasSubst.of_constantCoeff_zero' ha)
    rw [hfun]
    exact sd356_bijective a ha (by
      rw [coeff_one_mul, coeff_one_X, constantCoeff_X, mul_zero, add_zero, one_mul]
      exact hu)

end TorsionSubstitution

section TorsionCokernels

variable {R : Type} [CommRing R]

private theorem sd356_entries (φ : PowerSeries ℤ →+* R) (x : PowerSeries ℤ) :
    let f := Matrix.toLin' ((!![2, x; 0, 2]).map φ)
    (∀ v, f v 0 = 2 * v 0 + φ x * v 1) ∧ (∀ v, f v 1 = 2 * v 1) := by
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_ofNat, map_zero, zero_mul, zero_add, implies_true, and_self]

private theorem sd356_diagonal (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R))
    (h₀ : ∀ v, f v 0 = 2 * v 0) (h₁ : ∀ v, f v 1 = 2 * v 1) :
    Nonempty (((Fin 2 → R) ⧸ LinearMap.range f) ≃ₗ[R]
      ((R ⧸ Ideal.span {(2 : R)}) × (R ⧸ Ideal.span {(2 : R)}))) := by
  let I := Ideal.span {(2 : R)}
  let π : (Fin 2 → R) →ₗ[R] ((R ⧸ I) × (R ⧸ I)) :=
    (I.mkQ.comp (LinearMap.proj 0)).prod (I.mkQ.comp (LinearMap.proj 1))
  have hπ (v) : π v = (I.mkQ (v 0), I.mkQ (v 1)) := rfl
  have hs : Function.Surjective π := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := I.mkQ_surjective a
    obtain ⟨y, rfl⟩ := I.mkQ_surjective b
    exact ⟨![x, y], rfl⟩
  have hk : LinearMap.range f = LinearMap.ker π := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker, hπ, Prod.mk_eq_zero, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨_, h₀ w⟩, ⟨_, h₁ w⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨![x, y], funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · exact (h₀ _).trans hx.symm
      · exact (h₁ _).trans hy.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (π.quotKerEquivOfSurjective hs)⟩

-- The row (2, -u) kills the second column and takes the first to 4.
private theorem sd356_triangular (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (u : R)
    (hu : IsUnit u) (h₀ : ∀ v, f v 0 = 2 * v 0 + u * v 1) (h₁ : ∀ v, f v 1 = 2 * v 1) :
    Nonempty (((Fin 2 → R) ⧸ LinearMap.range f) ≃ₗ[R] (R ⧸ Ideal.span {(4 : R)})) := by
  let I := Ideal.span {(4 : R)}
  let row : (Fin 2 → R) →ₗ[R] R := (2 : R) • LinearMap.proj 0 - u • LinearMap.proj 1
  let π := I.mkQ.comp row
  have hπ (v) : π v = I.mkQ (2 * v 0 - u * v 1) := rfl
  have hs : Function.Surjective π := by
    intro a
    obtain ⟨x, rfl⟩ := I.mkQ_surjective a
    obtain ⟨y, hy⟩ := hu.dvd (a := -x)
    refine ⟨![0, y], ?_⟩
    rw [hπ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, ← hy,
      mul_zero, zero_sub, neg_neg]
  have hk : LinearMap.range f = LinearMap.ker π := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker, hπ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w 0, by rw [h₀, h₁]; ring⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hu.dvd (a := v 0 - 2 * x)
      refine ⟨![x, y], funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · rw [h₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, ← hy]
        ring
      · rw [h₁, Matrix.cons_val_one, Matrix.cons_val_zero]
        apply hu.mul_right_inj.mp
        linear_combination hx - 2 * hy
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (π.quotKerEquivOfSurjective hs)⟩

private theorem sd356_distinct (hd : ¬ (4 : R) ∣ 2) :
    ¬ Nonempty (((R ⧸ Ideal.span {(2 : R)}) × (R ⧸ Ideal.span {(2 : R)})) ≃ₗ[R]
      (R ⧸ Ideal.span {(4 : R)})) := by
  let I := Ideal.span {(2 : R)}
  let J := Ideal.span {(4 : R)}
  have hz (a : R ⧸ I) : (2 : R) • a = 0 := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective a
    rw [← map_smul, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  rintro ⟨e⟩
  obtain ⟨⟨a, b⟩, hab⟩ := e.surjective (J.mkQ 1)
  have he : (2 : R) • J.mkQ 1 = 0 := by
    have hv : (2 : R) • (a, b) = (0 : (R ⧸ I) × (R ⧸ I)) := Prod.ext (hz a) (hz b)
    rw [← hab, ← map_smul, hv, map_zero]
  rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact hd (Ideal.mem_span_singleton.mp he)

private theorem sd356_laurent : ¬ (4 : LaurentSeries ℤ) ∣ 2 := by
  rintro ⟨x, hx⟩
  have hc := congrArg (fun y : LaurentSeries ℤ ↦ y.coeff 0) hx
  simp only [show (4 : LaurentSeries ℤ) = 2 + 2 by norm_num, add_mul, two_mul] at hc
  rw [← one_add_one_eq_two] at hc
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_one, ↓reduceIte] at hc
  omega

private theorem sd356_det (r : ℤ) (φ : PowerSeries ℤ →+* R) :
    ((torsionLr r).map φ).det = φ (psQInt r) := by
  simp only [Matrix.det_fin_two, Matrix.map_apply, torsionLr, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, one_mul, zero_mul, sub_zero]

end TorsionCokernels

/-- Paper: Complete Example A.7.5.11, p. 590, display (ADI 7.5.10), TeX 7433–7454. The two complexes
`D² → D²` with differentials `A₀`, `A₁` have the same special fiber, are acyclic modulo `hᵐ`
after inverting `m!` for `m ≥ 2`, admit the compatible semilinear operations `L_r` satisfying
`L_r s_r(A_j) = A_j L_r` and `[r]_q [s]_{qʳ} = [rs]_q` (which are semilinear automorphisms after
inverting `r` and completing in `h` — both the matrix determinant is a unit and the continuous
substitution `s_r` on `ℤ[1/r]⟦h⟧` is bijective — and have invertible linearization after inverting
`[p]_q` for `r = p`), yet over `L = D[1/h]` their cokernels are `(L/2L)²` and `L/4L`, which are not
isomorphic. -/
theorem torsion_example :
    torsionMat0.map PowerSeries.constantCoeff = torsionMat1.map PowerSeries.constantCoeff ∧
    (∀ m : ℕ, 2 ≤ m →
      let Qm := PowerSeries ℤ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ m}
      let φ := (algebraMap Qm (Localization.Away ((m.factorial : ℕ) : Qm))).comp
        (Ideal.Quotient.mk _)
      IsUnit (torsionMat0.map φ).det ∧ IsUnit (torsionMat1.map φ).det) ∧
    (∀ r : ℤ, r ≠ 0 →
      torsionLr r * torsionMat0.map (psParamSubst r) = torsionMat0 * torsionLr r ∧
      torsionLr r * torsionMat1.map (psParamSubst r) = torsionMat1 * torsionLr r ∧
      IsUnit (torsionLr r |>.map (PowerSeries.map (algebraMap ℤ (Localization.Away r)))).det ∧
      ∃ s : PowerSeries (Localization.Away r) →+* PowerSeries (Localization.Away r),
        s.comp (PowerSeries.map (algebraMap ℤ (Localization.Away r))) =
          (PowerSeries.map (algebraMap ℤ (Localization.Away r))).comp (psParamSubst r) ∧
        (∀ n : ℕ,
          Ideal.map s (Ideal.span {(PowerSeries.X : PowerSeries (Localization.Away r))} ^ n) ≤
            Ideal.span {(PowerSeries.X : PowerSeries (Localization.Away r))} ^ n) ∧
        (∀ s' : PowerSeries (Localization.Away r) →+* PowerSeries (Localization.Away r),
          s'.comp (PowerSeries.map (algebraMap ℤ (Localization.Away r))) =
            (PowerSeries.map (algebraMap ℤ (Localization.Away r))).comp (psParamSubst r) →
          (∀ n : ℕ,
            Ideal.map s' (Ideal.span {(PowerSeries.X : PowerSeries (Localization.Away r))} ^ n) ≤
              Ideal.span {(PowerSeries.X : PowerSeries (Localization.Away r))} ^ n) →
          s' = s) ∧
        Function.Bijective s) ∧
    (∀ r s : ℤ, psQInt r * psParamSubst r (psQInt s) = psQInt (r * s)) ∧
    (∀ p : Nat.Primes,
      IsUnit (torsionLr p.val |>.map (algebraMap (PowerSeries ℤ)
        (Localization.Away (psQInt p.val)))).det) ∧
    (let f₀ := Matrix.toLin' (torsionMat0.map (algebraMap (PowerSeries ℤ) (LaurentSeries ℤ)))
     let f₁ := Matrix.toLin' (torsionMat1.map (algebraMap (PowerSeries ℤ) (LaurentSeries ℤ)))
     Nonempty (((Fin 2 → LaurentSeries ℤ) ⧸ LinearMap.range f₀) ≃ₗ[LaurentSeries ℤ]
       ((LaurentSeries ℤ ⧸ Ideal.span {(2 : LaurentSeries ℤ)}) ×
         (LaurentSeries ℤ ⧸ Ideal.span {(2 : LaurentSeries ℤ)}))) ∧
     Nonempty (((Fin 2 → LaurentSeries ℤ) ⧸ LinearMap.range f₁) ≃ₗ[LaurentSeries ℤ]
       (LaurentSeries ℤ ⧸ Ideal.span {(4 : LaurentSeries ℤ)})) ∧
     ¬ Nonempty (((Fin 2 → LaurentSeries ℤ) ⧸ LinearMap.range f₀) ≃ₗ[LaurentSeries ℤ]
       ((Fin 2 → LaurentSeries ℤ) ⧸ LinearMap.range f₁))) := by
  refine ⟨?_, ?_, ?_, sd356_qmul, ?_, ?_⟩
  · apply Matrix.ext
    simp only [Fin.forall_fin_two, Matrix.map_apply, torsionMat0, torsionMat1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, PowerSeries.constantCoeff_X, map_zero, and_self]
  · intro m hm Qm φ
    have hu : IsUnit (algebraMap Qm (Localization.Away (m.factorial : Qm)) m.factorial) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_natCast] at hu
    have h₂ : IsUnit (2 : Localization.Away (m.factorial : Qm)) := by
      simpa only [Nat.cast_ofNat] using
        isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by decide : 0 < 2) hm)) hu
    simp only [Matrix.det_fin_two, Matrix.map_apply, torsionMat0, torsionMat1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, map_zero, mul_zero, sub_zero]
    exact ⟨h₂.mul h₂, h₂.mul h₂⟩
  · intro r _
    obtain ⟨hu, he⟩ := sd356_extension r
    refine ⟨?_, ?_, by rw [sd356_det]; exact hu, he⟩ <;>
      apply Matrix.ext <;>
      simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
        torsionMat0, torsionMat1, torsionLr, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_ofNat, map_zero, mul_zero, zero_mul, one_mul, mul_one,
        add_zero, zero_add, sd356_X_mul, mul_comm (psQInt r) 2, and_self]
  · intro p
    rw [sd356_det]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro f₀ f₁
    let φ := algebraMap (PowerSeries ℤ) (LaurentSeries ℤ)
    obtain ⟨ha, hb⟩ := sd356_entries φ 0
    simp only [map_zero, zero_mul, add_zero] at ha
    have h₀ := sd356_diagonal f₀ ha hb
    obtain ⟨hc, hd⟩ := sd356_entries φ PowerSeries.X
    have h₁ := sd356_triangular f₁ (φ PowerSeries.X) (IsLocalization.Away.algebraMap_isUnit _) hc hd
    refine ⟨h₀, h₁, ?_⟩
    rintro ⟨e⟩
    exact sd356_distinct sd356_laurent ⟨h₀.some.symm ≪≫ₗ e ≪≫ₗ h₁.some⟩

end TorsionExample

/-! ### Lemma 7.5.11: scalar descent of the Betti elementary divisors -/

section BettiDescent

section PeriodMapHelpers

private theorem rel344_99_shToDp_h (p : Nat.Primes) :
    shToDp p (algebraMap S (AdicCompletion (Ideal.span (Set.singleton h)) S) h) =
      algebraMap S Dp[p] h := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [shToDp_def, AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of, Ideal.Quotient.factor_mk]

end PeriodMapHelpers

/-- Paper: Complete proof of Lemma A.7.5.12, p. 590. The coefficient map `D_p → A_inf` sending `h ↦ μ` is
faithfully flat, and remains faithfully flat after inverting `h` on the source and `μ` on the
target (`D_p[1/h] → A_inf[1/μ]`). -/
theorem periodMapDp_faithfullyFlat (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    (letI : Algebra Dp[p] (Ainf(p.val, C)) := (periodMapDp p C ε hε).toAlgebra
     Module.FaithfullyFlat Dp[p] (Ainf(p.val, C))) ∧
    (letI : Algebra DpH[p] (Localization.Away (mu p.val C ε)) :=
       (periodMapDpH p C ε hε).toAlgebra
     Module.FaithfullyFlat DpH[p] (Localization.Away (mu p.val C ε))) := by
  let f := periodMapDp p C ε hε
  let x := algebraMap S Dp[p] h
  let A := Localization.Away (mu p.val C ε)
  have hx : f x = mu p.val C ε := calc
    f x = f (shToDp p (algebraMap S (AdicCompletion (Ideal.span {h}) S) h)) :=
      congrArg f (rel344_99_shToDp_h p).symm
    _ = Masullo.ADII.Scholze.periodBase p.val C ε hε
        (algebraMap S (AdicCompletion (Ideal.span {h}) S) h) :=
      RingHom.congr_fun (periodMapDp_spec p C ε hε).1 _
    _ = mu p.val C ε := Masullo.ADII.Scholze.periodBase_h p.val C ε hε
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  have heX : e x = PowerSeries.X := (he h).trans (toAp_h p)
  have hcomp := Masullo.ADII.Scholze.periodBaseDp_unique p.val C ε hε
    (f.comp e.symm.toRingHom) (by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← heX,
        e.symm_apply_apply, hx])
  have hf : f.FaithfullyFlat := by
    have heq : (f.comp e.symm.toRingHom).comp e.toRingHom = f :=
      RingHom.ext fun y ↦ congrArg f (e.symm_apply_apply y)
    rw [← heq, hcomp]
    exact RingHom.FaithfullyFlat.stableUnderComposition e.toRingHom _
      (RingHom.FaithfullyFlat.of_bijective (f := e.toRingHom) e.bijective)
      (Masullo.ADII.Scholze.periodBaseDp_faithfullyFlat p.val C ε hε)
  have : IsLocalization.Away (f x) A := by
    rw [hx]
    exact inferInstanceAs (IsLocalization.Away (mu p.val C ε) A)
  have hfA : (IsLocalization.Away.map DpH[p] A f x).FaithfullyFlat :=
    RingHom.FaithfullyFlat.isStableUnderBaseChange.localizationPreserves.away f x DpH[p] A hf
  have heq : IsLocalization.Away.map DpH[p] A f x = periodMapDpH p C ε hε := by
    apply (exists_periodMapDpH p C ε hε).unique _ (periodMapDpH_spec p C ε hε)
    exact IsLocalization.map_comp («S» := DpH[p]) (Q := A) (g := f) _
  rw [heq] at hfA
  exact ⟨hf, hfA⟩

/-- Paper: Complete Lemma A.7.5.12, p. 590 (`lem:i7-betti-descent`). The scalar-extension comparison input
at every prime `p ∤ N`: an `A_inf`-complex `K` isomorphic to `CD ⊗^L_D A_inf` whose cohomology
after inverting `μ = [ε] − 1` matches `Hⁱ(Y(ℂ), ℤ) ⊗_ℤ A_inf[1/μ]`. -/
@[expose] def HasScalarComparisons (N : ℕ+) {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) : Prop :=
  ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C)
      (_ : IsAlgClosed C) (_ : NormedAlgebra ℚ_[p.val] C)
      (_ : Fact ¬IsUnit ((p.val : ℕ) : valuationRing C))
      (_ : IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C))
      (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
      (K : CochainComplex (ModuleCat.{0} (Ainf(p.val, C))) ℤ),
      Nonempty ((totalDerivedExtensionScalars.{0, 0, 0}
          ((periodMapDp p C ε hε).comp (bettiDToDp N p hpN))).functor.obj
            (DerivedCategory.Q.obj CD) ≅ DerivedCategory.Q.obj K) ∧
      ∀ i : ℤ, Nonempty ((Localization.Away (mu p.val C ε) ⊗[Ainf(p.val, C)] K.homology i) ≃ₗ[
          Localization.Away (mu p.val C ε)]
        (Localization.Away (mu p.val C ε) ⊗[ℤ] bettiCoh g i))

-- TODO(later): derive HasScalarComparisons from proper RΓ(AΩ) and the integral étale comparison
-- after inverting μ (7.5.11).

section PidDescent

-- The first nonzero Fitting ideal detects the free rank. Removing the free factor
-- then lets us read the primary multiplicities from the torsion module alone.
open TauCeti

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

-- Choose only the nonzero cyclic summands in the structure theorem.
private theorem sd_decompose (R U : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup U] [Module R U] [Module.Finite R U] :
    ∃ (r : ℕ) (α : Type) (_ : Fintype α) (p : α → R) (e : α → ℕ),
      (∀ i, Irreducible (p i)) ∧ (∀ i, e i ≠ 0) ∧
      Nonempty (U ≃ₗ[R] (∀ i, R ⧸ Ideal.span {p i ^ e i}) × (Fin r → R)) := by
  classical
  obtain ⟨r, α, _, p, hp, e, ⟨u⟩⟩ := Module.equiv_free_prod_directSum R U
  let β := {i // e i ≠ 0}
  let A := fun i ↦ R ⧸ Ideal.span {p i ^ e i}
  let f : (∀ i, A i) →ₗ[R] (∀ i : β, A i.val) := LinearMap.pi fun i ↦ LinearMap.proj i.val
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      funext i
      by_cases hi : e i ≠ 0
      · exact congrFun h ⟨i, hi⟩
      · have htop : Ideal.span {p i ^ e i} = ⊤ := by
          rw [not_ne_iff.mp hi, pow_zero, Ideal.span_singleton_one]
        have : Subsingleton (A i) := by
          dsimp only [A]
          rw [htop]
          infer_instance
        exact Subsingleton.elim _ _
    · intro y
      refine ⟨fun i ↦ if hi : e i ≠ 0 then y ⟨i, hi⟩ else 0, ?_⟩
      funext i
      exact dite_eq_left i.property
  refine ⟨r, β, inferInstance, fun i ↦ p i.val, fun i ↦ e i.val, fun i ↦ hp _, fun i ↦ i.2, ?_⟩
  exact ⟨u ≪≫ₗ LinearEquiv.prodComm R _ _ ≪≫ₗ
    (DFinsupp.linearEquivFunOnFintype ≪≫ₗ LinearEquiv.ofBijective f hf).prodCongr
      (Finsupp.linearEquivFunOnFinite R R _)⟩

private theorem sd_rank_le (p : ι → R) (e : ι → ℕ) (hp : ∀ i, Irreducible (p i))
    (q : κ → R) (d : κ → ℕ) (r s : ℕ)
    (h : ∀ k, fittingIdeal R ((∀ i, R ⧸ Ideal.span {p i ^ e i}) × (Fin r → R)) k =
      fittingIdeal R ((∀ j, R ⧸ Ideal.span {q j ^ d j}) × (Fin s → R)) k) : s ≤ r := by
  by_contra! hlt
  have hb : fittingIdeal R (Fin s → R) r = ⊥ :=
    fittingIdeal_eq_bot_of_lt_finrank (by rw [Module.finrank_fin_fun]; exact hlt)
  have hz := (h r).le.trans (fittingIdeal_le_of_surjective
    (q := LinearMap.snd R (∀ j, R ⧸ Ideal.span {q j ^ d j}) (Fin s → R)) (fun y ↦ ⟨(0, y), rfl⟩) r)
  have ha := fittingIdeal_prod_add_finrank R (∀ i, R ⧸ Ideal.span {p i ^ e i}) (Fin r → R) 0
  rw [Module.finrank_fin_fun, zero_add] at ha
  rw [ha, hb, le_bot_iff, fittingIdeal_pi_zero] at hz
  simp only [fittingIdeal_quotient_zero] at hz
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero (e i) (hp i).ne_zero))) hz

private theorem sd_cyclic (I : Ideal R) (x : R) :
    fittingIdeal R (QuotSMulTop x (R ⧸ I)) 0 = I ⊔ Ideal.span {x} := by
  rw [fittingIdeal_quotSMulTop]
  simp only [add_zero]
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_
    cases j with
    | zero =>
      rw [pow_zero, Ideal.span_singleton_one, Ideal.top_mul, fittingIdeal_quotient_zero]
      exact le_sup_left
    | succ n =>
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_span_singleton.mpr
        (dvd_pow_self x (Nat.succ_ne_zero n))).trans le_sup_right)
  · apply sup_le
    · apply le_iSup_of_le 0
      rw [pow_zero, Ideal.span_singleton_one, Ideal.top_mul, fittingIdeal_quotient_zero]
    · apply le_iSup_of_le 1
      rw [pow_one, fittingIdeal_eq_top_of_surjective (Submodule.mkQ_surjective I)
        (Module.finrank_self R).le, Ideal.mul_top]

open Classical in
private theorem sd_power (x y : R) (hx : Irreducible x) (hy : Irreducible y) (n m : ℕ) :
    Ideal.span {y ^ n} ⊔ Ideal.span {x ^ m} =
      Ideal.span {x} ^ (if Ideal.span {y} = Ideal.span {x} then min n m else 0) := by
  split
  next he =>
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, he]
    rcases le_total n m with hn | hm
    · rw [min_eq_left hn, sup_eq_left.mpr (Ideal.pow_le_pow_right hn)]
    · rw [min_eq_right hm, sup_eq_right.mpr (Ideal.pow_le_pow_right hm)]
  next he =>
    have hc : IsCoprime y x := (hy.isCoprime_or_dvd x).resolve_right
      (fun h ↦ he (Ideal.span_singleton_eq_span_singleton.mpr (hy.associated_of_dvd hx h)))
    rw [pow_zero, Ideal.one_eq_top]
    exact (Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr hc.pow))

-- Reduction modulo x^m truncates each x-primary exponent at m and kills the other factors.
open Classical in
private theorem sd_count (p : ι → R) (e : ι → ℕ) (hp : ∀ i, Irreducible (p i))
    (x : R) (hx : Irreducible x) (m : ℕ) :
    fittingIdeal R (QuotSMulTop (x ^ m) (∀ i, R ⧸ Ideal.span {p i ^ e i})) 0 =
      Ideal.span {x} ^ (∑ i, if Ideal.span {p i} = Ideal.span {x} then min (e i) m else 0) := by
  classical
  let A := fun i ↦ R ⧸ Ideal.span {p i ^ e i}
  let c := x ^ m
  let u := (QuotSMulTop.equivQuotTensor c (∀ i, A i)).trans
    (TensorProduct.piRight R R _ A)
  rw [fittingIdeal_congr u, fittingIdeal_pi_zero, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (fittingIdeal_congr (QuotSMulTop.equivQuotTensor c (A i)).symm 0).trans
    ((sd_cyclic _ _).trans (sd_power x (p i) hx (hp i) (e i) m))

-- The drop in the first differences at n + 1 counts exactly the factors of exponent n + 1.
open Classical in
private theorem sd_multiplicity (p : ι → R) (e : ι → ℕ) (I : Ideal R) (n : ℕ) :
    let a := fun m : ℕ ↦ ∑ i, if Ideal.span {p i} = I then min (e i) m else 0
    a n + a (n + 2) + Fintype.card {i // (Ideal.span {p i}, e i) = (I, n + 1)} =
      a (n + 1) + a (n + 1) := by
  classical
  dsimp only
  have hc (P : ι → Prop) [DecidablePred P] :
      (Finset.univ.filter P).card = ∑ i, if P i then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [Fintype.card_subtype, hc, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Prod.mk.injEq]
  by_cases hi : Ideal.span {p i} = I
  · simp only [hi, and_iff_right, ↓reduceIte]
    split <;> omega
  · simp only [hi, false_and, ↓reduceIte, add_zero]

open Classical in
private theorem sd_equal_counts (p : ι → R) (e : ι → ℕ) (hp : ∀ i, Irreducible (p i))
    (q : κ → R) (d : κ → ℕ) (hq : ∀ i, Irreducible (q i))
    (h : ∀ k, fittingIdeal R (∀ i, R ⧸ Ideal.span {p i ^ e i}) k =
      fittingIdeal R (∀ j, R ⧸ Ideal.span {q j ^ d j}) k)
    (x : R) (hx : Irreducible x) (m : ℕ) :
    (∑ i, if Ideal.span {p i} = Ideal.span {x} then min (e i) m else 0) =
    (∑ i, if Ideal.span {q i} = Ideal.span {x} then min (d i) m else 0) := by
  have hh : fittingIdeal R (QuotSMulTop (x ^ m) (∀ i, R ⧸ Ideal.span {p i ^ e i})) 0 =
      fittingIdeal R (QuotSMulTop (x ^ m) (∀ j, R ⧸ Ideal.span {q j ^ d j})) 0 := by
    simp only [fittingIdeal_quotSMulTop, h]
  rw [sd_count p e hp x hx, sd_count q d hq x hx, Ideal.span_singleton_pow,
    Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton,
    ← dvd_dvd_iff_associated, pow_dvd_pow_iff hx.ne_zero hx.not_isUnit,
    pow_dvd_pow_iff hx.ne_zero hx.not_isUnit] at hh
  exact le_antisymm hh.1 hh.2

private theorem sd_torsion (p : ι → R) (e : ι → ℕ) (hp : ∀ i, Irreducible (p i))
    (he : ∀ i, e i ≠ 0) (q : κ → R) (d : κ → ℕ) (hq : ∀ i, Irreducible (q i))
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ k, fittingIdeal R (∀ i, R ⧸ Ideal.span {p i ^ e i}) k =
      fittingIdeal R (∀ j, R ⧸ Ideal.span {q j ^ d j}) k) :
    Nonempty ((∀ i, R ⧸ Ideal.span {p i ^ e i}) ≃ₗ[R] (∀ j, R ⧸ Ideal.span {q j ^ d j})) := by
  classical
  let f := fun i ↦ (Ideal.span {p i}, e i)
  let g := fun i ↦ (Ideal.span {q i}, d i)
  have hf : ∀ z, Nonempty ({i // f i = z} ≃ {j // g j = z}) := by
    rintro ⟨I, n⟩
    apply Fintype.card_eq.mp
    cases n with
    | zero => simp [f, g, he, hd]
    | succ n =>
      by_cases hi : ∃ x : R, Irreducible x ∧ Ideal.span {x} = I
      · obtain ⟨x, hx, rfl⟩ := hi
        have hu := sd_multiplicity p e (Ideal.span {x}) n
        have hv := sd_multiplicity q d (Ideal.span {x}) n
        dsimp only at hu hv
        simp only [sd_equal_counts p e hp q d hq h x hx] at hu
        exact Nat.add_left_cancel (hu.trans hv.symm)
      · have hp' (i) : Ideal.span {p i} ≠ I := fun hi' ↦ hi ⟨_, hp i, hi'⟩
        have hq' (j) : Ideal.span {q j} ≠ I := fun hi' ↦ hi ⟨_, hq j, hi'⟩
        simp [f, g, hp', hq']
  let t := Equiv.ofFiberEquiv (fun z ↦ (hf z).some)
  refine ⟨(LinearEquiv.piCongrRight fun i ↦ ?_) ≪≫ₗ
    LinearEquiv.piCongrLeft R (fun j ↦ R ⧸ Ideal.span {q j ^ d j}) t⟩
  have ht : g (t i) = f i := Equiv.ofFiberEquiv_map (fun z ↦ (hf z).some) i
  exact Submodule.quotEquivOfEq _ _ (by
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact congrArg (fun z : Ideal R × ℕ ↦ z.1 ^ z.2) ht.symm)

private theorem sd_classify (R U V : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup U] [Module R U] [Module.Finite R U]
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    (h : ∀ k, fittingIdeal R U k = fittingIdeal R V k) : Nonempty (U ≃ₗ[R] V) := by
  obtain ⟨r, α, _, p, e, hp, he, ⟨u⟩⟩ := sd_decompose R U
  obtain ⟨s, β, _, q, d, hq, hd, ⟨v⟩⟩ := sd_decompose R V
  have hh := fun k ↦ (fittingIdeal_congr u.symm k).trans ((h k).trans (fittingIdeal_congr v k))
  obtain rfl : r = s := le_antisymm (sd_rank_le q d hq p e s r (fun k ↦ (hh k).symm))
    (sd_rank_le p e hp q d r s hh)
  have ht := sd_torsion p e hp he q d hq hd fun k ↦ by
    rw [← fittingIdeal_prod_add_finrank R _ (Fin r → R) k, hh, fittingIdeal_prod_add_finrank]
  exact ⟨u ≪≫ₗ ht.some.prodCongr (LinearEquiv.refl _ _) ≪≫ₗ v.symm⟩

end PidDescent

section DescentHelpers

open CochainComplex.DerivedExtensionScalars

private def sd_cancel_int {B T H : Type} [CommRing B] [CommRing T] [Algebra B T]
    [mB : Module ℤ B] [@SMulCommClass ℤ B B mB.toSMul _]
    [mT : Module ℤ T] [@SMulCommClass ℤ T T mT.toSMul _] [AddCommGroup H] [mH : Module ℤ H] :
    (T ⊗[B] (B ⊗[ℤ] H)) ≃ₗ[T] (T ⊗[ℤ] H) := by
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  obtain rfl : mT = AddCommGroup.toIntModule T := Subsingleton.elim _ _
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  have : IsScalarTower ℤ B T := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ B T T H

private def sd_flat_homology {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : f.Flat) (C : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    letI : Algebra R T := f.toAlgebra
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} T) i).obj
      ((totalDerivedExtensionScalars.{0,0,0} f).functor.obj (DerivedCategory.Q.obj C))) ≃ₗ[T]
      (T ⊗[R] C.homology i) := by
  let : Algebra R T := f.toAlgebra
  let e := derivedExtensionScalarsHomologyIso.{0,0,0} f hf (DerivedCategory.Q.obj C) i ≪≫
    (ModuleCat.extendScalars.{0,0,0} f).mapIso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) i).app C)
  exact e.toLinearEquiv

private def sd_local_cohomology {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
    (f : R →+* A) (g : A →+* T) (hg : g.Flat) (hgf : (g.comp f).Flat)
    [alg : Algebra A T] (heq : g.toAlgebra = alg)
    (C : CochainComplex (ModuleCat.{0} R) ℤ) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (e : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj (DerivedCategory.Q.obj C) ≅
      DerivedCategory.Q.obj K) (i : ℤ) :
    letI : Algebra R T := (g.comp f).toAlgebra
    (T ⊗[R] C.homology i) ≃ₗ[T] (T ⊗[A] K.homology i) := by
  subst alg
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} T) i
  let d := ((totalDerivedExtensionScalarsComp.{0,0} f g).app (DerivedCategory.Q.obj C)).symm ≪≫
    (totalDerivedExtensionScalars.{0,0,0} g).functor.mapIso e
  exact (sd_flat_homology (g.comp f) hgf C i).symm ≪≫ₗ
    (H.mapIso d).toLinearEquiv ≪≫ₗ sd_flat_homology g hg K i

private theorem sd_period_compare {R L A T : Type} [CommRing R] [CommRing L]
    [CommRing A] [CommRing T] [mL : Module ℤ L] [@SMulCommClass ℤ L L mL.toSMul _]
    [mT : Module ℤ T] [@SMulCommClass ℤ T T mT.toSMul _]
    [Algebra R L] [Module.Flat R L] [Algebra A T] [Module.Flat A T]
    (f : R →+* A) (t : L →+* T) (ht : t.Flat)
    (hsq : (algebraMap A T).comp f = t.comp (algebraMap R L))
    (C : CochainComplex (ModuleCat.{0} R) ℤ) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (e : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj (DerivedCategory.Q.obj C) ≅
      DerivedCategory.Q.obj K) (i : ℤ)
    {H : Type} [AddCommGroup H] [Module ℤ H]
    (eb : (T ⊗[A] K.homology i) ≃ₗ[T] (T ⊗[ℤ] H)) :
    letI : Algebra L T := t.toAlgebra
    Nonempty ((T ⊗[L] (L ⊗[R] C.homology i)) ≃ₗ[T] (T ⊗[L] (L ⊗[ℤ] H))) := by
  let : Algebra L T := t.toAlgebra
  let : Algebra R T := ((algebraMap A T).comp f).toAlgebra
  have : IsScalarTower R L T := IsScalarTower.of_algebraMap_eq' hsq
  have hf : ((algebraMap A T).comp f).Flat := by
    rw [hsq]
    exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp ht
  have ec := sd_local_cohomology f (algebraMap A T)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) hf toAlgebra_algebraMap C K e i
  exact ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange R L T T (C.homology i) ≪≫ₗ
    ec ≪≫ₗ eb ≪≫ₗ (sd_cancel_int (B := L) (T := T) (H := H)).symm⟩

private theorem sd_span_vanish {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] (I : Ideal R) (x : R)
    (hx : algebraMap R A x ∈ I.map (algebraMap R A)) :
    Subsingleton (A ⊗[R] (Submodule.span R {Ideal.Quotient.mk I x})) := by
  let K := Submodule.span R {Ideal.Quotient.mk I x}
  have hinj : Function.Injective (K.subtype.lTensor A) :=
    Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
  refine subsingleton_of_forall_eq 0 fun z ↦ hinj ?_
  rw [map_zero]
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | tmul a y =>
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp y.property
    rw [← hr, ← TensorProduct.smul_tmul]
    apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).symm.injective
    rw [map_zero, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
      Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ hx

-- Test membership in J on the cyclic submodule generated by the class of x in L/J.
private theorem sd_detect (N : ℕ+) (I J : Ideal L(N))
    (hIJ : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      I.map (bettiLToDpH N p hpN) ≤ J.map (bettiLToDpH N p hpN)) : I ≤ J := by
  intro x hx
  let K := Submodule.span L(N) {Ideal.Quotient.mk J x}
  have hK : Subsingleton K := by
    refine (bettiL_jointly_faithfully_flat N).2 K fun p hpN ↦ ?_
    let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
    have : Module.Flat L(N) DpH[p] := (bettiL_jointly_faithfully_flat N).1 p hpN
    exact sd_span_vanish (A := DpH[p]) J x (hIJ p hpN (Ideal.mem_map_of_mem _ hx))
  have hxK : Ideal.Quotient.mk J x ∈ K := Submodule.subset_span (Set.mem_singleton _)
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (congrArg Subtype.val (Subsingleton.elim (⟨_, hxK⟩ : K) 0))

open TauCeti

private theorem sd_fit {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
    (f : R →+* A) (g : A →+* T) (hg : g.FaithfullyFlat)
    (U V : Type) [AddCommGroup U] [Module R U] [Module.Finite R U]
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    (e : letI : Algebra R T := (g.comp f).toAlgebra
         Nonempty ((T ⊗[R] U) ≃ₗ[T] (T ⊗[R] V))) (n : ℕ) :
    (fittingIdeal R U n).map f = (fittingIdeal R V n).map f := by
  let : Algebra A T := g.toAlgebra
  let : Algebra R T := (g.comp f).toAlgebra
  have : Module.FaithfullyFlat A T := hg
  have hinj : Function.Injective (Ideal.map g) :=
    Ideal.map_injective_of_faithfullyFlat (A := A) (B := T)
  apply hinj
  rw [Ideal.map_map, Ideal.map_map]
  exact (fittingIdeal_baseChange (R := R) (M := U) («S» := T) n).symm.trans
    ((fittingIdeal_congr e.some n).trans (fittingIdeal_baseChange (R := R) (M := V) («S» := T) n))

-- Compare after extension to the period ring, contract to each completion,
-- then use joint faithfulness to descend the ideals to L.
private theorem sd_fitting_eq (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (hgeom : HasScalarComparisons N g CD)
    (i : ℤ) [Module.Finite L(N) (L(N) ⊗[D(N)] CD.homology i)]
    [Module.Finite L(N) (L(N) ⊗[ℤ] bettiCoh g i)] (n : ℕ) :
    fittingIdeal L(N) (L(N) ⊗[D(N)] CD.homology i) n =
      fittingIdeal L(N) (L(N) ⊗[ℤ] bettiCoh g i) n := by
  let U := L(N) ⊗[D(N)] CD.homology i
  let V := L(N) ⊗[ℤ] bettiCoh g i
  have hl : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      (fittingIdeal L(N) U n).map (bettiLToDpH N p hpN) =
      (fittingIdeal L(N) V n).map (bettiLToDpH N p hpN) := by
    intro p hpN
    let : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨C, inst, ultr, complete, algcl, norm, fact, adic, ε, hε, K, ⟨e⟩, hK⟩ := hgeom p hpN
    let T := Localization.Away (mu p.val C ε)
    let a := periodMapDp p C ε hε
    let b := periodMapDpH p C ε hε
    let l := bettiLToDpH N p hpN
    let d := bettiDToDp N p hpN
    have hb : b.FaithfullyFlat := (periodMapDp_faithfullyFlat p C ε hε).2
    have hbt : b.Flat := hb.flat
    have hl : l.Flat := (bettiL_jointly_faithfully_flat N).1 p hpN
    have : Module.Flat D(N) L(N) :=
      IsLocalization.flat _ (Submonoid.powers (PowerSeries.X : D(N)))
    have : Module.Flat (Ainf(p.val, C)) T :=
      IsLocalization.flat _ (Submonoid.powers (mu p.val C ε))
    have hsq : (algebraMap (Ainf(p.val, C)) T).comp (a.comp d) =
        (b.comp l).comp (algebraMap D(N) L(N)) := by
      exact (congrArg (fun z : Dp[p] →+* T ↦ z.comp d)
        (periodMapDpH_spec p C ε hε).symm).trans
          (congrArg (fun z : D(N) →+* DpH[p] ↦ b.comp z) (bettiLToDpH_spec N p hpN).symm)
    refine sd_fit l b hb U V ?_ n
    exact sd_period_compare (a.comp d) (b.comp l) (hl.comp hbt) hsq CD K e i (hK i).some
  exact le_antisymm (sd_detect N _ _ fun p hpN ↦ (hl p hpN).le)
    (sd_detect N _ _ fun p hpN ↦ (hl p hpN).ge)

/-- If `B` is a direct factor of `L` as a `B`-module and `L ⊗_B M` is finite over `L`, then `M` is
finite over `B`. -/
private theorem sd_finite_descent {B L : Type} [CommRing B] [CommRing L] [Algebra B L]
    (r : L →ₗ[B] B) (hr : r 1 = 1) (M : Type) [AddCommGroup M] [Module B M]
    (hfin : Module.Finite L (L ⊗[B] M)) : Module.Finite B M := by
  have hspan : Submodule.span L (Set.range fun m : M => (1 : L) ⊗ₜ[B] m) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul l m =>
      have : l ⊗ₜ[B] m = l • ((1 : L) ⊗ₜ[B] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hfg : (Submodule.span L (Set.range fun m : M => (1 : L) ⊗ₜ[B] m)).FG := by
    rw [hspan]; exact hfin.fg_top
  obtain ⟨s, hs, hst⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  choose f hf using fun x : s => hs x.2
  let ρ : L ⊗[B] M →ₗ[B] M := TensorProduct.lift ((LinearMap.lsmul B M).comp r)
  have hρ : ∀ (l : L) (m : M), ρ (l ⊗ₜ[B] m) = r l • m := fun l m => rfl
  have key : ∀ z ∈ Submodule.span L (s : Set (L ⊗[B] M)), ∀ l : L,
      ρ (l • z) ∈ Submodule.span B (Set.range f) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro l
      have h1 : l • z = l ⊗ₜ[B] f ⟨z, hz⟩ := by
        have h2 : (1 : L) ⊗ₜ[B] f ⟨z, hz⟩ = z := hf ⟨z, hz⟩
        refine (congrArg (fun w => l • w) h2.symm).trans ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, hρ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => intro l; rw [smul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      intro l; rw [smul_add, map_add]; exact Submodule.add_mem _ (hx l) (hy l)
    | smul a x _ hx => intro l; rw [smul_smul]; exact hx (l * a)
  refine ⟨⟨(Set.finite_range f).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, Submodule.eq_top_iff']
  intro m
  have hm : (1 : L) ⊗ₜ[B] m ∈ Submodule.span L (s : Set (L ⊗[B] M)) := by
    rw [← hst, hspan]; exact Submodule.mem_top
  have := key _ hm 1
  rwa [one_smul, hρ, hr, one_smul] at this

/-- The constant coefficient `B⸨h⸩ → B` is a `B`-linear retraction of the inclusion of `B`. -/
private theorem sd_coeffZero (B : Type) [CommRing B] :
    ∃ r : @LinearMap B B _ _ (RingHom.id B) (LaurentSeries B) B _ _ Algebra.toModule _, r 1 = 1 := by
  refine ⟨@LinearMap.mk B B _ _ (RingHom.id B) (LaurentSeries B) B _ _ Algebra.toModule _
    ⟨fun x => HahnSeries.coeff x 0, fun _ _ => rfl⟩ fun b x => ?_, ?_⟩
  · refine (congrArg (fun z : LaurentSeries B => z.coeff 0) (Algebra.smul_def b x)).trans ?_
    change (algebraMap B (LaurentSeries B) b * x).coeff 0 = b * x.coeff 0
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    rfl
  · exact HahnSeries.coeff_one.trans (by simp only [ite_true])

/-- If `B` is a direct factor of `L` as a `B`-module and `L ⊗ H` is finite over `L`, then `B ⊗ H` is
finite over `B`. -/
private theorem sd_finite_int {B L : Type} [CommRing B] [CommRing L] [Algebra B L]
    [mB : Module ℤ B] [@SMulCommClass ℤ B B mB.toSMul _] [mL : Module ℤ L] [@SMulCommClass ℤ L L mL.toSMul _]
    (r : L →ₗ[B] B) (hr : r 1 = 1) (H : Type) [AddCommGroup H] [mH : Module ℤ H]
    (hfin : Module.Finite L (L ⊗[ℤ] H)) : Module.Finite B (B ⊗[ℤ] H) := by
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  obtain rfl : mL = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  exact sd_finite_descent r hr (B ⊗[ℤ] H)
    (Module.Finite.equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ B L L H).symm)

open Masullo.Complete.BettiLattices in
-- Only finiteness is used from the comparison for the completed crystalline site.
private theorem sd_finite (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (hp : IsProper g) (i : ℤ) :
    Module.Finite B(N) (B(N) ⊗[ℤ] bettiCoh g i) := by
  have h1 := finite_cohomologyD g hg i hp
  have h2 : Module.Finite L(N) (QY g hg i) :=
    inferInstanceAs (Module.Finite L(N) (L(N) ⊗[D(N)] cohomologyD g hg i))
  obtain ⟨e⟩ := exists_comparison g hg i hp
  obtain ⟨r, hr⟩ := sd_coeffZero B(N)
  have hf : Module.Finite L(N) (L(N) ⊗[ℤ] bettiCoh g i) :=
    Module.Finite.equiv (M := QY g hg i) (N := VY g i) e
  exact sd_finite_int r hr (bettiCoh g i) hf

end DescentHelpers

/-- Paper: Complete Lemma A.7.5.12, p. 590, `lem:i7-betti-descent`, TeX 7456–7485 (scalar descent step).
Given `HasScalarComparisons N g CD` for a smooth proper `Y/B` and a `D`-complex `CD` realizing
`C = C_q(X)`, faithfully flat descent along `D_p[1/h] → A_inf[1/μ]` identifies the elementary
divisors and proves Conjecture 3.3: `Hⁱ(C) ⊗_D L ≃ Hⁱ(Y(ℂ), ℤ) ⊗_ℤ L`, and the `B`-module `M_i`
of Proposition 7.5.10 is isomorphic to `Hⁱ(Y(ℂ), ℤ) ⊗_ℤ B`. -/
theorem betti_scalar_descent (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (_hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD)
    (_hgeom : HasScalarComparisons N g CD) :
    letI : SMulCommClass B(N) L(N) L(N) := laurent_smulCommClass N
    ∀ i : ℤ,
      Nonempty ((L(N) ⊗[D(N)] CD.homology i) ≃ₗ[L(N)] (L(N) ⊗[ℤ] bettiCoh g i)) ∧
      ∀ (Mi : Type) [AddCommGroup Mi] [Module B(N) Mi],
        Module.Finite B(N) Mi →
        Nonempty ((L(N) ⊗[D(N)] CD.homology i) ≃ₗ[L(N)] (L(N) ⊗[B(N)] Mi)) →
        Nonempty (Mi ≃ₗ[B(N)] (B(N) ⊗[ℤ] bettiCoh g i)) := by
  let : SMulCommClass B(N) L(N) L(N) := laurent_smulCommClass N
  intro i
  obtain ⟨_, ⟨W, _, _, hW, ⟨eW⟩, _⟩, huniq⟩ := scholze_integral_support N g _hg _hp M CD _hCD i
  have hmul (r : B(N)) (x : L(N)) : x * r • (1 : L(N)) = r • x := by
    simpa only [smul_eq_mul, mul_one] using (smul_comm r x (1 : L(N))).symm
  let : Algebra B(N) L(N) := Algebra.ofModule' (fun r x ↦ (mul_comm _ x).trans (hmul r x)) hmul
  have hfin : Module.Finite B(N) (B(N) ⊗[ℤ] bettiCoh g i) := sd_finite N g _hg _hp i
  have : Module.Finite L(N) (L(N) ⊗[B(N)] W) := Module.Finite.base_change B(N) L(N) W
  have : Module.Finite L(N) (L(N) ⊗[D(N)] CD.homology i) := Module.Finite.equiv eW.symm
  let c := sd_cancel_int (B := B(N)) (T := L(N)) (H := bettiCoh g i)
  have : Module.Finite L(N) (L(N) ⊗[ℤ] bettiCoh g i) := Module.Finite.equiv c
  obtain ⟨hdom, hpid⟩ := bettiL_pid N
  obtain ⟨e⟩ := sd_classify L(N) _ _ (sd_fitting_eq N g CD _hgeom i)
  refine ⟨⟨e⟩, ?_⟩
  rintro Mi _ _ hMi ⟨eMi⟩
  exact huniq Mi _ hMi hfin ⟨eMi.symm ≪≫ₗ e ≪≫ₗ c.symm⟩

end BettiDescent

/-! ### Joint non-vacuity witness for §7.5 Part 2 -/

section BettiPart2Witness

section WitnessHelpers

private theorem rel344_99_freeShift_d (R : Type) [CommRing R] (b : ℤ → ℕ) (i j : ℤ) :
    (freeShiftComplex R b).d i j = 0 := by
  by_cases hij : i + 1 = j
  · subst j
    exact CochainComplex.of_d (V := ModuleCat R) (fun k ↦ ModuleCat.of R (Fin (b k) → R))
      (fun _ ↦ 0) i
  · exact (freeShiftComplex R b).shape i j hij

private def rel344_99_freeShift_homology (R : Type) [CommRing R] (b : ℤ → ℕ) (i : ℤ) :
    (freeShiftComplex R b).homology i ≃ₗ[R] (Fin (b i) → R) :=
  (((freeShiftComplex R b).isoHomologyπ (i - 1) i (by simp)
    (rel344_99_freeShift_d R b _ _)).symm ≪≫
    (freeShiftComplex R b).iCyclesIso i (i + 1) (by simp)
      (rel344_99_freeShift_d R b _ _)).toLinearEquiv

private def rel344_99_freeShift_extend {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (b : ℤ → ℕ) (a : ℤ) (hb : ∀ j, a < j → b j = 0) :
    (totalDerivedExtensionScalars.{0,0,0} f).functor.obj
      (DerivedCategory.Q.obj (freeShiftComplex R b)) ≅
        DerivedCategory.Q.obj (freeShiftComplex T b) := by
  let C := freeShiftComplex R b
  let : Algebra R T := f.toAlgebra
  have : C.IsStrictlyLE a := (CochainComplex.isStrictlyLE_iff C a).mpr fun i hi ↦ by
    have : IsEmpty (Fin (b i)) := Fin.isEmpty_iff.mpr (hb i hi)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (Fin (b i) → R)))
  have : ∀ j, Module.Flat R (C.X j) :=
    fun j ↦ inferInstanceAs (Module.Flat R (Fin (b j) → R))
  let F := ModuleCat.extendScalars.{0,0,0} f
  let K := (F.mapHomologicalComplex (.up ℤ)).obj C
  have hcmp := (totalDerivedExtensionScalars.{0,0,0} f).comparison_isIso_of_flat C a
  have ed : K ≅ freeShiftComplex T b := by
    apply HomologicalComplex.Hom.isoOfComponents (fun i ↦ ?_) (fun i j _ ↦ ?_)
    · let E := (ModuleCat.restrictScalars f).obj (ModuleCat.of T T)
      have : IsScalarTower R T E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      let c : E ≃ₗ[T] T := LinearEquiv.refl T T
      exact ((TensorProduct.AlgebraTensorModule.congr c
        (LinearEquiv.refl R (Fin (b i) → R))).trans
          (TensorProduct.piScalarRight R T T (Fin (b i)))).toModuleIso
    · have hd : K.d i j = 0 := by
        change F.map (C.d i j) = 0
        rw [rel344_99_freeShift_d R b i j, Functor.map_zero]
      rw [hd, rel344_99_freeShift_d, Limits.comp_zero, Limits.zero_comp]
  exact asIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app C) ≪≫
    DerivedCategory.Q.mapIso ed

private theorem rel344_99_lineBetti_bounded (j : ℤ) (hj : 2 < j) : lineBetti 1 j = 0 := by
  cases j with
  | ofNat j =>
    have hj' : 2 < j := Int.ofNat_lt.mp hj
    rw [lineBetti]
    split
    · apply Nat.choose_eq_zero_of_lt
      omega
    · rfl
  | negSucc j => omega

private def rel344_99_cancel_int {B T H : Type} [CommRing B] [CommRing T] [Algebra B T]
    [mB : Module ℤ B] [@SMulCommClass ℤ B B mB.toSMul _]
    [mT : Module ℤ T] [@SMulCommClass ℤ T T mT.toSMul _] [AddCommGroup H] [mH : Module ℤ H] :
    (T ⊗[B] (B ⊗[ℤ] H)) ≃ₗ[T] (T ⊗[ℤ] H) := by
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  obtain rfl : mT = AddCommGroup.toIntModule T := Subsingleton.elim _ _
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  have : IsScalarTower ℤ B T := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ B T T H

private theorem rel344_99_bettiToDp_X (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    bettiDToDp N p hpN PowerSeries.X = algebraMap S Dp[p] h := by
  let Sh := AdicCompletion (Ideal.span (Set.singleton h)) S
  have hh : algebraMap S Sh h = algebraMap S Sh Polynomial.X - 1 :=
    (map_sub (algebraMap S Sh) Polynomial.X 1).trans (by rw [map_one])
  have hX : shToBettiD N (algebraMap S Sh h) = PowerSeries.X := by
    rw [hh, map_sub, map_one, (shToBettiD_spec N).1, add_sub_cancel_left]
  rw [← hX, ← RingHom.comp_apply, (bettiDToDp_spec N p hpN).1, rel344_99_shToDp_h]

private theorem rel344_99_line_scalar_comparisons :
    HasScalarComparisons 2 (projLineBPow 2 1).hom (freeShiftComplex D(2) (lineBetti 1)) := by
  let Y := (projLineBPow 2 1).hom
  let b := lineBetti 1
  intro p hpN
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨hunit, hcomplete, ε, hε, _, _⟩ := Masullo.ADII.Scholze.periodRing_witness p.val
  let f := (periodMapDp p ℂ_[p.val] ε hε).comp (bettiDToDp 2 p hpN)
  let A := Localization.Away (mu p.val ℂ_[p.val] ε)
  let φ := (algebraMap (Ainf(p.val, ℂ_[p.val])) A).comp (f.comp (algebraMap B(2) D(2)))
  let : Algebra B(2) A := φ.toAlgebra
  refine ⟨ℂ_[p.val], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hunit, hcomplete, ε, hε, freeShiftComplex (Ainf(p.val, ℂ_[p.val])) b,
    ⟨rel344_99_freeShift_extend f b 2 rel344_99_lineBetti_bounded⟩, fun i ↦ ?_⟩
  obtain ⟨eH⟩ := (betti_lines 2 1 i).2
  let e₁ := (rel344_99_freeShift_homology (Ainf(p.val, ℂ_[p.val])) b i).baseChange
    (Ainf(p.val, ℂ_[p.val])) A _ _
  let e₂ := eH.baseChange B(2) A _ _
  let e₃ := rel344_99_cancel_int (B := B(2)) (T := A) (H := bettiCoh Y i)
  exact ⟨e₁ ≪≫ₗ TensorProduct.piScalarRight _ A A (Fin (b i)) ≪≫ₗ
    (TensorProduct.piScalarRight B(2) A A (Fin (b i))).symm ≪≫ₗ e₂.symm ≪≫ₗ e₃⟩

end WitnessHelpers

/-- Paper: ADI Lemmas 7.5.7–7.5.9, Proposition 7.5.10 and Lemma 7.5.11, pp. 98–100. Joint non-vacuity
witness: for `N = 2`, `p = 3` (`3 ∤ 2`), `C = ℂ_3` and `Y = ℙ¹_{ℤ[1/2]}`, the coefficient maps
`D → D_3 → A_inf` do not kill `h`, `HasScalarComparisons` holds at all primes away from `2`, and
`L ⊗_D H⁰(C)` and `L ⊗_ℤ H⁰(ℙ¹(ℂ), ℤ)` are nontrivial. -/
theorem bettiPart2Witness :
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    letI : Fact p3.val.Prime := ⟨p3.property⟩
    let hpN : ¬ p3.val ∣ (2 : ℕ+).val := by decide
    ∃ (_ : Fact ¬IsUnit ((3 : ℕ) : valuationRing ℂ_[3]))
      (_ : IsAdicComplete (Ideal.span {((3 : ℕ) : valuationRing ℂ_[3])}) (valuationRing ℂ_[3]))
      (ε : tilt(3, ℂ_[3])) (hε : IsRootSystem 3 ℂ_[3] ε)
      (M : GlobalModel (constBaseLift (projLineBPow 2 1).hom))
      (CD : CochainComplex (ModuleCat.{0} D(2)) ℤ),
      bettiDToDp 2 p3 hpN PowerSeries.X ≠ 0 ∧
      periodMapDp p3 ℂ_[3] ε hε (bettiDToDp 2 p3 hpN PowerSeries.X) ≠ 0 ∧
      IsBettiComplex (projLineBPow 2 1).hom M CD ∧
      HasScalarComparisons 2 (projLineBPow 2 1).hom CD ∧
      Nontrivial (L(2) ⊗[D(2)] CD.homology 0) ∧
      Nontrivial (L(2) ⊗[ℤ] bettiCoh (projLineBPow 2 1).hom 0) := by
  let Y := (projLineBPow 2 1).hom
  let b := lineBetti 1
  obtain ⟨hs, hp, ⟨M⟩⟩ := projLineBPow_geometry 2 1
  obtain ⟨CD, hCD, _⟩ := betti_perfect 2 Y hs hp M
  have hb (j : ℤ) := betti_lines 2 1 j
  obtain ⟨⟨e⟩, hbetti⟩ := (scholze_betti_criterion 2 Y hs hp M CD hCD).2 b fun j ↦ (hb j).1
  obtain ⟨eCD⟩ := hCD
  have hfree : IsBettiComplex Y M (freeShiftComplex D(2) b) := by
    exact ⟨(ModuleCat.restrictScalars (shToBettiD 2)).mapDerivedCategory.mapIso e.symm ≪≫ eCD⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  let : Fact p3.val.Prime := ⟨p3.property⟩
  have hpN : ¬ p3.val ∣ (2 : ℕ+).val := by decide
  obtain ⟨hunit, hcomplete, ε, hε, hμ, _⟩ := Masullo.ADII.Scholze.periodRing_witness 3
  have hDp := rel344_99_bettiToDp_X 2 p3 hpN
  have hperiod : periodMapDp p3 ℂ_[3] ε hε (bettiDToDp 2 p3 hpN PowerSeries.X) ≠ 0 := by
    rw [hDp, ← rel344_99_shToDp_h p3, ← RingHom.comp_apply, (periodMapDp_spec p3 ℂ_[3] ε hε).1,
      Masullo.ADII.Scholze.periodBase_h]
    exact hμ
  have : Nontrivial B(2) := (bettiToRat 2).domain_nontrivial
  have : Nonempty (Fin (b 0)) := ⟨⟨0, by decide⟩⟩
  let eH := (rel344_99_freeShift_homology D(2) b 0).baseChange D(2) L(2) _ _
  have hnontriv : Nontrivial (L(2) ⊗[D(2)] (freeShiftComplex D(2) b).homology 0) :=
    (eH.trans (TensorProduct.piScalarRight D(2) L(2) L(2) (Fin (b 0)))).toEquiv.nontrivial
  obtain ⟨eB⟩ := hbetti (fun j ↦ (hb j).2) 0
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} D(2)) 0
  let η := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} D(2)) 0
  let eCD₀ := ((η.app CD).symm ≪≫ H.mapIso e ≪≫ η.app (freeShiftComplex D(2) b)).toLinearEquiv
  let eB₀ : (L(2) ⊗[ℤ] bettiCoh Y 0) ≃ₗ[L(2)]
      (L(2) ⊗[D(2)] (freeShiftComplex D(2) b).homology 0) :=
    eB.symm.trans (eCD₀.baseChange D(2) L(2) _ _)
  have hbnontriv : Nontrivial (L(2) ⊗[ℤ] bettiCoh Y 0) := eB₀.toEquiv.nontrivial
  exact ⟨hunit, hcomplete, ε, hε, M, freeShiftComplex D(2) b,
    fun h0 ↦ hperiod (by rw [h0, map_zero]), hperiod, hfree,
    rel344_99_line_scalar_comparisons, hnontriv, hbnontriv⟩

end BettiPart2Witness

end Masullo.ADI.Scholze
