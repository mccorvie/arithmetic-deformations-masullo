module

public import Masullo.AppendixA.Connections.ToricCoordinateChange
public import Mathlib.RingTheory.Derivation.Lie
import Masullo.AppendixA.Connections.RationalLogarithm_Imports

/-! Complete, Appendix A.

ADI v1, §7.4 "Change of étale coordinates for modules with connection", rational part, pp. 95–96
(TeX lines 6955–7092): Lemma 7.4.5 (`lem:i7-log-connection`, display (7.4.5)
`eq:i7-log-connection`), Proposition 7.4.6 (`prop:scholze-rational-connections`) and Example 7.4.1
(displays (7.4.8)–(7.4.9)). This module is the capstone of Part 1 (§§7.1–7.4): it imports every
file `Sec7a`–`Sec7e1` and records the joint non-vacuity witnesses of the section.

Conventions (whole file).
* `R_ℚ = R ⊗_ℤ ℚ`, `B_ℚ = R_ℚ⟦h⟧` and the rational datum are those of `Sec7e`; `s = log(1 + h)` is
  `logq`.
* Infinite operator series (`log Gᵢ`, `exp(sTᵢ∂ᵢ)`) are encoded by their truncations: an operator is
  characterized by agreeing with the `n`th partial sum modulo `h^{n+1}` for every `n`.
* A continuous flat ordinary connection relative to `ℚ⟦h⟧` with values in `Ω¹_{R_ℚ/ℚ}⟦h⟧` is written
  through its action `θ ↦ ∇_θ` on the `S`-linear derivations `θ` of `B_ℚ` (the dual of the finite
  projective module `Ω¹_{R_ℚ/ℚ}⟦h⟧`): additive and `B_ℚ`-linear in `θ`, Leibniz, and flat
  (`∇_{[θ,θ']} = [∇_θ, ∇_θ']`). This form does not refer to coordinates. `S`-linearity gives
  `h`-linearity, hence `h`-adic continuity. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise Masullo.ADI.Globalization Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame qPow constantAction smoothAlgebras IsRelativeComplexModel
  ProperProjective)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Affine (smoothRings)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "BQ(" R ")" => hat(S ⊗[ℤ] RQ R)
local notation "oneI" => FintypeCat.of (Fin 1)

variable {d : ℕ} {R : Type} [CommRing R]

/-! ### Lemma 7.4.5: the logarithm of a semilinear scaling -/

section Sec7e2PowerSeriesHelpers

private theorem sec7e2_isUnit_natCast_RQ (R : Type) [CommRing R] (k : ℕ) :
    IsUnit (((k + 1 : ℕ) : RQ R)) := by
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  refine isUnit_iff_exists_inv.mpr ⟨((1 : R) ⊗ₜ[ℤ] (((k + 1 : ℕ) : ℚ)⁻¹) : R ⊗[ℤ] ℚ), ?_⟩
  have hcast : ((k + 1 : ℕ) : RQ R) = ((1 : R) ⊗ₜ[ℤ] ((k + 1 : ℕ) : ℚ) : R ⊗[ℤ] ℚ) :=
    (map_natCast (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := ℚ)) (k + 1)).symm
  rw [hcast]
  change ((1 : R) ⊗ₜ[ℤ] ((k + 1 : ℕ) : ℚ)) * ((1 : R) ⊗ₜ[ℤ] (((k + 1 : ℕ) : ℚ)⁻¹)) =
    (1 : R ⊗[ℤ] ℚ)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hk,
    ← Algebra.TensorProduct.one_def]

private theorem sec7e2_ringEquiv_ringInverse {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (ha : IsUnit a) :
    e (Ring.inverse a) = Ring.inverse (e a) := by
  have hb : IsUnit (e a) := ha.map e.toRingHom
  have hmul : e a * e (Ring.inverse a) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ ha, map_one]
  calc
    e (Ring.inverse a) = 1 * e (Ring.inverse a) := (one_mul _).symm
    _ = (Ring.inverse (e a) * e a) * e (Ring.inverse a) := by rw [Ring.inverse_mul_cancel _ hb]
    _ = Ring.inverse (e a) * (e a * e (Ring.inverse a)) := mul_assoc _ _ _
    _ = Ring.inverse (e a) := by rw [hmul, mul_one]

private theorem sec7e2_mem_hIdeal_pow_iff {A : Type} [CommRing A]
    (e : Ah(A) ≃+* PowerSeries A) (heh : e (algebraMap S Ah(A) h) = PowerSeries.X)
    (m : ℕ) (x : Ah(A)) :
    x ∈ hIdeal(Ah(A)) ^ m ↔ ∀ j < m, PowerSeries.coeff j (e x) = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    have hdvd : PowerSeries.X ^ m ∣ e (algebraMap S Ah(A) h ^ m * y) := by
      refine ⟨e y, ?_⟩
      rw [map_mul, map_pow, heh]
    exact PowerSeries.X_pow_dvd_iff.mp hdvd
  · intro h0
    obtain ⟨q, hq⟩ := PowerSeries.X_pow_dvd_iff.mpr h0
    refine ⟨e.symm q, e.injective ?_⟩
    rw [map_mul, map_pow, heh, e.apply_symm_apply, hq]

private theorem sec7e2_ratMap_constIncl (R : Type) [CommRing R] (r : R) :
    ratMap R (Masullo.ADII.Scholze.constIncl R r) =
      Masullo.ADII.Scholze.constIncl (RQ R) (algebraMap R (RQ R) r) :=
  (AdicCompletion.mapₐ_of _ _ ((1 : S) ⊗ₜ[ℤ] r)).trans
    (congrArg (AdicCompletion.of _ _)
      (Algebra.TensorProduct.map_tmul (AlgHom.id S S)
        ((IsScalarTower.toAlgHom R R (RQ R)).restrictScalars ℤ) (1 : S) r))

private theorem sec7e2_ratT_eq_constIncl {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i : Fin d) :
    ratT F i = Masullo.ADII.Scholze.constIncl (RQ R) (algebraMap R (RQ R) (F.x (MvPolynomial.X i))) := by
  have ht : F.lift.t i = Masullo.ADII.Scholze.constIncl R (F.x (MvPolynomial.X i)) := by
    change algebraMap (S ⊗[ℤ] R) Ah(R) (F.lift.g (MvPolynomial.X i)) = _
    rw [Masullo.ADII.Scholze.ZFrame.lift_g_X]
    rfl
  rw [ratT, ht, sec7e2_ratMap_constIncl]

private theorem sec7e2_partialOp_t {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (i : Fin d) :
    F.lift.partialOp i (F.lift.t i) = 1 := by
  have hdiff := F.lift.partial_difference i (F.lift.t i)
  rw [F.lift.shift_t i i, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at hdiff
  have hh : algebraMap S Ah(R) Polynomial.X - 1 = algebraMap S Ah(R) h := by
    rw [← map_one (algebraMap S Ah(R)), ← map_sub]
    rfl
  have hht : algebraMap S Ah(R) Polynomial.X * F.lift.t i - F.lift.t i =
      (algebraMap S Ah(R) h * F.lift.t i) * 1 := by
    rw [mul_one, ← hh, sub_mul, one_mul]
  rw [hht] at hdiff
  exact F.lift.ht_regular i hdiff

private theorem sec7e2_partialOp_one {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (i : Fin d) :
    F.lift.partialOp i 1 = 0 := by
  have hdiff := F.lift.partial_difference i 1
  have h1 : F.lift.shift i 1 = 1 := map_one (F.lift.shift i)
  rw [h1, sub_self] at hdiff
  exact F.lift.ht_regular i (by dsimp only; rw [mul_zero]; exact hdiff)

private theorem sec7e2_partialOp_t_ne {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {i j : Fin d} (hji : j ≠ i) : F.lift.partialOp i (F.lift.t j) = 0 := by
  have hdiff := F.lift.partial_difference i (F.lift.t j)
  rw [F.lift.shift_t i j, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), sub_self] at hdiff
  exact F.lift.ht_regular i (by dsimp only; rw [mul_zero]; exact hdiff)

private theorem sec7e2_one_ne_zero_Ah (R : Type) [CommRing R] [Nontrivial R] :
    (1 : Ah(R)) ≠ 0 := by
  obtain ⟨e, _, _⟩ := relBase_powerSeries R
  intro h10
  have h10' : (1 : R) = 0 := by
    have := congrArg (fun z ↦ PowerSeries.constantCoeff (e z)) h10
    simpa only [map_one, map_zero] using this
  exact one_ne_zero h10'

private theorem sec7e2_unit_intScaling {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i))) :
    ∃ s : IntScaling F (TwObj.unit (intDatum F)).M,
      ∀ i v, s.G i v = (TwObj.unit (intDatum F)).dilation i v := by
  let X := TwObj.unit (intDatum F)
  have : Module.Finite Ah(R) X.M := X.finite
  have : Module.Projective Ah(R) X.M := X.projective
  obtain ⟨e, he⟩ := torus_scaling F hT X.M
  exact ⟨e X.conn, fun i v ↦ he X.conn i v⟩

private theorem sec7e2_unit_tensor_D_ne_zero {R : Type} [CommRing R] [Nontrivial R]
    (F : ZFrame 1 R) :
    ((TwObj.unit (intDatum F)).tensor (TwObj.unit (intDatum F))).conn.D 0 ≠ 0 := by
  let X := TwObj.unit (intDatum F)
  intro hD0
  let tM : X.M := F.lift.t 0
  let oneM : X.M := (1 : Ah(R))
  have hval := DFunLike.congr_fun hD0 (tM ⊗ₜ[Ah(R)] oneM)
  change twTensorD (intDatum F) X.conn X.conn 0 (tM ⊗ₜ[Ah(R)] oneM) = 0 at hval
  rw [twTensorD_tmul] at hval
  have hDt : X.conn.D 0 tM = oneM := sec7e2_partialOp_t F 0
  have hD1 : X.conn.D 0 oneM = 0 := sec7e2_partialOp_one F 0
  rw [hDt, hD1, TensorProduct.tmul_zero, add_zero, TensorProduct.tmul_zero, smul_zero,
    add_zero] at hval
  change (1 : Ah(R)) ⊗ₜ[Ah(R)] oneM = 0 at hval
  have h10 := congrArg (TensorProduct.lid Ah(R) X.M) hval
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at h10
  exact sec7e2_one_ne_zero_Ah R h10

private theorem sec7e2_unit_monomialDilation_neg_one_ne_zero {R : Type} [CommRing R] [Nontrivial R]
    (F : ZFrame 1 R) :
    monomialDilation F (-1) (TwObj.unit (intDatum F)) 0 ≠ 0 := by
  let X := TwObj.unit (intDatum F)
  intro hM0
  have hmd : monomialDilation F (-1) X 0 = -(dilationAut F X 0) := by
    change (((-1 : ℤ) • dilationAut F X 0) + 0) = _
    rw [add_zero, neg_one_zsmul]
  rw [hmd, neg_eq_zero] at hM0
  let tM : X.M := F.lift.t 0
  have hv := DFunLike.congr_fun hM0 tM
  rw [dilationAut_apply] at hv
  change F.lift.t 0 + (algebraMap S Ah(R) h * F.lift.t 0) * F.lift.partialOp 0 (F.lift.t 0) =
    F.lift.t 0 at hv
  rw [sec7e2_partialOp_t F 0, mul_one, add_eq_left] at hv
  have h10 : (1 : Ah(R)) = 0 := F.lift.ht_regular 0 (by dsimp only; rw [mul_one, mul_zero]; exact hv)
  exact sec7e2_one_ne_zero_Ah R h10

private theorem sec7e2_constChart_X1_of_ne_zero {R : Type} [CommRing R] (F : ZFrame 1 R)
    (r : R) (hr : r ≠ 0) :
    AdicCompletion.of (Ideal.span (Set.singleton h)) ((constChart F).complex.X 1)
      (fun _ ↦ algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r)) ≠ 0 := by
  intro hof
  let elem : (constChart F).complex.X 1 :=
    fun _ ↦ algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r)
  have hev1 : AdicCompletion.eval (Ideal.span (Set.singleton h)) ((constChart F).complex.X 1) 1
      (AdicCompletion.of (Ideal.span (Set.singleton h)) ((constChart F).complex.X 1) elem) = 0 := by
    rw [hof, map_zero]
  rw [AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, pow_one] at hev1
  let evSR : S ⊗[ℤ] R →+* R :=
    (Algebra.TensorProduct.lift
      ((Int.castRingHom R).comp (Polynomial.evalRingHom (1 : ℤ))).toIntAlgHom
      (AlgHom.id ℤ R) fun _ _ ↦ Commute.all _ _).toRingHom
  have hevSR_h : evSR (algebraMap S (S ⊗[ℤ] R) h) = 0 := by
    change ((Int.castRingHom R) (Polynomial.eval (1 : ℤ) h)) * (1 : R) = 0
    rw [show h = Polynomial.X - 1 from rfl, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, map_zero, zero_mul]
  let evQ : (S ⊗[ℤ] R) ⧸ Masullo.ADI.hIdeal (S ⊗[ℤ] R) →+* R :=
    Ideal.Quotient.lift (Masullo.ADI.hIdeal (S ⊗[ℤ] R)) evSR fun a ha ↦ by
      change a ∈ Ideal.span {algebraMap S (S ⊗[ℤ] R) h} at ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨q, rfl⟩ := ha
      rw [map_mul, hevSR_h, zero_mul]
  let ev : AdicCompletion (Masullo.ADI.hIdeal (S ⊗[ℤ] R)) (S ⊗[ℤ] R) →+* R :=
    evQ.comp (AdicCompletion.evalOneₐ (Masullo.ADI.hIdeal (S ⊗[ℤ] R))).toRingHom
  have hev_of : ∀ a : S ⊗[ℤ] R, ev (algebraMap (S ⊗[ℤ] R) _ a) = evSR a := fun a ↦ by
    change evQ (AdicCompletion.evalOneₐ (Masullo.ADI.hIdeal (S ⊗[ℤ] R))
      (AdicCompletion.of _ _ a)) = evSR a
    rw [AdicCompletion.evalOneₐ_of]
    rfl
  let idx : Fin 1 ↪o Fin 1 := (OrderIso.refl (Fin 1)).toOrderEmbedding
  have h0R : ev (elem idx) = 0 := by
    refine Submodule.smul_induction_on hev1 ?_ ?_
    · intro s hs g _
      have hs' : s ∈ Ideal.span {h} := hs
      rw [Ideal.mem_span_singleton] at hs'
      obtain ⟨q, rfl⟩ := hs'
      have hsm : ((h * q) • g) idx = algebraMap S (S ⊗[ℤ] R) (h * q) • g idx := by
        change (h * q) • g idx = _
        rw [algebraMap_smul]
      rw [hsm]
      change evQ (AdicCompletion.evalOneₐ (Masullo.ADI.hIdeal (S ⊗[ℤ] R))
        (algebraMap S (S ⊗[ℤ] R) (h * q) • g idx)) = 0
      rw [map_smul, Algebra.smul_def, map_mul]
      have hhq : evQ (algebraMap (S ⊗[ℤ] R) ((S ⊗[ℤ] R) ⧸ Masullo.ADI.hIdeal (S ⊗[ℤ] R))
          (algebraMap S (S ⊗[ℤ] R) (h * q))) = 0 := by
        change evSR (algebraMap S (S ⊗[ℤ] R) (h * q)) = 0
        rw [map_mul, map_mul, hevSR_h, zero_mul]
      rw [hhq, zero_mul]
    · intro a b ha hb
      have hab : (a + b) idx = a idx + b idx := rfl
      rw [hab, map_add, ha, hb, add_zero]
  have helem : ev (elem idx) = r := by
    change ev (algebraMap (S ⊗[ℤ] R) _ ((1 : S) ⊗ₜ[ℤ] r)) = r
    rw [hev_of]
    change ((Int.castRingHom R) (Polynomial.eval (1 : ℤ) 1)) * r = r
    rw [Polynomial.eval_one, map_one, one_mul]
  rw [helem] at h0R
  exact hr h0R

private theorem sec7e2_RQ_inductionOn {R : Type} [CommRing R] {motive : RQ R → Prop} (z : RQ R)
    (tmul : ∀ (r : R) (q : ℚ), motive ((r ⊗ₜ[ℤ] q : R ⊗[ℤ] ℚ) : RQ R))
    (add : ∀ x y : RQ R, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn (motive := motive) z tmul add

end Sec7e2PowerSeriesHelpers

/-- Paper: Complete Lemma A.7.4.5, p. 583. `s = log(1 + h) = ∑_{k ≥ 1} (−1)^{k−1} hᵏ/k` in `B_ℚ`. -/
theorem exists_logq (R : Type) [CommRing R] :
    ∃! s : BQ(R), ∀ n : ℕ, s - ∑ k ∈ Finset.range n,
        (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) * algebraMap S BQ(R) h ^ (k + 1) ∈
      hIdeal(BQ(R)) ^ (n + 1) := by
  obtain ⟨e, heh, _⟩ := relBase_powerSeries (RQ R)
  let c : ℕ → RQ R := fun k ↦ (-1 : RQ R) ^ k * Ring.inverse (((k + 1 : ℕ) : RQ R))
  let f : PowerSeries (RQ R) := PowerSeries.mk fun m ↦
    match m with
    | 0 => 0
    | k + 1 => c k
  have he_inv : ∀ k : ℕ, e (Ring.inverse (((k + 1 : ℕ) : BQ(R)))) =
      PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R))) := by
    intro k
    have huRQ : IsUnit (((k + 1 : ℕ) : RQ R)) := sec7e2_isUnit_natCast_RQ R k
    have huPS : IsUnit (((k + 1 : ℕ) : PowerSeries (RQ R))) := by
      simpa only [map_natCast] using huRQ.map (PowerSeries.C (R := RQ R))
    have huBQ : IsUnit (((k + 1 : ℕ) : BQ(R))) := by
      simpa only [map_natCast] using huPS.map e.symm.toRingHom
    rw [sec7e2_ringEquiv_ringInverse e huBQ, map_natCast]
    have hmul : ((k + 1 : ℕ) : PowerSeries (RQ R)) *
        PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R))) = 1 := by
      rw [← map_natCast (PowerSeries.C (R := RQ R)), ← map_mul,
        Ring.mul_inverse_cancel _ huRQ, map_one]
    calc
      Ring.inverse (((k + 1 : ℕ) : PowerSeries (RQ R)))
          = Ring.inverse (((k + 1 : ℕ) : PowerSeries (RQ R))) * 1 := (mul_one _).symm
      _ = Ring.inverse (((k + 1 : ℕ) : PowerSeries (RQ R))) *
            (((k + 1 : ℕ) : PowerSeries (RQ R)) *
              PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R)))) := by rw [hmul]
      _ = (Ring.inverse (((k + 1 : ℕ) : PowerSeries (RQ R))) *
            ((k + 1 : ℕ) : PowerSeries (RQ R))) *
            PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R))) := (mul_assoc _ _ _).symm
      _ = PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R))) := by
            rw [Ring.inverse_mul_cancel _ huPS, one_mul]
  have he_term : ∀ k : ℕ,
      e ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) * algebraMap S BQ(R) h ^ (k + 1)) =
        PowerSeries.C (c k) * PowerSeries.X ^ (k + 1) := by
    intro k
    rw [map_mul, map_mul, map_pow, map_neg, map_one, he_inv k, map_pow, heh]
    simp only [c, map_mul, map_pow, map_neg, map_one]
  refine ⟨e.symm f, ?_, ?_⟩
  · intro n
    rw [sec7e2_mem_hIdeal_pow_iff e heh (n + 1)]
    intro j hj
    rw [map_sub, e.apply_symm_apply, map_sum]
    simp only [he_term, map_sub, map_sum, PowerSeries.coeff_C_mul_X_pow]
    cases j with
    | zero =>
      simp only [f, PowerSeries.coeff_mk, sub_eq_zero]
      symm
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    | succ m =>
      have hm : m < n := Nat.lt_of_succ_lt_succ hj
      simp only [f, PowerSeries.coeff_mk, Nat.succ.injEq]
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, sub_self]
      · intro k _ hkm
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      · intro hm'
        exact absurd (Finset.mem_range.mpr hm) hm'
  · intro s' hs'
    apply e.injective
    rw [e.apply_symm_apply]
    ext j
    have hdiff : s' - e.symm f ∈ hIdeal(BQ(R)) ^ (j + 1) := by
      have h1 := hs' j
      have h2 : e.symm f - ∑ k ∈ Finset.range j,
          (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) * algebraMap S BQ(R) h ^ (k + 1) ∈
          hIdeal(BQ(R)) ^ (j + 1) := by
        rw [sec7e2_mem_hIdeal_pow_iff e heh (j + 1)]
        intro r hr
        rw [map_sub, e.apply_symm_apply, map_sum]
        simp only [he_term, map_sub, map_sum, PowerSeries.coeff_C_mul_X_pow]
        cases r with
        | zero =>
          simp only [f, PowerSeries.coeff_mk, sub_eq_zero]
          symm
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        | succ m =>
          have hm : m < j := Nat.lt_of_succ_lt_succ hr
          simp only [f, PowerSeries.coeff_mk, Nat.succ.injEq]
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte, sub_self]
          · intro k _ hkm
            exact ite_eq_right_iff.mpr fun h ↦ by omega
          · intro hm'; exact absurd (Finset.mem_range.mpr hm) hm'
      have hsub := (hIdeal(BQ(R)) ^ (j + 1)).sub_mem h1 h2
      simpa only [sub_sub_sub_cancel_right] using hsub
    have h0 := (sec7e2_mem_hIdeal_pow_iff e heh (j + 1) _).mp hdiff j (Nat.lt_succ_self j)
    rw [map_sub, e.apply_symm_apply, map_sub, sub_eq_zero] at h0
    exact h0

/-- Paper: Complete Lemma A.7.4.5, p. 583. The element `s = log(1 + h)` of `B_ℚ`. -/
def logq (R : Type) [CommRing R] : BQ(R) := (exists_logq R).exists.choose

/-- Paper: Complete Lemma A.7.4.5, p. 583. Characterizing lemma: `logq` is `log(1 + h)` modulo every `h^{n+1}`. -/
theorem logq_spec (R : Type) [CommRing R] (n : ℕ) :
    logq R - ∑ k ∈ Finset.range n,
        (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) * algebraMap S BQ(R) h ^ (k + 1) ∈
      hIdeal(BQ(R)) ^ (n + 1) :=
  (exists_logq R).exists.choose_spec n

section Sec7e2RatDerivHelpers

private theorem sec7e2_isUnit_natCast_BQ (R : Type) [CommRing R] (k : ℕ) :
    IsUnit (((k + 1 : ℕ) : BQ(R))) := by
  obtain ⟨e, _, _⟩ := relBase_powerSeries (RQ R)
  have huRQ : IsUnit (((k + 1 : ℕ) : RQ R)) := sec7e2_isUnit_natCast_RQ R k
  have huPS : IsUnit (((k + 1 : ℕ) : PowerSeries (RQ R))) := by
    simpa only [map_natCast] using huRQ.map (PowerSeries.C (R := RQ R))
  simpa only [map_natCast] using huPS.map e.symm.toRingHom

private theorem sec7e2_derivation_eq_zero_of_etale {P A W : Type} [CommRing P] [CommRing A]
    [CommRing W] [Algebra P A] [Algebra A W] [Algebra.FormallyUnramified P A]
    (E : Derivation ℤ A W) (hE : ∀ p : P, E (algebraMap P A p) = 0) :
    E = 0 := by
  let : Module P W := Module.compHom W (algebraMap P A)
  let : IsScalarTower P A W := ⟨fun p a w ↦ by
    change (p • a) • w = algebraMap P A p • (a • w)
    rw [Algebra.smul_def p a, mul_smul]⟩
  let E' : Derivation P A W :=
    { toFun := E
      map_add' := map_add E
      map_smul' := fun p a ↦ by
        change E (p • a) = p • E a
        rw [Algebra.smul_def, E.leibniz, hE, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  refine Derivation.ext fun a ↦ ?_
  change E' a = 0
  rw [← E'.liftKaehlerDifferential_comp_D,
    Subsingleton.elim (KaehlerDifferential.D P A a) 0, map_zero]

private theorem sec7e2_derivation_eq_zero_of_ratT {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (D : Derivation S BQ(R) BQ(R)) (hD : ∀ j, D (ratT F j) = 0) : D = 0 := by
  let φ : R →+* BQ(R) := (Masullo.ADII.Scholze.constIncl (RQ R)).comp (algebraMap R (RQ R))
  let : Algebra R BQ(R) := φ.toAlgebra
  let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
  let E : Derivation ℤ R BQ(R) :=
    { toFun := fun r ↦ D (φ r)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun z x ↦ by
        change D (φ (z • x)) = z • D (φ x)
        rw [map_zsmul, map_zsmul]
      map_one_eq_zero' := by
        change D (φ 1) = 0
        rw [map_one, D.map_one_eq_zero]
      leibniz' := fun x y ↦ by
        change D (φ (x * y)) = φ x * D (φ y) + φ y * D (φ x)
        rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul] }
  have hEp : ∀ p : MvPolynomial (Fin d) ℤ, E (algebraMap (MvPolynomial (Fin d) ℤ) R p) = 0 := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p ↦ E (algebraMap (MvPolynomial (Fin d) ℤ) R p) = 0)
      p ?_ ?_ ?_
    · intro z
      change E (F.x (MvPolynomial.C z)) = 0
      rw [show MvPolynomial.C z = (z : MvPolynomial (Fin d) ℤ) from
        (map_intCast (MvPolynomial.C (R := ℤ) (σ := Fin d)) z).symm,
        map_intCast, ← zsmul_one, map_zsmul, E.map_one_eq_zero, smul_zero]
    · intro p₁ p₂ hp₁ hp₂
      rw [map_add, map_add, hp₁, hp₂, add_zero]
    · intro p₁ j hp₁
      rw [map_mul, E.leibniz, hp₁, smul_zero, add_zero]
      have hj : E (algebraMap (MvPolynomial (Fin d) ℤ) R (MvPolynomial.X j)) = 0 := by
        change D (Masullo.ADII.Scholze.constIncl (RQ R) (algebraMap R (RQ R) (F.x (MvPolynomial.X j)))) = 0
        rw [← sec7e2_ratT_eq_constIncl F j]
        exact hD j
      rw [hj, smul_zero]
  have hE0 : E = 0 := sec7e2_derivation_eq_zero_of_etale E hEp
  have hRQ : ∀ y : RQ R, D (Masullo.ADII.Scholze.constIncl (RQ R) y) = 0 := by
    intro y
    refine sec7e2_RQ_inductionOn (motive := fun y ↦ D (Masullo.ADII.Scholze.constIncl (RQ R) y) = 0)
      y ?_ ?_
    · intro r q
      have hden_pos : 0 < q.den := q.pos
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hden_pos)
      let a : RQ R := (r ⊗ₜ[ℤ] q : R ⊗[ℤ] ℚ)
      let b : RQ R := (r ⊗ₜ[ℤ] (1 : ℚ) : R ⊗[ℤ] ℚ)
      have hmul : q.den • a = q.num • b := by
        change (q.den : ℕ) • (r ⊗ₜ[ℤ] q) = q.num • (r ⊗ₜ[ℤ] (1 : ℚ))
        rw [← natCast_zsmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul, zsmul_eq_mul, zsmul_eq_mul,
          mul_one, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
      have hDmul : (q.den : BQ(R)) * D (Masullo.ADII.Scholze.constIncl (RQ R) a) = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, hmul, map_zsmul, map_zsmul]
        have hr0 : D (Masullo.ADII.Scholze.constIncl (RQ R) b) = 0 := by
          have hb : b = algebraMap R (RQ R) r := (rq_algebraMap R r).symm
          rw [hb]
          exact DFunLike.congr_fun hE0 r
        rw [hr0, smul_zero]
      have hu : IsUnit ((q.den : ℕ) : BQ(R)) := by
        rw [hk]; exact sec7e2_isUnit_natCast_BQ R k
      exact hu.mul_right_eq_zero.mp hDmul
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, add_zero]
  obtain ⟨e, heh, hec⟩ := relBase_powerSeries (RQ R)
  have hD_hpow : ∀ m : ℕ, D (algebraMap S BQ(R) h ^ m) = 0 := by
    intro m
    rw [← map_pow]
    exact D.map_algebraMap _
  refine Derivation.ext fun x ↦ ?_
  rw [zero_apply]
  apply e.injective
  rw [map_zero]
  ext n
  rw [map_zero]
  have hmem : D x ∈ hIdeal(BQ(R)) ^ (n + 1) := by
    let g : PowerSeries (RQ R) := PowerSeries.mk fun j ↦ PowerSeries.coeff (j + (n + 1)) (e x)
    have hsplit : e x = (∑ k ∈ Finset.range (n + 1),
        PowerSeries.C (PowerSeries.coeff k (e x)) * PowerSeries.X ^ k) +
        PowerSeries.X ^ (n + 1) * g := by
      ext j
      rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
      by_cases hj : j < n + 1
      · have hnot : ¬ (n + 1 ≤ j) := not_le.mpr hj
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero]
        rw [Finset.sum_eq_single j]
        · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        · intro k _ hkj
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkj)]
        · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
      · have hle : n + 1 ≤ j := not_lt.mp hj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        have hsum0 : ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff j (PowerSeries.C (PowerSeries.coeff k (e x)) * PowerSeries.X ^ k) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [PowerSeries.coeff_C_mul_X_pow]
          have hkj : j ≠ k := by have := Finset.mem_range.mp hk; omega
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)
        rw [hsum0, zero_add]
        simp only [g, PowerSeries.coeff_mk, Nat.sub_add_cancel hle]
    have hx_eq : x = (∑ k ∈ Finset.range (n + 1),
        Masullo.ADII.Scholze.constIncl (RQ R) (PowerSeries.coeff k (e x)) *
          algebraMap S BQ(R) h ^ k) +
        algebraMap S BQ(R) h ^ (n + 1) * e.symm g := by
      apply e.injective
      calc
        e x = (∑ k ∈ Finset.range (n + 1),
              PowerSeries.C (PowerSeries.coeff k (e x)) * PowerSeries.X ^ k) +
            PowerSeries.X ^ (n + 1) * g := hsplit
        _ = e ((∑ k ∈ Finset.range (n + 1),
              Masullo.ADII.Scholze.constIncl (RQ R) (PowerSeries.coeff k (e x)) *
                algebraMap S BQ(R) h ^ k) +
            algebraMap S BQ(R) h ^ (n + 1) * e.symm g) := by
          rw [map_add, map_sum, map_mul, map_pow, heh, e.apply_symm_apply]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, hec, map_pow, heh]
    rw [hx_eq, map_add, map_sum, D.leibniz, hD_hpow (n + 1), smul_zero, add_zero]
    have hsum0 : ∑ k ∈ Finset.range (n + 1),
        D (Masullo.ADII.Scholze.constIncl (RQ R) (PowerSeries.coeff k (e x)) *
          algebraMap S BQ(R) h ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [D.leibniz, hD_hpow k, hRQ, smul_zero, smul_zero, add_zero]
    rw [hsum0, zero_add, smul_eq_mul, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨D (e.symm g), rfl⟩
  exact (sec7e2_mem_hIdeal_pow_iff e heh (n + 1) (D x)).mp hmem n (Nat.lt_succ_self n)

end Sec7e2RatDerivHelpers

/-- Paper: Complete Lemma A.7.4.5, p. 583 ("this derivation equals `Tᵢ∂ᵢ`, where `∂ᵢ = ∂/∂Tᵢ`"). The coordinate
derivation `∂ᵢ` of `B_ℚ` relative to `ℚ⟦h⟧`: the unique `S`-linear derivation with `∂ᵢ(Tⱼ) = δᵢⱼ`
(unique by étaleness and `h`-adic continuity). -/
theorem exists_ratDeriv (F : ZFrame d R) (i : Fin d) :
    ∃! D : Derivation S BQ(R) BQ(R), ∀ j, D (ratT F j) = if j = i then 1 else 0 := by
  obtain ⟨eR, heRh, heRc⟩ := relBase_powerSeries R
  let evR : Ah(R) →+* R := (PowerSeries.constantCoeff (R := R)).comp eR.toRingHom
  have hevR_c : ∀ r : R, evR (Masullo.ADII.Scholze.constIncl R r) = r := fun r ↦ by
    change PowerSeries.constantCoeff (eR (Masullo.ADII.Scholze.constIncl R r)) = r
    rw [heRc, PowerSeries.constantCoeff_C]
  have hevR_h : evR (algebraMap S Ah(R) h) = 0 := by
    change PowerSeries.constantCoeff (eR (algebraMap S Ah(R) h)) = 0
    rw [heRh, PowerSeries.constantCoeff_X]
  let dR : R →ₗ[ℤ] R :=
    { toFun := fun r ↦ evR (F.lift.partialOp i (Masullo.ADII.Scholze.constIncl R r))
      map_add' := fun a b ↦ by simp only [map_add]
      map_smul' := fun z a ↦ by simp only [map_zsmul, RingHom.id_apply] }
  have hdR_mul : ∀ a b : R, dR (a * b) = a * dR b + dR a * b := by
    intro a b
    change evR (F.lift.partialOp i (Masullo.ADII.Scholze.constIncl R (a * b))) = _
    rw [map_mul, (intDatum_laws F).2.1, map_add, map_mul, map_mul, hevR_c]
    have hshift : evR (F.lift.shift i (Masullo.ADII.Scholze.constIncl R a)) = a := by
      rw [(intDatum_laws F).1, map_add, hevR_c, map_mul, map_mul, hevR_h, zero_mul, zero_mul,
        add_zero]
    rw [hshift]
    rfl
  have hdR_coord : ∀ j : Fin d, dR (F.x (MvPolynomial.X j)) = if j = i then 1 else 0 := by
    intro j
    have ht : Masullo.ADII.Scholze.constIncl R (F.x (MvPolynomial.X j)) = F.lift.t j := by
      change algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] F.x (MvPolynomial.X j)) =
        algebraMap (S ⊗[ℤ] R) Ah(R) (F.lift.g (MvPolynomial.X j))
      rw [Masullo.ADII.Scholze.ZFrame.lift_g_X]
    change evR (F.lift.partialOp i (Masullo.ADII.Scholze.constIncl R (F.x (MvPolynomial.X j)))) = _
    rw [ht]
    by_cases hji : j = i
    · subst hji
      rw [sec7e2_partialOp_t F j, map_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [sec7e2_partialOp_t_ne F hji, map_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
  let dRQ : RQ R →ₗ[ℤ] RQ R := dR.rTensor ℚ
  have hdRQ_tmul : ∀ (r : R) (q : ℚ), dRQ (r ⊗ₜ[ℤ] q) = (dR r) ⊗ₜ[ℤ] q := fun _ _ ↦ rfl
  have hdRQ_mul : ∀ x y : RQ R, dRQ (x * y) = x * dRQ y + dRQ x * y := by
    intro x y
    refine sec7e2_RQ_inductionOn (motive := fun x ↦ dRQ (x * y) = x * dRQ y + dRQ x * y) x ?_ ?_
    · intro r₁ q₁
      let a : RQ R := (r₁ ⊗ₜ[ℤ] q₁ : R ⊗[ℤ] ℚ)
      refine sec7e2_RQ_inductionOn (motive := fun y ↦ dRQ (a * y) = a * dRQ y + dRQ a * y) y ?_ ?_
      · intro r₂ q₂
        let b : RQ R := (r₂ ⊗ₜ[ℤ] q₂ : R ⊗[ℤ] ℚ)
        have hmul : a * b = (((r₁ * r₂) ⊗ₜ[ℤ] (q₁ * q₂) : R ⊗[ℤ] ℚ) : RQ R) :=
          Algebra.TensorProduct.tmul_mul_tmul r₁ r₂ q₁ q₂
        have hmul1 : a * dRQ b = (((r₁ * dR r₂) ⊗ₜ[ℤ] (q₁ * q₂) : R ⊗[ℤ] ℚ) : RQ R) :=
          Algebra.TensorProduct.tmul_mul_tmul r₁ (dR r₂) q₁ q₂
        have hmul2 : dRQ a * b = (((dR r₁ * r₂) ⊗ₜ[ℤ] (q₁ * q₂) : R ⊗[ℤ] ℚ) : RQ R) :=
          Algebra.TensorProduct.tmul_mul_tmul (dR r₁) r₂ q₁ q₂
        change dRQ (a * b) = a * dRQ b + dRQ a * b
        rw [hmul, hmul1, hmul2, hdRQ_tmul, hdR_mul]
        exact TensorProduct.add_tmul (r₁ * dR r₂) (dR r₁ * r₂) (q₁ * q₂)
      · intro y₁ y₂ hy₁ hy₂
        rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add, mul_add]
        abel
    · intro x₁ x₂ hx₁ hx₂
      rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul, add_mul]
      abel
  have hdRQ_one : dRQ 1 = 0 := by
    have h1 := hdRQ_mul 1 1
    rw [one_mul, mul_one, one_mul] at h1
    exact (add_eq_left.mp h1.symm)
  obtain ⟨e, heh, hec⟩ := relBase_powerSeries (RQ R)
  let dPS : PowerSeries (RQ R) → PowerSeries (RQ R) :=
    fun f ↦ PowerSeries.mk fun n ↦ dRQ (PowerSeries.coeff n f)
  have hdPS_add : ∀ f g, dPS (f + g) = dPS f + dPS g := fun f g ↦ by
    ext n; simp only [dPS, PowerSeries.coeff_mk, map_add]
  have hdPS_mul : ∀ f g, dPS (f * g) = f * dPS g + dPS f * g := fun f g ↦ by
    ext n
    simp only [dPS, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, map_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hdRQ_mul]
  have hdPS_X : dPS PowerSeries.X = 0 := by
    ext n
    simp only [dPS, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
    split_ifs
    · exact hdRQ_one
    · exact map_zero dRQ
  have hdPS_C : ∀ a : RQ R, dPS (PowerSeries.C a) = PowerSeries.C (dRQ a) := fun a ↦ by
    ext n
    simp only [dPS, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    split_ifs
    · rfl
    · exact map_zero dRQ
  have hD_add : ∀ x y : BQ(R), e.symm (dPS (e (x + y))) =
      e.symm (dPS (e x)) + e.symm (dPS (e y)) := fun x y ↦ by
    rw [map_add, hdPS_add, map_add]
  have hD_mul : ∀ x y : BQ(R), e.symm (dPS (e (x * y))) =
      x * e.symm (dPS (e y)) + y * e.symm (dPS (e x)) := fun x y ↦ by
    rw [map_mul, hdPS_mul, map_add, map_mul, map_mul, e.symm_apply_apply, e.symm_apply_apply,
      mul_comm y]
  have hD_one : e.symm (dPS (e 1)) = 0 := by
    rw [map_one, show (1 : PowerSeries (RQ R)) = PowerSeries.C 1 from rfl, hdPS_C, hdRQ_one,
      map_zero, map_zero]
  have hD_h : e.symm (dPS (e (algebraMap S BQ(R) h))) = 0 := by
    rw [heh, hdPS_X, map_zero]
  have hD_S : ∀ p : S, e.symm (dPS (e (algebraMap S BQ(R) p))) = 0 := by
    intro p
    refine Polynomial.induction_on' p ?_ ?_
    · intro p₁ p₂ hp₁ hp₂
      rw [map_add, hD_add, hp₁, hp₂, add_zero]
    · intro k z
      have hX : e.symm (dPS (e (algebraMap S BQ(R) Polynomial.X))) = 0 := by
        have hXh : algebraMap S BQ(R) Polynomial.X = algebraMap S BQ(R) h + 1 := by
          rw [← map_one (algebraMap S BQ(R)), ← map_add]
          congr 1
          change Polynomial.X = (Polynomial.X - 1) + 1
          ring
        rw [hXh, hD_add, hD_h, hD_one, add_zero]
      have hXpow : ∀ m : ℕ, e.symm (dPS (e (algebraMap S BQ(R) (Polynomial.X ^ m)))) = 0 := by
        intro m
        induction m with
        | zero => rw [pow_zero, map_one]; exact hD_one
        | succ m ih =>
          rw [pow_succ, map_mul, hD_mul, ih, hX, mul_zero, mul_zero, add_zero]
      have hC : e.symm (dPS (e (algebraMap S BQ(R) (Polynomial.C z)))) = 0 := by
        have hz : algebraMap S BQ(R) (Polynomial.C z) = (z : BQ(R)) := by
          rw [show Polynomial.C z = (z : S) from (map_intCast (Polynomial.C (R := ℤ)) z).symm,
            map_intCast]
        rw [hz, ← zsmul_one, map_zsmul]
        have hdPS_zsmul : ∀ (c : ℤ) (f : PowerSeries (RQ R)), dPS (c • f) = c • dPS f := by
          intro c f; ext m; simp only [dPS, PowerSeries.coeff_mk, map_zsmul]
        rw [hdPS_zsmul, map_zsmul, hD_one, smul_zero]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hD_mul, hXpow k, hC, mul_zero, mul_zero,
        add_zero]
  let D : Derivation S BQ(R) BQ(R) :=
    { toFun := fun x ↦ e.symm (dPS (e x))
      map_add' := hD_add
      map_smul' := fun p x ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [hD_mul, hD_S p, mul_zero, add_zero]
      map_one_eq_zero' := hD_one
      leibniz' := fun x y ↦ by
        change e.symm (dPS (e (x * y))) = x * e.symm (dPS (e y)) + y * e.symm (dPS (e x))
        exact hD_mul x y }
  refine ⟨D, ?_, ?_⟩
  · intro j
    change e.symm (dPS (e (ratT F j))) = if j = i then 1 else 0
    rw [sec7e2_ratT_eq_constIncl F j, hec, hdPS_C, rq_algebraMap, hdRQ_tmul, hdR_coord j]
    split_ifs
    · change e.symm (PowerSeries.C (1 : RQ R)) = 1
      rw [map_one, map_one]
    · rw [TensorProduct.zero_tmul]
      change e.symm (PowerSeries.C (0 : RQ R)) = 0
      rw [map_zero, map_zero]
  · intro D' hD'
    have h0 : D' - D = 0 := sec7e2_derivation_eq_zero_of_ratT F (D' - D) fun j ↦ by
      rw [sub_apply, hD' j]
      change (if j = i then 1 else 0) - e.symm (dPS (e (ratT F j))) = 0
      rw [sec7e2_ratT_eq_constIncl F j, hec, hdPS_C, rq_algebraMap, hdRQ_tmul, hdR_coord j]
      split_ifs
      · change 1 - e.symm (PowerSeries.C (1 : RQ R)) = 0
        rw [map_one, map_one, sub_self]
      · rw [TensorProduct.zero_tmul]
        change 0 - e.symm (PowerSeries.C (0 : RQ R)) = 0
        rw [map_zero, map_zero, sub_self]
    exact sub_eq_zero.mp h0

/-- Paper: Complete Lemma A.7.4.5, p. 583. The derivation `∂ᵢ = ∂/∂Tᵢ` of `B_ℚ`. -/
def ratDeriv (F : ZFrame d R) (i : Fin d) : Derivation S BQ(R) BQ(R) :=
  (exists_ratDeriv F i).exists.choose

/-- Paper: Complete Lemma A.7.4.5, p. 583. Characterizing lemma: `∂ᵢ(Tⱼ) = δᵢⱼ`. -/
theorem ratDeriv_spec (F : ZFrame d R) (i j : Fin d) :
    ratDeriv F i (ratT F j) = if j = i then 1 else 0 :=
  (exists_ratDeriv F i).exists.choose_spec j

section Sec7e2RatDerivSum

private theorem sec7e2_derivation_sum_apply {R : Type} [CommRing R]
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Derivation S BQ(R) BQ(R)) (b : BQ(R)) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_apply]
  | insert a s ha ih => simp only [Finset.sum_insert ha, add_apply, ih]

private theorem sec7e2_addMonoidHom_sum_apply {M : Type} [AddCommGroup M]
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → M →+ M) (v : M) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, AddMonoidHom.zero_apply]
  | insert a s ha ih => simp only [Finset.sum_insert ha, AddMonoidHom.add_apply, ih]

private theorem sec7e2_derivation_eq_sum {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (θ : Derivation S BQ(R) BQ(R)) :
    θ = ∑ i : Fin d, θ (ratT F i) • ratDeriv F i := by
  have h0 : θ - ∑ i : Fin d, θ (ratT F i) • ratDeriv F i = 0 := by
    apply sec7e2_derivation_eq_zero_of_ratT F
    intro j
    rw [sub_apply, sec7e2_derivation_sum_apply]
    simp only [smul_apply, ratDeriv_spec F _ j, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, sub_self]
    · intro i _ hij
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact sub_eq_zero.mp h0

end Sec7e2RatDerivSum

/-! ### Lemma 7.4.5: the logarithm of a semilinear scaling -/

/-- Paper: Complete Lemma A.7.4.5, p. 583. The operator `Vᵢ = Gᵢ − 1 = hTᵢDᵢ`. -/
@[expose] def scalingDiff {F : ZFrame d R} (X : TwObj (ratDatum F)) (i : Fin d) : X.M →+ X.M :=
  (DistribSMul.toAddMonoidHom X.M ((ratDatum F).c i)).comp (X.conn.D i)

section Sec7e2FinProjHelpers

private theorem sec7e2_mem_hPow_smul_iff {R M : Type} [CommRing R] [AddCommGroup M]
    [Module BQ(R) M] (m : ℕ) (v : M) :
    v ∈ (hIdeal(BQ(R)) ^ m) • (⊤ : Submodule BQ(R) M) ↔
      ∃ w : M, v = algebraMap S BQ(R) h ^ m • w := by
  constructor
  · intro hv
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro r hr x _
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
      obtain ⟨q, rfl⟩ := hr
      exact ⟨q • x, by rw [mul_smul]⟩
    · rintro x y ⟨wx, rfl⟩ ⟨wy, rfl⟩
      exact ⟨wx + wy, (smul_add _ _ _).symm⟩
  · rintro ⟨w, rfl⟩
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _

private theorem sec7e2_finProj_retract {R M : Type} [CommRing R] [AddCommGroup M]
    [Module BQ(R) M] [Module.Finite BQ(R) M] [Module.Projective BQ(R) M] :
    ∃ (s : Finset M) (p : (s → BQ(R)) →ₗ[BQ(R)] M) (ι : M →ₗ[BQ(R)] (s → BQ(R))),
      p.comp ι = LinearMap.id := by
  obtain ⟨s, hs⟩ := ‹Module.Finite BQ(R) M›.fg_top
  let p : (s → BQ(R)) →ₗ[BQ(R)] M := Fintype.linearCombination BQ(R) (Subtype.val : s → M)
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, Subtype.range_coe_subtype]
    exact hs
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property p LinearMap.id hp
  exact ⟨s, p, ι, hι⟩

private theorem sec7e2_h_hausdorff {R M : Type} [CommRing R] [AddCommGroup M]
    [Module BQ(R) M] [Module.Finite BQ(R) M] [Module.Projective BQ(R) M] {v : M}
    (hv : ∀ m : ℕ, v ∈ (hIdeal(BQ(R)) ^ m) • (⊤ : Submodule BQ(R) M)) : v = 0 := by
  obtain ⟨s, p, ι, hpι⟩ := sec7e2_finProj_retract (R := R) (M := M)
  obtain ⟨e, heh, _⟩ := relBase_powerSeries (RQ R)
  have hι : ι v = 0 := by
    funext j
    apply e.injective
    rw [Pi.zero_apply, map_zero]
    ext m
    rw [map_zero]
    obtain ⟨w, hw⟩ := (sec7e2_mem_hPow_smul_iff (m + 1) v).mp (hv (m + 1))
    have hmem : ι v j ∈ hIdeal(BQ(R)) ^ (m + 1) := by
      rw [hw, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact ⟨ι w j, rfl⟩
    exact (sec7e2_mem_hIdeal_pow_iff e heh (m + 1) _).mp hmem m (Nat.lt_succ_self m)
  calc
    v = (p.comp ι) v := by rw [hpι, LinearMap.id_apply]
    _ = p (ι v) := rfl
    _ = 0 := by rw [hι, map_zero]

private theorem sec7e2_smul_regular_of_projective {R M : Type} [CommRing R] [AddCommGroup M]
    [Module BQ(R) M] [Module.Finite BQ(R) M] [Module.Projective BQ(R) M] {c : BQ(R)}
    (hc : IsSMulRegular BQ(R) c) : IsSMulRegular M c := by
  obtain ⟨s, p, ι, hpι⟩ := sec7e2_finProj_retract (R := R) (M := M)
  intro v w hvw
  have hι : ι v = ι w := by
    funext j
    apply hc
    have h1 := congrFun (congrArg ι hvw) j
    simpa only [LinearMap.map_smul, Pi.smul_apply] using h1
  calc
    v = (p.comp ι) v := by rw [hpι, LinearMap.id_apply]
    _ = p (ι v) := rfl
    _ = p (ι w) := by rw [hι]
    _ = (p.comp ι) w := rfl
    _ = w := by rw [hpι, LinearMap.id_apply]

private theorem sec7e2_h_series {R M : Type} [CommRing R] [AddCommGroup M]
    [Module BQ(R) M] [Module.Finite BQ(R) M] [Module.Projective BQ(R) M]
    (u : ℕ → M) (hu : ∀ k : ℕ, u k ∈ (hIdeal(BQ(R)) ^ k) • (⊤ : Submodule BQ(R) M)) :
    ∃! L : M, ∀ n : ℕ, L - ∑ k ∈ Finset.range n, u k ∈
      (hIdeal(BQ(R)) ^ n) • (⊤ : Submodule BQ(R) M) := by
  obtain ⟨s, p, ι, hpι⟩ := sec7e2_finProj_retract (R := R) (M := M)
  obtain ⟨e, heh, _⟩ := relBase_powerSeries (RQ R)
  let g : s → PowerSeries (RQ R) := fun j ↦
    PowerSeries.mk fun m ↦ PowerSeries.coeff m (e (∑ k ∈ Finset.range (m + 1), ι (u k) j))
  let w : s → BQ(R) := fun j ↦ e.symm (g j)
  let L : M := p w
  have hL : ∀ n : ℕ, L - ∑ k ∈ Finset.range n, u k ∈
      (hIdeal(BQ(R)) ^ n) • (⊤ : Submodule BQ(R) M) := by
    intro n
    have hcoord : ∀ j : s, w j - ∑ k ∈ Finset.range n, ι (u k) j ∈ hIdeal(BQ(R)) ^ n := by
      intro j
      rw [sec7e2_mem_hIdeal_pow_iff e heh n]
      intro m hm
      rw [map_sub, e.apply_symm_apply, map_sub, PowerSeries.coeff_mk, sub_eq_zero]
      have hsub : Finset.range (m + 1) ⊆ Finset.range n := Finset.range_mono (Nat.succ_le_of_lt hm)
      rw [map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_subset hsub fun k hk hkm ↦ ?_
      have hmk : m < k := by
        have := Finset.mem_range.mp hk
        have hnot : ¬ k < m + 1 := fun hlt ↦ hkm (Finset.mem_range.mpr hlt)
        omega
      obtain ⟨z, hz⟩ := (sec7e2_mem_hPow_smul_iff k (u k)).mp (hu k)
      have hmem : ι (u k) j ∈ hIdeal(BQ(R)) ^ k := by
        rw [hz, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        exact ⟨ι z j, rfl⟩
      exact (sec7e2_mem_hIdeal_pow_iff e heh k _).mp hmem m hmk
    have hdvd : ∀ j : s, ∃ q : BQ(R), w j - ∑ k ∈ Finset.range n, ι (u k) j =
        algebraMap S BQ(R) h ^ n * q := fun j ↦ by
      have h1 := hcoord j
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
      exact h1
    let q : s → BQ(R) := fun j ↦ (hdvd j).choose
    have hq : w - ∑ k ∈ Finset.range n, ι (u k) = algebraMap S BQ(R) h ^ n • q := by
      funext j
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (hdvd j).choose_spec
    rw [sec7e2_mem_hPow_smul_iff]
    refine ⟨p q, ?_⟩
    have hsum : ∑ k ∈ Finset.range n, u k = p (∑ k ∈ Finset.range n, ι (u k)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (LinearMap.congr_fun hpι (u k)).symm
    rw [hsum, ← map_sub, hq, map_smul]
  refine ⟨L, hL, fun L' hL' ↦ ?_⟩
  apply sub_eq_zero.mp
  apply sec7e2_h_hausdorff (R := R)
  intro n
  have hsub := ((hIdeal(BQ(R)) ^ n) • (⊤ : Submodule BQ(R) M)).sub_mem (hL' n) (hL n)
  simpa only [sub_sub_sub_cancel_right] using hsub

private theorem sec7e2_logq_eq_h_mul_unit (R : Type) [CommRing R] :
    ∃ u : BQ(R)ˣ, logq R = algebraMap S BQ(R) h * (u : BQ(R)) := by
  obtain ⟨e, heh, _⟩ := relBase_powerSeries (RQ R)
  let c : ℕ → RQ R := fun k ↦ (-1 : RQ R) ^ k * Ring.inverse (((k + 1 : ℕ) : RQ R))
  let g : PowerSeries (RQ R) := PowerSeries.mk c
  have hg0 : PowerSeries.constantCoeff g = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [g, c, PowerSeries.coeff_mk, pow_zero, zero_add, Nat.cast_one,
      Ring.inverse_one (RQ R), mul_one]
  have hgu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hg0]; exact isUnit_one)
  let u : BQ(R)ˣ := Units.map e.symm.toRingHom.toMonoidHom hgu.unit
  have he_inv : ∀ k : ℕ, e (Ring.inverse (((k + 1 : ℕ) : BQ(R)))) =
      PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R))) := by
    intro k
    have huRQ : IsUnit (((k + 1 : ℕ) : RQ R)) := sec7e2_isUnit_natCast_RQ R k
    have huPS : IsUnit (((k + 1 : ℕ) : PowerSeries (RQ R))) := by
      simpa only [map_natCast] using huRQ.map (PowerSeries.C (R := RQ R))
    have huBQ : IsUnit (((k + 1 : ℕ) : BQ(R))) := sec7e2_isUnit_natCast_BQ R k
    rw [sec7e2_ringEquiv_ringInverse e huBQ, map_natCast]
    have hmul : ((k + 1 : ℕ) : PowerSeries (RQ R)) *
        PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R))) = 1 := by
      rw [← map_natCast (PowerSeries.C (R := RQ R)), ← map_mul,
        Ring.mul_inverse_cancel _ huRQ, map_one]
    calc
      Ring.inverse (((k + 1 : ℕ) : PowerSeries (RQ R)))
          = Ring.inverse (((k + 1 : ℕ) : PowerSeries (RQ R))) * 1 := (mul_one _).symm
      _ = Ring.inverse (((k + 1 : ℕ) : PowerSeries (RQ R))) *
            (((k + 1 : ℕ) : PowerSeries (RQ R)) *
              PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R)))) := by rw [hmul]
      _ = (Ring.inverse (((k + 1 : ℕ) : PowerSeries (RQ R))) *
            ((k + 1 : ℕ) : PowerSeries (RQ R))) *
            PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R))) := (mul_assoc _ _ _).symm
      _ = PowerSeries.C (Ring.inverse (((k + 1 : ℕ) : RQ R))) := by
            rw [Ring.inverse_mul_cancel _ huPS, one_mul]
  refine ⟨u, e.injective ?_⟩
  rw [map_mul, heh]
  have heu : e (u : BQ(R)) = g := by
    change e (e.symm (hgu.unit : PowerSeries (RQ R))) = g
    rw [e.apply_symm_apply]
    exact hgu.unit_spec
  rw [heu]
  ext m
  have hsp := (sec7e2_mem_hIdeal_pow_iff e heh (m + 1) _).mp (logq_spec R m) m (Nat.lt_succ_self m)
  rw [map_sub, map_sub, sub_eq_zero] at hsp
  rw [hsp, map_sum, map_sum]
  cases m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [g, PowerSeries.coeff_mk]
    have hterm : ∀ j : ℕ,
        PowerSeries.coeff (k + 1) (e ((-1 : BQ(R)) ^ j * Ring.inverse (((j + 1 : ℕ) : BQ(R))) *
          algebraMap S BQ(R) h ^ (j + 1))) = if k + 1 = j + 1 then c j else 0 := fun j ↦ by
      rw [e.map_mul, e.map_mul, e.map_pow, map_neg, map_one, he_inv j, e.map_pow, heh]
      have hC : (-1 : PowerSeries (RQ R)) ^ j *
          PowerSeries.C (Ring.inverse (((j + 1 : ℕ) : RQ R))) = PowerSeries.C (c j) := by
        simp only [c, map_mul, map_pow, map_neg, map_one]
      rw [hC, PowerSeries.coeff_C_mul_X_pow]
    simp_rw [hterm]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
    · intro j _ hjk
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

private theorem sec7e2_regular_logq_mul_ratT {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i : Fin d) : IsSMulRegular BQ(R) (logq R * ratT F i) := by
  obtain ⟨u, hu⟩ := sec7e2_logq_eq_h_mul_unit R
  intro a b hab
  simp only [smul_eq_mul, hu] at hab
  have h1 : (u : BQ(R)) * ((algebraMap S BQ(R) h * ratT F i) * a) =
      (u : BQ(R)) * ((algebraMap S BQ(R) h * ratT F i) * b) := by
    calc
      (u : BQ(R)) * ((algebraMap S BQ(R) h * ratT F i) * a)
          = algebraMap S BQ(R) h * (u : BQ(R)) * ratT F i * a := by ring
      _ = algebraMap S BQ(R) h * (u : BQ(R)) * ratT F i * b := hab
      _ = (u : BQ(R)) * ((algebraMap S BQ(R) h * ratT F i) * b) := by ring
  exact (ratDatum F).regular i (u.isUnit.mul_left_cancel h1)

private theorem sec7e2_ratJackson_algebraMap {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i : Fin d) (p : S) : ratJackson F i (algebraMap S BQ(R) p) = 0 := by
  apply (ratDatum F).regular i
  change algebraMap S BQ(R) h * ratT F i * ratJackson F i (algebraMap S BQ(R) p) =
    algebraMap S BQ(R) h * ratT F i * 0
  rw [ratJackson_spec, (ratShift F i).commutes, sub_self, mul_zero]

private theorem sec7e2_twConn_smul_S {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    (X : TwObj (ratDatum F)) (i : Fin d) (p : S) (v : X.M) :
    X.conn.D i (algebraMap S BQ(R) p • v) = algebraMap S BQ(R) p • X.conn.D i v := by
  rw [X.conn.leibniz]
  change ratShift F i (algebraMap S BQ(R) p) • X.conn.D i v +
    ratJackson F i (algebraMap S BQ(R) p) • v = _
  rw [(ratShift F i).commutes, sec7e2_ratJackson_algebraMap, zero_smul, add_zero]

private theorem sec7e2_scalingDiff_smul_S {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    (X : TwObj (ratDatum F)) (i : Fin d) (p : S) (v : X.M) :
    scalingDiff X i (algebraMap S BQ(R) p • v) = algebraMap S BQ(R) p • scalingDiff X i v := by
  change (ratDatum F).c i • X.conn.D i (algebraMap S BQ(R) p • v) =
    algebraMap S BQ(R) p • ((ratDatum F).c i • X.conn.D i v)
  rw [sec7e2_twConn_smul_S, smul_comm]

end Sec7e2FinProjHelpers

/-- Paper: Complete Lemma A.7.4.5, p. 583, `lem:i7-log-connection`, display (A.7.4.5), with its proof. Over `B_ℚ`,
for a finite projective module with flat `q`-connection there are unique operators
`∂ᵢ^M = log Gᵢ/(sTᵢ)` (`V_i(M) ⊆ hTᵢM` and `Vᵢⁿ(M) ⊆ hⁿTᵢM` give convergence): `sTᵢ∂ᵢ^M` agrees with
`∑_{k=1}^{n} (−1)^{k−1}Vᵢᵏ/k` modulo `h^{n+1}M` for every `n`. -/
theorem exists_logConn {F : ZFrame d R} (X : TwObj (ratDatum F)) :
    ∃! P : Fin d → X.M →+ X.M, ∀ i n v,
      (logq R * ratT F i) • P i v - ∑ k ∈ Finset.range n,
          ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) • (⇑(scalingDiff X i))^[k + 1] v ∈
        (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M) := by
  have : Module.Finite BQ(R) X.M := X.finite
  have : Module.Projective BQ(R) X.M := X.projective
  obtain ⟨u, hu⟩ := sec7e2_logq_eq_h_mul_unit R
  let W : Fin d → ℕ → X.M → X.M := fun i k v ↦
    Nat.rec (X.conn.D i v) (fun _ w ↦ X.conn.D i (ratT F i • w)) k
  have hW_spec : ∀ i k v,
      (⇑(scalingDiff X i))^[k + 1] v =
        (algebraMap S BQ(R) h ^ (k + 1) * ratT F i) • W i k v := by
    intro i k v
    induction k with
    | zero =>
      rw [Function.iterate_one, pow_one]
      rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, mul_smul]
      rw [← map_pow, sec7e2_scalingDiff_smul_S, map_pow]
      change algebraMap S BQ(R) h ^ (k + 1) •
        ((algebraMap S BQ(R) h * ratT F i) • X.conn.D i (ratT F i • W i k v)) = _
      rw [← mul_smul]
      congr 1
      rw [pow_succ]
      ring
  let term : Fin d → X.M → ℕ → X.M := fun i v k ↦
    (((u⁻¹ : BQ(R)ˣ) : BQ(R)) * (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) *
      algebraMap S BQ(R) h ^ k) • W i k v
  have hterm_mem : ∀ i v k,
      term i v k ∈ (hIdeal(BQ(R)) ^ k) • (⊤ : Submodule BQ(R) X.M) := by
    intro i v k
    rw [sec7e2_mem_hPow_smul_iff]
    refine ⟨(((u⁻¹ : BQ(R)ˣ) : BQ(R)) * (-1 : BQ(R)) ^ k *
      Ring.inverse (((k + 1 : ℕ)) : BQ(R))) • W i k v, ?_⟩
    dsimp only [term]
    rw [← mul_smul]
    congr 1
    exact mul_comm _ _
  have hterm_mul : ∀ i v k,
      (logq R * ratT F i) • term i v k =
        ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
          (⇑(scalingDiff X i))^[k + 1] v := by
    intro i v k
    rw [hW_spec i k v, ← mul_smul, ← mul_smul, hu]
    congr 1
    calc
      algebraMap S BQ(R) h * (u : BQ(R)) * ratT F i *
          (((u⁻¹ : BQ(R)ˣ) : BQ(R)) * (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) *
            algebraMap S BQ(R) h ^ k)
          = ((u : BQ(R)) * ((u⁻¹ : BQ(R)ˣ) : BQ(R))) *
            ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) *
              (algebraMap S BQ(R) h ^ (k + 1) * ratT F i)) := by rw [pow_succ]; ring
      _ = (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) *
            (algebraMap S BQ(R) h ^ (k + 1) * ratT F i) := by
          rw [Units.mul_inv, one_mul]
  let Pfun : Fin d → X.M → X.M := fun i v ↦ (sec7e2_h_series (term i v) (hterm_mem i v)).exists.choose
  have hPfun : ∀ i n v,
      (logq R * ratT F i) • Pfun i v - ∑ k ∈ Finset.range n,
          ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff X i))^[k + 1] v ∈
        (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M) := by
    intro i n v
    have hsp := (sec7e2_h_series (term i v) (hterm_mem i v)).exists.choose_spec n
    obtain ⟨z, hz⟩ := (sec7e2_mem_hPow_smul_iff n _).mp hsp
    rw [sec7e2_mem_hPow_smul_iff]
    refine ⟨((u : BQ(R)) * ratT F i) • z, ?_⟩
    calc
      (logq R * ratT F i) • Pfun i v - ∑ k ∈ Finset.range n,
            ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
              (⇑(scalingDiff X i))^[k + 1] v
          = (logq R * ratT F i) • (Pfun i v - ∑ k ∈ Finset.range n, term i v k) := by
              rw [smul_sub, Finset.smul_sum]
              congr 1
              exact Finset.sum_congr rfl fun k _ ↦ (hterm_mul i v k).symm
      _ = (logq R * ratT F i) • (algebraMap S BQ(R) h ^ n • z) := by rw [hz]
      _ = algebraMap S BQ(R) h ^ (n + 1) • (((u : BQ(R)) * ratT F i) • z) := by
            rw [← mul_smul, ← mul_smul, hu, pow_succ]
            congr 1
            ring
  have huniq : ∀ (i : Fin d) (v x y : X.M),
      (∀ n, (logq R * ratT F i) • x - ∑ k ∈ Finset.range n,
          ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff X i))^[k + 1] v ∈
          (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M)) →
      (∀ n, (logq R * ratT F i) • y - ∑ k ∈ Finset.range n,
          ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff X i))^[k + 1] v ∈
          (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M)) →
      x = y := by
    intro i v x y hx hy
    apply sec7e2_smul_regular_of_projective (sec7e2_regular_logq_mul_ratT F i)
    apply sub_eq_zero.mp
    apply sec7e2_h_hausdorff (R := R)
    intro m
    cases m with
    | zero =>
      exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n =>
      have hsub := ((hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M)).sub_mem (hx n) (hy n)
      simpa only [sub_sub_sub_cancel_right] using hsub
  have hadd : ∀ i v w, Pfun i (v + w) = Pfun i v + Pfun i w := by
    intro i v w
    refine huniq i (v + w) (Pfun i (v + w)) (Pfun i v + Pfun i w) (fun n ↦ hPfun i n (v + w))
      fun n ↦ ?_
    have hsum_add : ∑ k ∈ Finset.range n,
        ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
          (⇑(scalingDiff X i))^[k + 1] (v + w) =
      (∑ k ∈ Finset.range n,
        ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
          (⇑(scalingDiff X i))^[k + 1] v) +
      (∑ k ∈ Finset.range n,
        ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
          (⇑(scalingDiff X i))^[k + 1] w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iterate_map_add (scalingDiff X i) (k + 1) v w, smul_add]
    rw [smul_add, hsum_add]
    have hmem := ((hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M)).add_mem
      (hPfun i n v) (hPfun i n w)
    have heq : ((logq R * ratT F i) • Pfun i v + (logq R * ratT F i) • Pfun i w) -
        ((∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff X i))^[k + 1] v) +
          ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff X i))^[k + 1] w) =
        ((logq R * ratT F i) • Pfun i v -
          ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff X i))^[k + 1] v) +
        ((logq R * ratT F i) • Pfun i w -
          ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff X i))^[k + 1] w) := by abel
    rw [heq]
    exact hmem
  let P : Fin d → X.M →+ X.M := fun i ↦ AddMonoidHom.mk' (Pfun i) (hadd i)
  refine ⟨P, fun i n v ↦ hPfun i n v, fun P' hP' ↦ ?_⟩
  ext i v
  exact huniq i v (P' i v) (P i v) (fun n ↦ hP' i n v) (fun n ↦ hPfun i n v)

/-- Paper: Complete Lemma A.7.4.5, p. 583, display (A.7.4.5). The operators `∂ᵢ^M = log Gᵢ/(sTᵢ)`. -/
def logConn {F : ZFrame d R} (X : TwObj (ratDatum F)) : Fin d → X.M →+ X.M :=
  (exists_logConn X).exists.choose

/-- Paper: Complete Lemma A.7.4.5, p. 583, display (A.7.4.5). Characterizing lemma: `sTᵢ∂ᵢ^M` agrees with the
`n`th partial sum of `log Gᵢ` modulo `h^{n+1}M`. -/
theorem logConn_spec {F : ZFrame d R} (X : TwObj (ratDatum F)) (i : Fin d) (n : ℕ) (v : X.M) :
    (logq R * ratT F i) • logConn X i v - ∑ k ∈ Finset.range n,
        ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) • (⇑(scalingDiff X i))^[k + 1] v ∈
      (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M) :=
  (exists_logConn X).exists.choose_spec i n v

section Sec7e2LogConnHelpers

private def sec7e2_qToBQ (R : Type) [CommRing R] : ℚ →+* BQ(R) :=
  (Masullo.ADII.Scholze.constIncl (RQ R)).comp
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := ℚ)).toRingHom

private theorem sec7e2_qToBQ_natCast_inv (R : Type) [CommRing R] (k : ℕ) :
    sec7e2_qToBQ R (((k + 1 : ℕ) : ℚ)⁻¹) = Ring.inverse (((k + 1 : ℕ) : BQ(R))) := by
  have hu : IsUnit (((k + 1 : ℕ) : BQ(R))) := sec7e2_isUnit_natCast_BQ R k
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hmul : (((k + 1 : ℕ) : BQ(R))) * sec7e2_qToBQ R (((k + 1 : ℕ) : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (sec7e2_qToBQ R), ← map_mul, mul_inv_cancel₀ hk, map_one]
  calc
    sec7e2_qToBQ R (((k + 1 : ℕ) : ℚ)⁻¹)
        = 1 * sec7e2_qToBQ R (((k + 1 : ℕ) : ℚ)⁻¹) := (one_mul _).symm
    _ = (Ring.inverse (((k + 1 : ℕ) : BQ(R))) * ((k + 1 : ℕ) : BQ(R))) *
          sec7e2_qToBQ R (((k + 1 : ℕ) : ℚ)⁻¹) := by rw [Ring.inverse_mul_cancel _ hu]
    _ = Ring.inverse (((k + 1 : ℕ) : BQ(R))) *
          (((k + 1 : ℕ) : BQ(R)) * sec7e2_qToBQ R (((k + 1 : ℕ) : ℚ)⁻¹)) := mul_assoc _ _ _
    _ = Ring.inverse (((k + 1 : ℕ) : BQ(R))) := by rw [hmul, mul_one]

private def sec7e2_unitLogConn {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (i : Fin d) :
    BQ(R) →+ BQ(R) :=
  logConn (TwObj.unit (ratDatum F)) i

private def sec7e2_unitScalingDiff {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (i : Fin d) :
    BQ(R) →+ BQ(R) :=
  scalingDiff (TwObj.unit (ratDatum F)) i

private theorem sec7e2_unitLogConn_spec {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i : Fin d) (n : ℕ) (b : BQ(R)) :
    (logq R * ratT F i) * sec7e2_unitLogConn F i b - ∑ k ∈ Finset.range n,
        ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
          (⇑(sec7e2_unitScalingDiff F i))^[k + 1] b ∈
      (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) BQ(R)) :=
  logConn_spec (TwObj.unit (ratDatum F)) i n b

private theorem sec7e2_addMonoidHom_qToBQ {R M : Type} [CommRing R] [AddCommGroup M]
    [Module BQ(R) M] (f : M →+ M) (q : ℚ) (v : M) :
    f (sec7e2_qToBQ R q • v) = sec7e2_qToBQ R q • f v := by
  have hden_pos : 0 < q.den := q.pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hden_pos)
  have hmul : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  have hden_eq : sec7e2_qToBQ R (q.den : ℚ) = ((q.den : ℕ) : BQ(R)) := map_natCast _ _
  have hnum_eq : sec7e2_qToBQ R (q.num : ℚ) = ((q.num : ℤ) : BQ(R)) := map_intCast _ _
  have h1 : ((q.den : ℕ) : BQ(R)) • f (sec7e2_qToBQ R q • v) =
      ((q.den : ℕ) : BQ(R)) • (sec7e2_qToBQ R q • f v) := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul BQ(R), ← mul_smul,
      ← mul_smul, ← hden_eq, ← map_mul, hmul, hnum_eq, Int.cast_smul_eq_zsmul, map_zsmul,
      ← Int.cast_smul_eq_zsmul BQ(R)]
  have hu : IsUnit ((q.den : ℕ) : BQ(R)) := by rw [hk]; exact sec7e2_isUnit_natCast_BQ R k
  let u : BQ(R)ˣ := hu.unit
  have hus : (u : BQ(R)) = ((q.den : ℕ) : BQ(R)) := hu.unit_spec
  rw [← hus] at h1
  have hinv := congrArg (fun x ↦ ((u⁻¹ : BQ(R)ˣ) : BQ(R)) • x) h1
  rw [← mul_smul, ← mul_smul, Units.inv_mul, one_smul, one_smul] at hinv
  exact hinv

private theorem sec7e2_poly_zero_of_nat_eval {M : Type} [AddCommGroup M] [Module ℚ M] :
    ∀ (n : ℕ) (d : Fin (n + 1) → M),
      (∀ r : ℕ, ∑ j : Fin (n + 1), ((r : ℚ) ^ (j : ℕ)) • d j = 0) →
      ∀ j : Fin (n + 1), d j = 0
  | 0, d, h, j => by
    rw [Fin.eq_zero j]
    have h0 := h 0
    rw [Fin.sum_univ_one] at h0
    simpa only [Fin.val_zero, pow_zero, one_smul] using h0
  | n + 1, d, h, j => by
    have hd0 : d 0 = 0 := by
      have h0 := h 0
      rw [Fin.sum_univ_succ] at h0
      have htail : ∑ i : Fin (n + 1), ((0 : ℚ) ^ (i.succ : ℕ)) • d i.succ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Fin.val_succ, zero_pow (Nat.succ_ne_zero _), zero_smul]
      rw [Nat.cast_zero, htail, add_zero] at h0
      simpa only [Fin.val_zero, pow_zero, one_smul] using h0
    have hshift : ∀ r : ℕ, ∑ i : Fin (n + 1), (((r : ℚ) + 1) ^ (i : ℕ)) • d i.succ = 0 := by
      intro r
      have hr := h (r + 1)
      rw [Fin.sum_univ_succ, hd0, smul_zero, zero_add] at hr
      have hpull : (((r + 1 : ℕ) : ℚ)) •
          ∑ i : Fin (n + 1), ((((r + 1 : ℕ) : ℚ)) ^ (i : ℕ)) • d i.succ = 0 := by
        rw [Finset.smul_sum]
        convert hr using 2 with i _
        rw [Fin.val_succ, pow_succ', mul_smul]
      have hne : (((r + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have hres := (smul_eq_zero.mp hpull).resolve_left hne
      simpa only [Nat.cast_add, Nat.cast_one] using hres
    let e : Fin (n + 1) → M := fun m ↦
      ∑ i : Fin (n + 1), (if (m : ℕ) ≤ (i : ℕ) then ((i : ℕ).choose (m : ℕ) : ℚ) else 0) • d i.succ
    have he : ∀ r : ℕ, ∑ m : Fin (n + 1), ((r : ℚ) ^ (m : ℕ)) • e m = 0 := by
      intro r
      calc
        ∑ m : Fin (n + 1), ((r : ℚ) ^ (m : ℕ)) • e m
            = ∑ m : Fin (n + 1), ∑ i : Fin (n + 1),
                (((r : ℚ) ^ (m : ℕ)) * (if (m : ℕ) ≤ (i : ℕ) then ((i : ℕ).choose (m : ℕ) : ℚ) else 0)) •
                  d i.succ := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_smul]
        _ = ∑ i : Fin (n + 1), ∑ m : Fin (n + 1),
              (((r : ℚ) ^ (m : ℕ)) * (if (m : ℕ) ≤ (i : ℕ) then ((i : ℕ).choose (m : ℕ) : ℚ) else 0)) •
                d i.succ := Finset.sum_comm
        _ = ∑ i : Fin (n + 1), (((r : ℚ) + 1) ^ (i : ℕ)) • d i.succ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_smul, add_pow]
              congr 1
              rw [Fin.sum_univ_eq_sum_range (fun m ↦ (r : ℚ) ^ m *
                (if m ≤ (i : ℕ) then ((i : ℕ).choose m : ℚ) else 0)) (n + 1)]
              symm
              calc
                ∑ m ∈ Finset.range ((i : ℕ) + 1), (r : ℚ) ^ m * 1 ^ ((i : ℕ) - m) * ((i : ℕ).choose m : ℚ)
                    = ∑ m ∈ Finset.range ((i : ℕ) + 1), (r : ℚ) ^ m *
                        (if m ≤ (i : ℕ) then ((i : ℕ).choose m : ℚ) else 0) := by
                      refine Finset.sum_congr rfl fun m hm ↦ ?_
                      have hle : m ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), one_pow, mul_one]
                _ = ∑ m ∈ Finset.range (n + 1), (r : ℚ) ^ m *
                        (if m ≤ (i : ℕ) then ((i : ℕ).choose m : ℚ) else 0) := by
                      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun m _ hnot ↦ ?_
                      have hgt : ¬ m ≤ (i : ℕ) := fun hle ↦
                        hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
                      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), mul_zero]
        _ = 0 := hshift r
    have he0 : ∀ m : Fin (n + 1), e m = 0 := sec7e2_poly_zero_of_nat_eval n e he
    have hds : ∀ k : ℕ, ∀ i : Fin (n + 1), n - (i : ℕ) ≤ k → d i.succ = 0 := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hin : (i : ℕ) = n := by omega
        have hem := he0 i
        dsimp only [e] at hem
        rw [Finset.sum_eq_single i] at hem
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.choose_self, Nat.cast_one,
            one_smul] at hem
          exact hem
        · intro m _ hmi
          have hnot : ¬ (i : ℕ) ≤ (m : ℕ) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_smul]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      | succ k ih =>
        intro i hi
        have hem := he0 i
        dsimp only [e] at hem
        rw [Finset.sum_eq_single i] at hem
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.choose_self, Nat.cast_one,
            one_smul] at hem
          exact hem
        · intro m _ hmi
          by_cases hle : (i : ℕ) ≤ (m : ℕ)
          · have hlt : (i : ℕ) < (m : ℕ) := Nat.lt_of_le_of_ne hle (fun h ↦ hmi (Fin.ext h.symm))
            rw [ih m (by omega), smul_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle), zero_smul]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
    refine Fin.cases hd0 (fun i ↦ hds n i (Nat.sub_le n i)) j

private def sec7e2_fallPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * sec7e2_fallPoly k *
      (Polynomial.X - Polynomial.C (k : ℚ))

private theorem sec7e2_fallPoly_eval (k r : ℕ) :
    (sec7e2_fallPoly k).eval (r : ℚ) = (r.choose k : ℚ) := by
  induction k with
  | zero => simp only [sec7e2_fallPoly, Polynomial.eval_one, Nat.choose_zero_right, Nat.cast_one]
  | succ k ih =>
    simp only [sec7e2_fallPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, ih]
    by_cases hkr : k ≤ r
    · have hch : r.choose (k + 1) * (k + 1) = r.choose k * (r - k) := by
        simpa only [mul_comm] using Nat.choose_succ_right_eq r k
      have hchQ : (r.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          (r.choose k : ℚ) * ((r : ℚ) - (k : ℚ)) := by
        have := congrArg (Nat.cast (R := ℚ)) hch
        simpa only [Nat.cast_mul, Nat.cast_sub hkr] using this
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [mul_assoc, ← hchQ, mul_comm ((r.choose (k + 1) : ℚ)), ← mul_assoc,
        inv_mul_cancel₀ hne, one_mul]
    · have hlt : r < k := Nat.lt_of_not_le hkr
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt),
        Nat.cast_zero, mul_zero, zero_mul]

private theorem sec7e2_fallPoly_natDegree (k : ℕ) : (sec7e2_fallPoly k).natDegree ≤ k := by
  induction k with
  | zero => simp only [sec7e2_fallPoly, Polynomial.natDegree_one, le_refl]
  | succ k ih =>
    have h1 : (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * sec7e2_fallPoly k).natDegree ≤ k :=
      le_trans Polynomial.natDegree_mul_le (by simp only [Polynomial.natDegree_C, zero_add]; exact ih)
    have h2 : (Polynomial.X - Polynomial.C (k : ℚ)).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_X_sub_C]
    exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1 h2)

private theorem sec7e2_fallPoly_coeff_zero (k : ℕ) :
    (sec7e2_fallPoly k).coeff 0 = if k = 0 then 1 else 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, show (0 : ℚ) = ((0 : ℕ) : ℚ) from rfl,
    sec7e2_fallPoly_eval]
  cases k with
  | zero => simp only [Nat.choose_zero_right, Nat.cast_one, ↓reduceIte]
  | succ k => simp only [Nat.choose_zero_succ, Nat.cast_zero, Nat.succ_ne_zero, ↓reduceIte]

private theorem sec7e2_fallPoly_coeff_one (k : ℕ) :
    (sec7e2_fallPoly (k + 1)).coeff 1 = (-1 : ℚ) ^ k * (((k + 1 : ℕ) : ℚ)⁻¹) := by
  induction k with
  | zero =>
    simp only [sec7e2_fallPoly, Nat.cast_zero, map_zero, sub_zero, mul_one, zero_add,
      Nat.cast_one, inv_one, map_one, one_mul, Polynomial.coeff_X_one, pow_zero]
  | succ k ih =>
    change (Polynomial.C (((k + 2 : ℕ) : ℚ)⁻¹) * sec7e2_fallPoly (k + 1) *
      (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℚ))).coeff 1 = _
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_sub, Polynomial.coeff_sub,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, sec7e2_fallPoly_coeff_zero (k + 1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_sub, ih]
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, pow_succ]
    ring

private theorem sec7e2_iterate_add_id {M : Type} [AddCommGroup M] (V : M →+ M) (r : ℕ) (v : M) :
    (⇑(AddMonoidHom.id M + V))^[r] v = ∑ k ∈ Finset.range (r + 1), (r.choose k) • (⇑V)^[k] v := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero_apply, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, one_smul]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    change (∑ k ∈ Finset.range (r + 1), r.choose k • (⇑V)^[k] v) +
      V (∑ k ∈ Finset.range (r + 1), r.choose k • (⇑V)^[k] v) = _
    rw [map_sum]
    have hV : ∑ k ∈ Finset.range (r + 1), V (r.choose k • (⇑V)^[k] v) =
        ∑ k ∈ Finset.range (r + 1), r.choose k • (⇑V)^[k + 1] v := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_nsmul, Function.iterate_succ_apply']
    rw [hV, Finset.sum_range_succ' (fun k ↦ (r + 1).choose k • (⇑V)^[k] v) (r + 1),
      Nat.choose_zero_right, Function.iterate_zero_apply,
      Finset.sum_range_succ' (fun k ↦ r.choose k • (⇑V)^[k] v) r,
      Nat.choose_zero_right, Function.iterate_zero_apply,
      Finset.sum_range_succ (fun k ↦ r.choose k • (⇑V)^[k + 1] v) r,
      Nat.choose_self]
    have hsplit : ∑ k ∈ Finset.range (r + 1), (r + 1).choose (k + 1) • (⇑V)^[k + 1] v =
        (∑ k ∈ Finset.range r, (r + 1).choose (k + 1) • (⇑V)^[k + 1] v) +
        (r + 1).choose (r + 1) • (⇑V)^[r + 1] v := Finset.sum_range_succ _ r
    rw [hsplit, Nat.choose_self]
    have hmid : ∑ k ∈ Finset.range r, (r + 1).choose (k + 1) • (⇑V)^[k + 1] v =
        (∑ k ∈ Finset.range r, r.choose (k + 1) • (⇑V)^[k + 1] v) +
        (∑ k ∈ Finset.range r, r.choose k • (⇑V)^[k + 1] v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, add_smul, add_comm]
    rw [hmid]
    abel

private theorem sec7e2_dilation_semilinear {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    (X : TwObj (ratDatum F)) (i : Fin d) (b : BQ(R)) (v : X.M) :
    X.dilation i (b • v) = ratShift F i b • X.dilation i v := by
  change b • v + (ratDatum F).c i • X.conn.D i (b • v) =
    (ratDatum F).γ i b • (v + (ratDatum F).c i • X.conn.D i v)
  rw [X.conn.leibniz, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul,
    mul_comm ((ratDatum F).c i) ((ratDatum F).γ i b)]
  have hd : (ratDatum F).γ i b • v = b • v + ((ratDatum F).c i * (ratDatum F).δ i b) • v := by
    rw [(ratDatum F).diff i b, add_smul]
  rw [hd]
  abel

private theorem sec7e2_ratShift_eq_add_scalingDiff {d : ℕ} {R : Type} [CommRing R]
    (F : ZFrame d R) (i : Fin d) (b : BQ(R)) :
    ratShift F i b = (AddMonoidHom.id BQ(R) + sec7e2_unitScalingDiff F i) b := by
  change ratShift F i b = b + (ratDatum F).c i * (ratDatum F).δ i b
  exact (ratDatum F).diff i b

private theorem sec7e2_scalingDiff_iterate_mem {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    (X : TwObj (ratDatum F)) (i : Fin d) (k : ℕ) (v : X.M) :
    (⇑(scalingDiff X i))^[k] v ∈ (hIdeal(BQ(R)) ^ k) • (⊤ : Submodule BQ(R) X.M) := by
  induction k generalizing v with
  | zero =>
    exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨v, by rw [pow_zero, one_smul]; rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨w, hw⟩ := (sec7e2_mem_hPow_smul_iff k _).mp (ih v)
    rw [hw, ← map_pow, sec7e2_scalingDiff_smul_S, map_pow]
    change algebraMap S BQ(R) h ^ k • ((algebraMap S BQ(R) h * ratT F i) • X.conn.D i w) ∈ _
    rw [sec7e2_mem_hPow_smul_iff]
    refine ⟨ratT F i • X.conn.D i w, ?_⟩
    rw [← mul_smul, ← mul_smul, pow_succ]
    congr 1
    ring

private theorem sec7e2_logConn_leibniz_unit {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    (X : TwObj (ratDatum F)) (i : Fin d) (b : BQ(R)) (v : X.M) :
    logConn X i (b • v) =
      sec7e2_unitLogConn F i b • v + b • logConn X i v := by
  have : Module.Finite BQ(R) X.M := X.finite
  have : Module.Projective BQ(R) X.M := X.projective
  let U := TwObj.unit (ratDatum F)
  have : Module.Finite BQ(R) U.M := U.finite
  have : Module.Projective BQ(R) U.M := U.projective
  let V : X.M →+ X.M := scalingDiff X i
  let W : BQ(R) →+ BQ(R) := sec7e2_unitScalingDiff F i
  apply sec7e2_smul_regular_of_projective (sec7e2_regular_logq_mul_ratT F i)
  apply sub_eq_zero.mp
  apply sec7e2_h_hausdorff (R := R)
  intro m
  cases m with
  | zero =>
    exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
  | succ n =>
    let N : Submodule BQ(R) X.M := (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M)
    let Q := X.M ⧸ N
    let mk : X.M →ₗ[BQ(R)] Q := N.mkQ
    let : Module ℚ Q := Module.compHom Q (sec7e2_qToBQ R)
    have hmk_eq_zero : ∀ x : X.M, mk x = 0 ↔ x ∈ N := fun x ↦ Submodule.Quotient.mk_eq_zero N
    have hq_smul : ∀ (q : ℚ) (x : X.M), q • mk x = mk (sec7e2_qToBQ R q • x) := fun q x ↦ by
      change sec7e2_qToBQ R q • mk x = mk (sec7e2_qToBQ R q • x)
      exact (mk.map_smul (sec7e2_qToBQ R q) x).symm
    have hG_iter : ∀ r : ℕ, (⇑(X.dilation i))^[r] (b • v) =
        ((⇑(ratShift F i))^[r] b) • (⇑(X.dilation i))^[r] v := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, sec7e2_dilation_semilinear]
    have hV_trunc : ∀ (r : ℕ) (x : X.M),
        mk ((⇑(X.dilation i))^[r] x) =
          ∑ k ∈ Finset.range (n + 1), (r.choose k : ℚ) • mk ((⇑V)^[k] x) := by
      intro r x
      have hbin : (⇑(X.dilation i))^[r] x = ∑ k ∈ Finset.range (r + 1), r.choose k • (⇑V)^[k] x :=
        sec7e2_iterate_add_id V r x
      rw [hbin, map_sum]
      have hterm : ∀ k, mk (r.choose k • (⇑V)^[k] x) = (r.choose k : ℚ) • mk ((⇑V)^[k] x) := by
        intro k
        rw [hq_smul, map_natCast, Nat.cast_smul_eq_nsmul]
      simp_rw [hterm]
      by_cases hle : r ≤ n
      · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k hk hnot ↦ ?_
        have hgt : r < k := by
          have := Finset.mem_range.mp hk
          have hnot' : ¬ k < r + 1 := fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
          omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]
      · symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_not_le hle)))
          fun k hk hnot ↦ ?_
        have hge : n + 1 ≤ k := by
          have := Finset.mem_range.mp hk
          have hnot' : ¬ k < n + 1 := fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
          omega
        have hmem : (⇑V)^[k] x ∈ N :=
          Submodule.smul_mono_left (Ideal.pow_le_pow_right hge) (sec7e2_scalingDiff_iterate_mem X i k x)
        rw [(hmk_eq_zero _).mpr hmem, smul_zero]
    have hW_trunc : ∀ (r : ℕ) (x : X.M),
        mk (((⇑(ratShift F i))^[r] b) • x) =
          ∑ a ∈ Finset.range (n + 1), (r.choose a : ℚ) • mk (((⇑W)^[a] b) • x) := by
      intro r x
      have hshift_eq : (⇑(ratShift F i))^[r] b =
          ∑ a ∈ Finset.range (r + 1), r.choose a • (⇑W)^[a] b := by
        have hf : (ratShift F i : BQ(R) → BQ(R)) = ⇑(AddMonoidHom.id BQ(R) + W) :=
          funext (sec7e2_ratShift_eq_add_scalingDiff F i)
        rw [hf]
        exact sec7e2_iterate_add_id W r b
      rw [hshift_eq, Finset.sum_smul, map_sum]
      have hterm : ∀ a, mk ((r.choose a • (⇑W)^[a] b) • x) =
          (r.choose a : ℚ) • mk (((⇑W)^[a] b) • x) := by
        intro a
        rw [hq_smul, map_natCast, Nat.cast_smul_eq_nsmul, smul_assoc]
      simp_rw [hterm]
      by_cases hle : r ≤ n
      · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun a ha hnot ↦ ?_
        have hgt : r < a := by
          have hnot' : ¬ a < r + 1 := fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
          omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]
      · symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_not_le hle)))
          fun a ha hnot ↦ ?_
        have hge : n + 1 ≤ a := by
          have hnot' : ¬ a < n + 1 := fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
          omega
        have hWa : (⇑W)^[a] b ∈ (hIdeal(BQ(R)) ^ a) • (⊤ : Submodule BQ(R) BQ(R)) :=
          sec7e2_scalingDiff_iterate_mem U i a b
        obtain ⟨z, hz⟩ := (sec7e2_mem_hPow_smul_iff (M := BQ(R)) a ((⇑W)^[a] b)).mp hWa
        have hmem : ((⇑W)^[a] b) • x ∈ N := by
          have hmem' : ((⇑W)^[a] b) • x ∈ (hIdeal(BQ(R)) ^ a) • (⊤ : Submodule BQ(R) X.M) := by
            rw [sec7e2_mem_hPow_smul_iff]
            exact ⟨z • x, by rw [hz, smul_eq_mul, mul_smul]⟩
          exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hge) hmem'
        rw [(hmk_eq_zero _).mpr hmem, smul_zero]
    let dCoeff : Fin (2 * n + 1 + 1) → Q := fun j ↦
      (∑ k ∈ Finset.range (n + 1), (sec7e2_fallPoly k).coeff (j : ℕ) • mk ((⇑V)^[k] (b • v))) -
      ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
        (sec7e2_fallPoly a * sec7e2_fallPoly c).coeff (j : ℕ) • mk (((⇑W)^[a] b) • (⇑V)^[c] v)
    have hd_eval : ∀ r : ℕ, ∑ j : Fin (2 * n + 1 + 1), ((r : ℚ) ^ (j : ℕ)) • dCoeff j = 0 := by
      intro r
      have hpoly_eval : ∀ (p : Polynomial ℚ), p.natDegree ≤ 2 * n + 1 →
          p.eval (r : ℚ) = ∑ j : Fin (2 * n + 1 + 1), (r : ℚ) ^ (j : ℕ) * p.coeff (j : ℕ) := by
        intro p hp
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),
          ← Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j * (r : ℚ) ^ j) (2 * n + 1 + 1)]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hLHS : ∑ j : Fin (2 * n + 1 + 1), ((r : ℚ) ^ (j : ℕ)) •
          (∑ k ∈ Finset.range (n + 1), (sec7e2_fallPoly k).coeff (j : ℕ) • mk ((⇑V)^[k] (b • v))) =
          mk ((⇑(X.dilation i))^[r] (b • v)) := by
        calc
          _ = ∑ k ∈ Finset.range (n + 1), ∑ j : Fin (2 * n + 1 + 1),
                (((r : ℚ) ^ (j : ℕ)) * (sec7e2_fallPoly k).coeff (j : ℕ)) • mk ((⇑V)^[k] (b • v)) := by
              simp_rw [Finset.smul_sum, ← mul_smul]
              exact Finset.sum_comm
          _ = ∑ k ∈ Finset.range (n + 1), (r.choose k : ℚ) • mk ((⇑V)^[k] (b • v)) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [← Finset.sum_smul, ← hpoly_eval (sec7e2_fallPoly k)
                (le_trans (sec7e2_fallPoly_natDegree k) (by omega)), sec7e2_fallPoly_eval]
          _ = mk ((⇑(X.dilation i))^[r] (b • v)) := (hV_trunc r (b • v)).symm
      have hRHS : ∑ j : Fin (2 * n + 1 + 1), ((r : ℚ) ^ (j : ℕ)) •
          (∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
            (sec7e2_fallPoly a * sec7e2_fallPoly c).coeff (j : ℕ) • mk (((⇑W)^[a] b) • (⇑V)^[c] v)) =
          mk ((⇑(X.dilation i))^[r] (b • v)) := by
        calc
          _ = ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
                ∑ j : Fin (2 * n + 1 + 1),
                  (((r : ℚ) ^ (j : ℕ)) * (sec7e2_fallPoly a * sec7e2_fallPoly c).coeff (j : ℕ)) •
                    mk (((⇑W)^[a] b) • (⇑V)^[c] v) := by
              simp_rw [Finset.smul_sum, ← mul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
                ((r.choose a : ℚ) * (r.choose c : ℚ)) • mk (((⇑W)^[a] b) • (⇑V)^[c] v) := by
              refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun c hc ↦ ?_
              have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              have hcn : c ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
              have hdeg : (sec7e2_fallPoly a * sec7e2_fallPoly c).natDegree ≤ 2 * n + 1 :=
                le_trans Polynomial.natDegree_mul_le
                  (by have := sec7e2_fallPoly_natDegree a; have := sec7e2_fallPoly_natDegree c; omega)
              rw [← Finset.sum_smul, ← hpoly_eval _ hdeg, Polynomial.eval_mul,
                sec7e2_fallPoly_eval, sec7e2_fallPoly_eval]
          _ = ∑ c ∈ Finset.range (n + 1), (r.choose c : ℚ) •
                mk (((⇑(ratShift F i))^[r] b) • (⇑V)^[c] v) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [hW_trunc r ((⇑V)^[c] v), Finset.smul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← mul_smul, mul_comm]
          _ = mk (((⇑(ratShift F i))^[r] b) • (⇑(X.dilation i))^[r] v) := by
              have hGbin : (⇑(X.dilation i))^[r] v =
                  ∑ c ∈ Finset.range (r + 1), r.choose c • (⇑V)^[c] v :=
                sec7e2_iterate_add_id V r v
              rw [hGbin, Finset.smul_sum, map_sum]
              have hterm : ∀ c, mk (((⇑(ratShift F i))^[r] b) • (r.choose c • (⇑V)^[c] v)) =
                  (r.choose c : ℚ) • mk (((⇑(ratShift F i))^[r] b) • (⇑V)^[c] v) := by
                intro c
                rw [hq_smul, map_natCast, Nat.cast_smul_eq_nsmul, smul_comm]
              simp_rw [hterm]
              by_cases hle : r ≤ n
              · symm
                refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun c hc hnot ↦ ?_
                have hgt : r < c := by
                  have hnot' : ¬ c < r + 1 := fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
                  omega
                rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]
              · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_not_le hle)))
                  fun c hc hnot ↦ ?_
                have hge : n + 1 ≤ c := by
                  have hnot' : ¬ c < n + 1 := fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
                  omega
                have hmem : ((⇑(ratShift F i))^[r] b) • (⇑V)^[c] v ∈ N :=
                  N.smul_mem _ (Submodule.smul_mono_left (Ideal.pow_le_pow_right hge)
                    (sec7e2_scalingDiff_iterate_mem X i c v))
                rw [(hmk_eq_zero _).mpr hmem, smul_zero]
          _ = mk ((⇑(X.dilation i))^[r] (b • v)) := by rw [hG_iter r]
      simp only [dCoeff, smul_sub, Finset.sum_sub_distrib, hLHS, hRHS, sub_self]
    have hd1 : dCoeff ⟨1, by omega⟩ = 0 := sec7e2_poly_zero_of_nat_eval (2 * n + 1) dCoeff hd_eval ⟨1, by omega⟩
    have hcoeff1_eq : ∀ k, sec7e2_qToBQ R ((sec7e2_fallPoly (k + 1)).coeff 1) =
        (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) := fun k ↦ by
      rw [sec7e2_fallPoly_coeff_one, map_mul, map_pow, map_neg, map_one, sec7e2_qToBQ_natCast_inv]
    have hL1 : ∑ k ∈ Finset.range (n + 1), (sec7e2_fallPoly k).coeff 1 • mk ((⇑V)^[k] (b • v)) =
        mk ((logq R * ratT F i) • logConn X i (b • v)) := by
      rw [Finset.sum_range_succ', sec7e2_fallPoly, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ by omega), zero_smul, add_zero]
      have hsp := (hmk_eq_zero _).mpr (logConn_spec X i n (b • v))
      rw [map_sub, sub_eq_zero] at hsp
      rw [hsp, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hq_smul, hcoeff1_eq k]
    have hR1 : ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          (sec7e2_fallPoly a * sec7e2_fallPoly c).coeff 1 • mk (((⇑W)^[a] b) • (⇑V)^[c] v) =
        mk ((logq R * ratT F i) • (sec7e2_unitLogConn F i b • v + b • logConn X i v)) := by
      have hmul1 : ∀ a c, (sec7e2_fallPoly a * sec7e2_fallPoly c).coeff 1 =
          (sec7e2_fallPoly a).coeff 0 * (sec7e2_fallPoly c).coeff 1 +
          (sec7e2_fallPoly a).coeff 1 * (sec7e2_fallPoly c).coeff 0 := fun a c ↦ by
        rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
          Finset.sum_pair (by decide)]
      simp_rw [hmul1, add_smul, Finset.sum_add_distrib]
      have hR1a : ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
            ((sec7e2_fallPoly a).coeff 0 * (sec7e2_fallPoly c).coeff 1) •
              mk (((⇑W)^[a] b) • (⇑V)^[c] v) =
          mk (b • ((logq R * ratT F i) • logConn X i v)) := by
        rw [Finset.sum_eq_single 0]
        · simp only [sec7e2_fallPoly_coeff_zero 0, ↓reduceIte, one_mul, Function.iterate_zero_apply]
          rw [Finset.sum_range_succ', sec7e2_fallPoly, Polynomial.coeff_one,
            ite_eq_right_iff.mpr (fun h ↦ by omega), zero_smul, add_zero]
          have hsp := (hmk_eq_zero _).mpr (N.smul_mem b (logConn_spec X i n v))
          rw [smul_sub, map_sub, sub_eq_zero] at hsp
          rw [hsp, Finset.smul_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hq_smul, hcoeff1_eq k, smul_comm]
        · intro a _ ha0
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rw [sec7e2_fallPoly_coeff_zero a, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0), zero_mul,
            zero_smul]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
      have hR1b : ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
            ((sec7e2_fallPoly a).coeff 1 * (sec7e2_fallPoly c).coeff 0) •
              mk (((⇑W)^[a] b) • (⇑V)^[c] v) =
          mk (((logq R * ratT F i) * sec7e2_unitLogConn F i b) • v) := by
        rw [Finset.sum_comm, Finset.sum_eq_single 0]
        · simp only [sec7e2_fallPoly_coeff_zero 0, ↓reduceIte, mul_one, Function.iterate_zero_apply]
          rw [Finset.sum_range_succ', sec7e2_fallPoly, Polynomial.coeff_one,
            ite_eq_right_iff.mpr (fun h ↦ by omega), zero_smul, add_zero]
          have hUsp := sec7e2_unitLogConn_spec F i n b
          obtain ⟨z, hz⟩ := (sec7e2_mem_hPow_smul_iff (n + 1) _).mp hUsp
          have hmem : (((logq R * ratT F i) * sec7e2_unitLogConn F i b) -
              ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
                (⇑W)^[k + 1] b) • v ∈ N := by
            rw [sec7e2_mem_hPow_smul_iff]
            exact ⟨z • v, by rw [hz, smul_eq_mul, mul_smul]⟩
          have hsp := (hmk_eq_zero _).mpr hmem
          rw [sub_smul, map_sub, sub_eq_zero] at hsp
          rw [hsp, Finset.sum_smul, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hq_smul, hcoeff1_eq k, ← mul_smul]
        · intro c _ hc0
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [sec7e2_fallPoly_coeff_zero c, ite_eq_right_iff.mpr (fun h ↦ absurd h hc0), mul_zero,
            zero_smul]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
      rw [hR1a, hR1b, ← map_add, smul_add, add_comm, mul_smul, smul_comm b]
    dsimp only [dCoeff] at hd1
    rw [hL1, hR1, ← map_sub, hmk_eq_zero] at hd1
    exact hd1

private theorem sec7e2_ratShift_ratT_ne {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {i j : Fin d} (hij : i ≠ j) : ratShift F i (ratT F j) = ratT F j := by
  have h1 := (ratDatum F).γ_c i j hij
  change ratShift F i (algebraMap S BQ(R) h * ratT F j) = algebraMap S BQ(R) h * ratT F j at h1
  rw [map_mul, (ratShift F i).commutes] at h1
  obtain ⟨e, heh, _⟩ := relBase_powerSeries (RQ R)
  apply e.injective
  have h2 := congrArg e h1
  rw [map_mul, map_mul, heh] at h2
  ext m
  have h3 := congrArg (PowerSeries.coeff (m + 1)) h2
  simpa only [PowerSeries.coeff_succ_X_mul] using h3

private theorem sec7e2_logConn_unit_eq_ratDeriv {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i : Fin d) (b : BQ(R)) :
    sec7e2_unitLogConn F i b = ratDeriv F i b := by
  have hleib : ∀ a c : BQ(R),
      sec7e2_unitLogConn F i (a * c) =
        a * sec7e2_unitLogConn F i c + c * sec7e2_unitLogConn F i a := by
    intro a c
    have h := sec7e2_logConn_leibniz_unit (TwObj.unit (ratDatum F)) i a c
    change sec7e2_unitLogConn F i (a * c) =
      sec7e2_unitLogConn F i a * c + a * sec7e2_unitLogConn F i c at h
    rw [h, mul_comm (sec7e2_unitLogConn F i a) c, add_comm]
  have hS : ∀ (p : S) (a : BQ(R)), sec7e2_unitLogConn F i (algebraMap S BQ(R) p * a) =
      algebraMap S BQ(R) p * sec7e2_unitLogConn F i a := by
    intro p a
    apply sec7e2_regular_logq_mul_ratT F i
    apply sub_eq_zero.mp
    apply sec7e2_h_hausdorff (R := R) (M := BQ(R))
    intro m
    cases m with
    | zero => exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n =>
      have hiter : ∀ k, (⇑(sec7e2_unitScalingDiff F i))^[k] (algebraMap S BQ(R) p * a) =
          algebraMap S BQ(R) p * (⇑(sec7e2_unitScalingDiff F i))^[k] a := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact sec7e2_scalingDiff_smul_S (TwObj.unit (ratDatum F)) i p _
      have h1 := sec7e2_unitLogConn_spec F i n (algebraMap S BQ(R) p * a)
      have h2 := ((hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) BQ(R))).smul_mem
        (algebraMap S BQ(R) p) (sec7e2_unitLogConn_spec F i n a)
      rw [smul_sub, Finset.smul_sum] at h2
      have hsum : ∑ k ∈ Finset.range n, algebraMap S BQ(R) p •
          (((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
            (⇑(sec7e2_unitScalingDiff F i))^[k + 1] a) =
          ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
            (⇑(sec7e2_unitScalingDiff F i))^[k + 1] (algebraMap S BQ(R) p * a) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_eq_mul, hiter (k + 1)]
        ring
      rw [hsum] at h2
      have hsub := ((hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) BQ(R))).sub_mem h1 h2
      have heq : (logq R * ratT F i) • (sec7e2_unitLogConn F i (algebraMap S BQ(R) p * a) -
          algebraMap S BQ(R) p * sec7e2_unitLogConn F i a) =
          ((logq R * ratT F i) * sec7e2_unitLogConn F i (algebraMap S BQ(R) p * a) -
            ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
              (⇑(sec7e2_unitScalingDiff F i))^[k + 1] (algebraMap S BQ(R) p * a)) -
          (algebraMap S BQ(R) p • ((logq R * ratT F i) * sec7e2_unitLogConn F i a) -
            ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
              (⇑(sec7e2_unitScalingDiff F i))^[k + 1] (algebraMap S BQ(R) p * a)) := by
        simp only [smul_eq_mul]; ring
      dsimp only
      rw [← smul_sub, heq]
      exact hsub
  have hone : sec7e2_unitLogConn F i 1 = 0 := by
    have h1 := hleib 1 1
    rw [one_mul, one_mul] at h1
    exact add_eq_left.mp h1.symm
  let D : Derivation S BQ(R) BQ(R) :=
    { toFun := fun a ↦ sec7e2_unitLogConn F i a
      map_add' := map_add (sec7e2_unitLogConn F i)
      map_smul' := fun p a ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]
        exact hS p a
      map_one_eq_zero' := hone
      leibniz' := hleib }
  have hD_eq : D = ratDeriv F i := by
    apply sub_eq_zero.mp
    apply sec7e2_derivation_eq_zero_of_ratT F
    intro j
    rw [sub_apply, ratDeriv_spec F i j]
    change sec7e2_unitLogConn F i (ratT F j) - (if j = i then 1 else 0) = 0
    rw [sub_eq_zero]
    apply sec7e2_regular_logq_mul_ratT F i
    apply sub_eq_zero.mp
    apply sec7e2_h_hausdorff (R := R) (M := BQ(R))
    intro m
    cases m with
    | zero => exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n =>
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hW : ∀ k, (⇑(sec7e2_unitScalingDiff F j))^[k + 1] (ratT F j) =
            algebraMap S BQ(R) h ^ (k + 1) * ratT F j := by
          intro k
          have hW1 : sec7e2_unitScalingDiff F j (ratT F j) = algebraMap S BQ(R) h * ratT F j := by
            change algebraMap S BQ(R) h * ratT F j * ratJackson F j (ratT F j) = _
            rw [ratJackson_spec, ratT, ratShift_spec, F.lift.shift_t j j,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_mul, (ratMap R).commutes]
            have hh : algebraMap S BQ(R) Polynomial.X - 1 = algebraMap S BQ(R) h := by
              rw [← map_one (algebraMap S BQ(R)), ← map_sub]; rfl
            rw [← hh, sub_mul, one_mul]
          induction k with
          | zero => rw [Function.iterate_one, pow_one]; exact hW1
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, ← map_pow]
            have hsm := sec7e2_scalingDiff_smul_S (TwObj.unit (ratDatum F)) j (h ^ (k + 1)) (ratT F j)
            change sec7e2_unitScalingDiff F j (algebraMap S BQ(R) (h ^ (k + 1)) * ratT F j) =
              algebraMap S BQ(R) (h ^ (k + 1)) * sec7e2_unitScalingDiff F j (ratT F j) at hsm
            rw [hsm, map_pow, hW1, pow_succ]
            ring
        have h1 := sec7e2_unitLogConn_spec F j n (ratT F j)
        have h2 := logq_spec R n
        have h2' : (logq R * ratT F j -
            ∑ k ∈ Finset.range n, (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) *
              (algebraMap S BQ(R) h ^ (k + 1) * ratT F j)) ∈
            (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) BQ(R)) := by
          rw [sec7e2_mem_hPow_smul_iff]
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
          obtain ⟨q, hq⟩ := h2
          refine ⟨q * ratT F j, ?_⟩
          have hmul := congrArg (· * ratT F j) hq
          rw [sub_mul, Finset.sum_mul] at hmul
          simpa only [smul_eq_mul, mul_assoc] using hmul
        have hsub := ((hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) BQ(R))).sub_mem h1 h2'
        have hsum_eq : ∑ k ∈ Finset.range n,
            ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
              (⇑(sec7e2_unitScalingDiff F j))^[k + 1] (ratT F j) =
            ∑ k ∈ Finset.range n, (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) *
              (algebraMap S BQ(R) h ^ (k + 1) * ratT F j) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hW k]
        rw [hsum_eq] at hsub
        simpa only [smul_eq_mul, mul_one, sub_sub_sub_cancel_right] using hsub
      · dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji), smul_zero, sub_zero]
        have hW : ∀ k, (⇑(sec7e2_unitScalingDiff F i))^[k + 1] (ratT F j) = 0 := by
          intro k
          have hW1 : sec7e2_unitScalingDiff F i (ratT F j) = 0 := by
            change algebraMap S BQ(R) h * ratT F i * ratJackson F i (ratT F j) = 0
            rw [ratJackson_spec, sec7e2_ratShift_ratT_ne F (Ne.symm hji), sub_self]
          induction k with
          | zero => rw [Function.iterate_one]; exact hW1
          | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
        have h1 := sec7e2_unitLogConn_spec F i n (ratT F j)
        have hsum0 : ∑ k ∈ Finset.range n,
            ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
              (⇑(sec7e2_unitScalingDiff F i))^[k + 1] (ratT F j) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hW k, mul_zero]
        rw [hsum0, sub_zero] at h1
        exact h1
  exact DFunLike.congr_fun hD_eq b

private theorem sec7e2_scalingDiff_comm {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    (X : TwObj (ratDatum F)) (i j : Fin d) (v : X.M) :
    scalingDiff X i (scalingDiff X j v) = scalingDiff X j (scalingDiff X i v) := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hδ : ∀ a b : Fin d, a ≠ b → (ratDatum F).δ a ((ratDatum F).c b) = 0 := by
      intro a b hab
      apply (ratDatum F).regular a
      have hd := (ratDatum F).diff a ((ratDatum F).c b)
      rw [(ratDatum F).γ_c a b hab] at hd
      simpa only [smul_eq_mul, mul_zero] using add_eq_left.mp hd.symm
    change (ratDatum F).c i • X.conn.D i ((ratDatum F).c j • X.conn.D j v) =
      (ratDatum F).c j • X.conn.D j ((ratDatum F).c i • X.conn.D i v)
    rw [X.conn.leibniz, X.conn.leibniz, (ratDatum F).γ_c i j hij, (ratDatum F).γ_c j i (Ne.symm hij),
      hδ i j hij, hδ j i (Ne.symm hij), zero_smul, zero_smul, add_zero, add_zero,
      ← mul_smul, ← mul_smul, mul_comm ((ratDatum F).c i), X.conn.comm i j v]

private theorem sec7e2_ratShift_logq {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (i : Fin d) :
    ratShift F i (logq R) = logq R := by
  apply sub_eq_zero.mp
  apply sec7e2_h_hausdorff (R := R) (M := BQ(R))
  intro m
  cases m with
  | zero => exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
  | succ n =>
    have hsp := logq_spec R n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsp
    obtain ⟨q, hq⟩ := hsp
    have hq' := congrArg (ratShift F i) hq
    have hfix : ∀ k, ratShift F i ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) *
        algebraMap S BQ(R) h ^ (k + 1)) =
        (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) *
          algebraMap S BQ(R) h ^ (k + 1) := by
      intro k
      have hinv : ratShift F i (Ring.inverse (((k + 1 : ℕ)) : BQ(R))) =
          Ring.inverse (((k + 1 : ℕ)) : BQ(R)) := by
        have hu := sec7e2_isUnit_natCast_BQ R k
        have hm : (((k + 1 : ℕ)) : BQ(R)) * ratShift F i (Ring.inverse (((k + 1 : ℕ)) : BQ(R))) = 1 := by
          have h1 := congrArg (ratShift F i) (Ring.mul_inverse_cancel (((k + 1 : ℕ)) : BQ(R)) hu)
          rw [map_mul, map_natCast, map_one] at h1
          exact h1
        calc
          ratShift F i (Ring.inverse (((k + 1 : ℕ)) : BQ(R)))
              = 1 * _ := (one_mul _).symm
          _ = (Ring.inverse (((k + 1 : ℕ)) : BQ(R)) * ((k + 1 : ℕ) : BQ(R))) * _ := by
                rw [Ring.inverse_mul_cancel _ hu]
          _ = Ring.inverse (((k + 1 : ℕ)) : BQ(R)) * (((k + 1 : ℕ) : BQ(R)) * _) := mul_assoc _ _ _
          _ = Ring.inverse (((k + 1 : ℕ)) : BQ(R)) := by rw [hm, mul_one]
      rw [map_mul, map_mul, map_pow, map_neg, map_one, hinv, map_pow, (ratShift F i).commutes]
    rw [map_sub, map_sum, map_mul, map_pow, (ratShift F i).commutes] at hq'
    simp_rw [hfix] at hq'
    rw [sec7e2_mem_hPow_smul_iff]
    refine ⟨ratShift F i q - q, ?_⟩
    have hsub := congrArg₂ (· - ·) hq' hq
    simpa only [sub_sub_sub_cancel_right, smul_eq_mul, mul_sub] using hsub

private theorem sec7e2_scalingDiff_smul_logq_ratT_ne {d : ℕ} {R : Type} [CommRing R]
    {F : ZFrame d R} (X : TwObj (ratDatum F)) {i j : Fin d} (hij : i ≠ j) (v : X.M) :
    scalingDiff X i ((logq R * ratT F j) • v) = (logq R * ratT F j) • scalingDiff X i v := by
  have hshift : ratShift F i (logq R * ratT F j) = logq R * ratT F j := by
    rw [map_mul, sec7e2_ratShift_logq F i, sec7e2_ratShift_ratT_ne F hij]
  have hδ : (ratDatum F).δ i (logq R * ratT F j) = 0 := by
    apply (ratDatum F).regular i
    have hd := (ratDatum F).diff i (logq R * ratT F j)
    change ratShift F i (logq R * ratT F j) = _ at hd
    rw [hshift] at hd
    simpa only [smul_eq_mul, mul_zero] using add_eq_left.mp hd.symm
  change (ratDatum F).c i • X.conn.D i ((logq R * ratT F j) • v) =
    (logq R * ratT F j) • ((ratDatum F).c i • X.conn.D i v)
  rw [X.conn.leibniz, show (ratDatum F).γ i (logq R * ratT F j) = logq R * ratT F j from hshift,
    hδ, zero_smul, add_zero, smul_comm]

private theorem sec7e2_logConn_scalingDiff_comm {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    (X : TwObj (ratDatum F)) {i j : Fin d} (hij : i ≠ j) (v : X.M) :
    logConn X i (scalingDiff X j v) = scalingDiff X j (logConn X i v) := by
  have : Module.Finite BQ(R) X.M := X.finite
  have : Module.Projective BQ(R) X.M := X.projective
  apply sec7e2_smul_regular_of_projective (sec7e2_regular_logq_mul_ratT F i)
  apply sub_eq_zero.mp
  apply sec7e2_h_hausdorff (R := R)
  intro m
  cases m with
  | zero => exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
  | succ n =>
    have hiter : ∀ k (x : X.M), (⇑(scalingDiff X i))^[k] (scalingDiff X j x) =
        scalingDiff X j ((⇑(scalingDiff X i))^[k] x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          sec7e2_scalingDiff_comm X i j]
    have h1 := logConn_spec X i n (scalingDiff X j v)
    obtain ⟨z, hz⟩ := (sec7e2_mem_hPow_smul_iff (n + 1) _).mp (logConn_spec X i n v)
    have h2 : (logq R * ratT F i) • scalingDiff X j (logConn X i v) -
        ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
          (⇑(scalingDiff X i))^[k + 1] (scalingDiff X j v) ∈
        (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M) := by
      rw [sec7e2_mem_hPow_smul_iff]
      refine ⟨scalingDiff X j z, ?_⟩
      have hmap := congrArg (scalingDiff X j) hz
      rw [map_sub, map_sum, ← map_pow, sec7e2_scalingDiff_smul_S X j, map_pow,
        sec7e2_scalingDiff_smul_logq_ratT_ne X (Ne.symm hij)] at hmap
      rw [← hmap]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoeff : (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) =
          sec7e2_qToBQ R ((-1 : ℚ) ^ k * (((k + 1 : ℕ) : ℚ)⁻¹)) := by
        rw [map_mul, map_pow, map_neg, map_one, sec7e2_qToBQ_natCast_inv]
      rw [hcoeff, sec7e2_addMonoidHom_qToBQ, hiter (k + 1) v]
    have hsub := ((hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M)).sub_mem h1 h2
    simpa only [sub_sub_sub_cancel_right, smul_sub] using hsub

end Sec7e2LogConnHelpers

/-- Paper: Complete Lemma A.7.4.5, p. 583 ("The following continuous operators define a flat ordinary
connection"), with its proof (display (7.4.7), `(log Gᵢ)(am) = (log γᵢ)(a)m + a(log Gᵢ)(m)`, and
`(log γᵢ)/s = Tᵢ∂ᵢ`). The operators `∂ᵢ^M` satisfy the ordinary Leibniz rule for `∂ᵢ = ∂/∂Tᵢ` and
commute. -/
theorem log_connection {F : ZFrame d R} (X : TwObj (ratDatum F)) :
    (∀ i (b : BQ(R)) v, logConn X i (b • v) = ratDeriv F i b • v + b • logConn X i v) ∧
    ∀ i j v, logConn X i (logConn X j v) = logConn X j (logConn X i v) := by
  have hleib : ∀ i (b : BQ(R)) v, logConn X i (b • v) = ratDeriv F i b • v + b • logConn X i v := by
    intro i b v
    rw [sec7e2_logConn_leibniz_unit X i b v, sec7e2_logConn_unit_eq_ratDeriv F i b]
  refine ⟨hleib, fun i j v ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rfl
  · have : Module.Finite BQ(R) X.M := X.finite
    have : Module.Projective BQ(R) X.M := X.projective
    have hder_logq : ratDeriv F i (logq R) = 0 := by
      rw [← sec7e2_logConn_unit_eq_ratDeriv F i (logq R)]
      apply sec7e2_regular_logq_mul_ratT F i
      apply sub_eq_zero.mp
      apply sec7e2_h_hausdorff (R := R) (M := BQ(R))
      intro m
      cases m with
      | zero => exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
      | succ n =>
        have hW : ∀ k, (⇑(sec7e2_unitScalingDiff F i))^[k + 1] (logq R) = 0 := by
          intro k
          have hW1 : sec7e2_unitScalingDiff F i (logq R) = 0 := by
            change algebraMap S BQ(R) h * ratT F i * ratJackson F i (logq R) = 0
            rw [ratJackson_spec, sec7e2_ratShift_logq F i, sub_self]
          induction k with
          | zero => rw [Function.iterate_one]; exact hW1
          | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
        have h1 := sec7e2_unitLogConn_spec F i n (logq R)
        have hsum0 : ∑ k ∈ Finset.range n,
            ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) *
              (⇑(sec7e2_unitScalingDiff F i))^[k + 1] (logq R) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hW k, mul_zero]
        rw [hsum0, sub_zero] at h1
        simpa only [smul_eq_mul, mul_zero, sub_zero] using h1
    have hder_logq_T : ratDeriv F i (logq R * ratT F j) = 0 := by
      rw [(ratDeriv F i).leibniz, hder_logq, ratDeriv_spec F i j,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij)), smul_zero, smul_zero, add_zero]
    have hlog_smul : ∀ w : X.M,
        logConn X i ((logq R * ratT F j) • w) = (logq R * ratT F j) • logConn X i w := fun w ↦ by
      rw [hleib i (logq R * ratT F j) w, hder_logq_T, zero_smul, zero_add]
    have hlog_hpow : ∀ (m : ℕ) (w : X.M),
        logConn X i (algebraMap S BQ(R) h ^ m • w) =
          algebraMap S BQ(R) h ^ m • logConn X i w := fun m w ↦ by
      rw [hleib i (algebraMap S BQ(R) h ^ m) w, ← map_pow, (ratDeriv F i).map_algebraMap,
        zero_smul, zero_add]
    have hiter : ∀ k (w : X.M),
        logConn X i ((⇑(scalingDiff X j))^[k] w) =
          (⇑(scalingDiff X j))^[k] (logConn X i w) := by
      intro k
      induction k with
      | zero => intro w; rfl
      | succ k ih =>
        intro w
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          sec7e2_logConn_scalingDiff_comm X hij, ih]
    apply sec7e2_smul_regular_of_projective (sec7e2_regular_logq_mul_ratT F j)
    apply sub_eq_zero.mp
    apply sec7e2_h_hausdorff (R := R)
    intro m
    cases m with
    | zero => exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n =>
      obtain ⟨z, hz⟩ := (sec7e2_mem_hPow_smul_iff (n + 1) _).mp (logConn_spec X j n v)
      have h1 : (logq R * ratT F j) • logConn X i (logConn X j v) -
          ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff X j))^[k + 1] (logConn X i v) ∈
          (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M) := by
        rw [sec7e2_mem_hPow_smul_iff]
        refine ⟨logConn X i z, ?_⟩
        have hmap := congrArg (logConn X i) hz
        rw [map_sub, map_sum, hlog_smul, hlog_hpow] at hmap
        rw [← hmap]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcoeff : (-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R)) =
            sec7e2_qToBQ R ((-1 : ℚ) ^ k * (((k + 1 : ℕ) : ℚ)⁻¹)) := by
          rw [map_mul, map_pow, map_neg, map_one, sec7e2_qToBQ_natCast_inv]
        rw [hcoeff, sec7e2_addMonoidHom_qToBQ, hiter (k + 1) v]
      have hsub := ((hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) X.M)).sub_mem h1
        (logConn_spec X j n (logConn X i v))
      simpa only [sub_sub_sub_cancel_right, smul_sub] using hsub

/-! ### Proposition 7.4.6: ordinary connections over the rational base -/

/-- Paper: Complete Proposition A.7.4.6, p. 584. A continuous flat ordinary connection on a `B_ℚ`-module relative
to `ℚ⟦h⟧`, through the action of the `S`-linear derivations of `B_ℚ` (see the module docstring). -/
structure OrdConn (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module BQ(R) M] where
  /-- The covariant derivatives `∇_θ`. -/
  nabla : Derivation S BQ(R) BQ(R) → M →+ M
  /-- Additivity in `θ`. -/
  add : ∀ θ θ' v, nabla (θ + θ') v = nabla θ v + nabla θ' v
  /-- `B_ℚ`-linearity in `θ`. -/
  smul : ∀ (b : BQ(R)) θ v, nabla (b • θ) v = b • nabla θ v
  /-- The Leibniz rule. -/
  leibniz : ∀ θ (b : BQ(R)) v, nabla θ (b • v) = θ b • v + b • nabla θ v
  /-- Flatness. -/
  flat : ∀ θ θ' v, nabla ⁅θ, θ'⁆ v = nabla θ (nabla θ' v) - nabla θ' (nabla θ v)

/-- Paper: Complete Proposition A.7.4.6, p. 584. A finite projective `B_ℚ`-module with a continuous flat ordinary
connection. -/
structure OrdObj (R : Type) [CommRing R] where
  /-- The underlying module. -/
  M : ModuleCat.{0} BQ(R)
  /-- It is finite. -/
  finite : Module.Finite BQ(R) M
  /-- It is projective. -/
  projective : Module.Projective BQ(R) M
  /-- The connection. -/
  conn : OrdConn R M

/-- Paper: Complete Proposition A.7.4.6, p. 584. Morphisms: `B_ℚ`-linear maps commuting with every `∇_θ`. -/
@[ext] structure OrdObj.Hom (X Y : OrdObj R) where
  /-- The underlying linear map. -/
  f : X.M →ₗ[BQ(R)] Y.M
  /-- Horizontality. -/
  horizontal : ∀ θ v, f (X.conn.nabla θ v) = Y.conn.nabla θ (f v)

instance instCategoryOrdObjSec7e2 : Category (OrdObj R) where
  Hom := OrdObj.Hom
  id X := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
  comp u w := ⟨w.f ∘ₗ u.f, fun θ v ↦ by
    rw [LinearMap.comp_apply, u.horizontal, w.horizontal, LinearMap.comp_apply]⟩

/-- Paper: Complete Proposition A.7.4.6, p. 584. The coordinate-free connection of Lemma 7.4.5:
`∇_θ = ∑ᵢ θ(Tᵢ) ∂ᵢ^M`. -/
@[expose] def logNabla {F : ZFrame d R} (X : TwObj (ratDatum F)) (θ : Derivation S BQ(R) BQ(R)) :
    X.M →+ X.M :=
  ∑ i, (DistribSMul.toAddMonoidHom X.M (θ (ratT F i))).comp (logConn X i)

/-- Paper: Complete Lemma A.7.4.5 and Proposition A.7.4.6, pp. 583, 584 (every `S`-linear derivation of `B_ℚ` is
`∑ᵢ θ(Tᵢ)∂ᵢ` by étaleness). `∇_θ = ∑ᵢ θ(Tᵢ)∂ᵢ^M` is a flat ordinary connection. -/
theorem logNabla_laws {F : ZFrame d R} (X : TwObj (ratDatum F)) :
    (∀ θ θ' v, logNabla X (θ + θ') v = logNabla X θ v + logNabla X θ' v) ∧
    (∀ (b : BQ(R)) θ v, logNabla X (b • θ) v = b • logNabla X θ v) ∧
    (∀ θ (b : BQ(R)) v, logNabla X θ (b • v) = θ b • v + b • logNabla X θ v) ∧
    ∀ θ θ' v, logNabla X ⁅θ, θ'⁆ v = logNabla X θ (logNabla X θ' v) - logNabla X θ' (logNabla X θ v) := by
  have happly : ∀ θ v, logNabla X θ v = ∑ i : Fin d, θ (ratT F i) • logConn X i v := fun θ v ↦ by
    rw [logNabla, sec7e2_addMonoidHom_sum_apply]
    rfl
  have hθ_sum : ∀ (θ : Derivation S BQ(R) BQ(R)) (b : BQ(R)),
      ∑ i : Fin d, θ (ratT F i) * ratDeriv F i b = θ b := fun θ b ↦ by
    have h := DFunLike.congr_fun (sec7e2_derivation_eq_sum F θ).symm b
    rw [sec7e2_derivation_sum_apply] at h
    simpa only [smul_apply, smul_eq_mul] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ θ' v
    simp only [happly, add_apply, add_smul, Finset.sum_add_distrib]
  · intro b θ v
    simp only [happly, smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · intro θ b v
    simp only [happly, (log_connection X).1, smul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← mul_smul, ← Finset.sum_smul, hθ_sum θ b]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_comm]
  · intro θ θ' v
    have hexpand : ∀ (α β : Derivation S BQ(R) BQ(R)),
        logNabla X α (logNabla X β v) =
          (∑ j : Fin d, α (β (ratT F j)) • logConn X j v) +
          ∑ i : Fin d, ∑ j : Fin d, (α (ratT F i) * β (ratT F j)) • logConn X i (logConn X j v) := by
      intro α β
      rw [happly α, happly β]
      simp_rw [map_sum, (log_connection X).1, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← mul_smul, ← Finset.sum_smul, hθ_sum α (β (ratT F j))]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
    rw [hexpand θ θ', hexpand θ' θ]
    have hcomm :
        (∑ i : Fin d, ∑ j : Fin d, (θ (ratT F i) * θ' (ratT F j)) • logConn X i (logConn X j v)) =
        (∑ i : Fin d, ∑ j : Fin d, (θ' (ratT F i) * θ (ratT F j)) • logConn X i (logConn X j v)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, (log_connection X).2 i j v]
    rw [hcomm, add_sub_add_right_eq_sub, happly, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul]
    rfl

/-- Paper: Complete Proposition A.7.4.6, p. 584. The ordinary object attached to a `q`-connection by the
logarithm. -/
@[expose] def logObj {F : ZFrame d R} (X : TwObj (ratDatum F)) : OrdObj R where
  M := X.M
  finite := X.finite
  projective := X.projective
  conn := ⟨logNabla X, (logNabla_laws X).1, (logNabla_laws X).2.1, (logNabla_laws X).2.2.1,
    (logNabla_laws X).2.2.2⟩

/-- Paper: Complete proof of Proposition A.7.4.6, p. 584 ("Exponentiation and logarithm ... preserve every
intertwining map"). -/
theorem logNabla_horizontal {F : ZFrame d R} {X Y : TwObj (ratDatum F)} (u : X ⟶ Y)
    (θ : Derivation S BQ(R) BQ(R)) (v : X.M) : u.f (logNabla X θ v) = logNabla Y θ (u.f v) := by
  have hlog : ∀ i (w : X.M), u.f (logConn X i w) = logConn Y i (u.f w) := by
    intro i w
    have : Module.Finite BQ(R) Y.M := Y.finite
    have : Module.Projective BQ(R) Y.M := Y.projective
    have hSD : ∀ k (x : X.M),
        u.f ((⇑(scalingDiff X i))^[k] x) = (⇑(scalingDiff Y i))^[k] (u.f x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        change u.f ((ratDatum F).c i • X.conn.D i _) = (ratDatum F).c i • Y.conn.D i (u.f _)
        rw [LinearMap.map_smul, u.horizontal]
    apply sec7e2_smul_regular_of_projective (sec7e2_regular_logq_mul_ratT F i)
    apply sub_eq_zero.mp
    apply sec7e2_h_hausdorff (R := R)
    intro m
    cases m with
    | zero =>
      exact (sec7e2_mem_hPow_smul_iff 0 _).mpr ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n =>
      have hX := logConn_spec X i n w
      obtain ⟨z, hz⟩ := (sec7e2_mem_hPow_smul_iff (n + 1) _).mp hX
      have huX : (logq R * ratT F i) • u.f (logConn X i w) -
          ∑ k ∈ Finset.range n, ((-1 : BQ(R)) ^ k * Ring.inverse (((k + 1 : ℕ)) : BQ(R))) •
            (⇑(scalingDiff Y i))^[k + 1] (u.f w) ∈
          (hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) Y.M) := by
        rw [sec7e2_mem_hPow_smul_iff]
        refine ⟨u.f z, ?_⟩
        have hmap := congrArg u.f hz
        rw [map_sub, LinearMap.map_smul, map_sum, LinearMap.map_smul] at hmap
        rw [← hmap]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [LinearMap.map_smul, hSD (k + 1) w]
      have hsub := ((hIdeal(BQ(R)) ^ (n + 1)) • (⊤ : Submodule BQ(R) Y.M)).sub_mem huX
        (logConn_spec Y i n (u.f w))
      simpa only [sub_sub_sub_cancel_right] using hsub
  simp only [logNabla, sec7e2_addMonoidHom_sum_apply, AddMonoidHom.comp_apply,
    DistribSMul.toAddMonoidHom_apply, map_sum, LinearMap.map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hlog i v]

/-- Paper: Complete Proposition A.7.4.6, p. 584. The logarithm functor, the identity on modules and linear
maps. -/
@[expose] def logFunctor (F : ZFrame d R) : TwObj (ratDatum F) ⥤ OrdObj R where
  obj := logObj
  map u := ⟨u.f, logNabla_horizontal u⟩
  map_id _ := OrdObj.Hom.ext rfl
  map_comp _ _ := OrdObj.Hom.ext rfl

/-- Paper: Complete Proposition A.7.4.6, p. 584, `prop:scholze-rational-connections`, with its proof. For any
étale coordinates `F` on `R`, the logarithm functor is an equivalence from finite projective
`B_ℚ`-modules with flat `q`-connection to finite projective `B_ℚ`-modules with a continuous flat
ordinary connection relative to `ℚ⟦h⟧` (inverse `Gᵢ = exp(sTᵢ∂ᵢ^M)`); it is symmetric monoidal (the
identity on modules, with `∇_θ(m ⊗ n) = ∇_θm ⊗ n + m ⊗ ∇_θn` on the tensor product `q`-connection and
`∇_θ = θ` on the unit; associators and the symmetry are those of the underlying modules). Since the
ordinary category does not depend on coordinates, for any other system `F'` of étale coordinates (of
any rank `d'`) the categories of flat `q`-connections over `B_ℚ` are equivalent, compatibly with the
logarithms, and such equivalences compose for a third system `F''` (Conjecture 7.5 with these
coefficients).
Deviation: the equivalence between the two `q`-connection categories is recorded through its
compatibility with the logarithm functors, which are symmetric monoidal. -/
theorem rational_connections (F : ZFrame d R) :
    (logFunctor F).IsEquivalence ∧
    (∀ (X Y : TwObj (ratDatum F)) θ (m : X.M) (n : Y.M),
      logNabla (X.tensor Y) θ (m ⊗ₜ n) = logNabla X θ m ⊗ₜ n + m ⊗ₜ logNabla Y θ n) ∧
    (∀ θ (b : BQ(R)), logNabla (TwObj.unit (ratDatum F)) θ b = θ b) ∧
    (∀ {d' : ℕ} (F' : ZFrame d' R), ∃ E : TwObj (ratDatum F) ≌ TwObj (ratDatum F'),
      Nonempty (E.functor ⋙ logFunctor F' ≅ logFunctor F)) ∧
    ∀ {d' d'' : ℕ} (F' : ZFrame d' R) (F'' : ZFrame d'' R)
      (E : TwObj (ratDatum F) ≌ TwObj (ratDatum F')) (E' : TwObj (ratDatum F') ≌ TwObj (ratDatum F''))
      (E'' : TwObj (ratDatum F) ≌ TwObj (ratDatum F'')),
      Nonempty (E.functor ⋙ logFunctor F' ≅ logFunctor F) →
      Nonempty (E'.functor ⋙ logFunctor F'' ≅ logFunctor F') →
      Nonempty (E''.functor ⋙ logFunctor F'' ≅ logFunctor F) →
      Nonempty (E.functor ⋙ E'.functor ≅ E''.functor) := by
  sorry

/-! ### Example 7.4.1: a translated rank-one connection -/

/-- Paper: Complete Example A.7.4.8, p. 585. The translated coordinate `y = x + 1` on `ℤ[x]` is étale. -/
theorem translate_etale :
    (MvPolynomial.aeval fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) ℤ) :
      MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ).toRingHom.Etale := by
  let f : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) ℤ)
  let g : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) ℤ)
  have hgf : g.comp f = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [Fin.eq_zero i]
    simp only [f, g, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add, map_one,
      sub_add_cancel]
  have hfg : f.comp g = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [Fin.eq_zero i]
    simp only [f, g, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_sub, map_one,
      add_sub_cancel_right]
  refine RingHom.Etale.of_bijective (Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩)
  · intro x; exact AlgHom.congr_fun hgf x
  · intro x; exact AlgHom.congr_fun hfg x

/-- Paper: Complete Example A.7.4.8, p. 585. The étale coordinate `y = x + 1` on `ℤ[x]`. -/
@[expose] def translateFrame : ZFrame 1 (MvPolynomial (Fin 1) ℤ) :=
  ⟨MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 + 1, translate_etale⟩

/-- Paper: Complete Example A.7.4.8, p. 585 ("The formula `D_{q,x}(e) = e` and the twisted Leibniz rule give a flat
`x`-connection on `M`"). On `M = Be`, `D(be) = γ(b)e + ∇_q(b)e`, i.e. `D = γ + ∇_q` on `B`, for any
datum. -/
theorem rankOne_leibniz {B : Type} [CommRing B] (T : TwistData B 1) (b v : B) :
    ((T.γ 0).toAddMonoidHom + T.δ 0) (b • v) = T.γ 0 b • ((T.γ 0).toAddMonoidHom + T.δ 0) v + T.δ 0 b • v := by
  simp only [AddMonoidHom.add_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    smul_eq_mul, map_mul, T.mul]
  ring

/-- Paper: Complete Example A.7.4.8, p. 585. The rank-one object `M = Be` with `D(e) = e`, for any one-variable
datum. -/
@[expose] def rankOne {B : Type} [CommRing B] (T : TwistData B 1) : TwObj T where
  M := ModuleCat.of B B
  finite := Module.Finite.self B
  projective := @Module.Projective.of_free _ _ _ _ _ (Module.Free.self B)
  conn := ⟨fun i ↦ (T.γ i).toAddMonoidHom + T.δ i, fun i j _ ↦ by rw [Subsingleton.elim i j],
    fun i ↦ by rw [Subsingleton.elim i 0]; exact rankOne_leibniz T⟩

/-- Paper: Complete Example A.7.4.8, p. 585. The coordinates `x` and `y = x + 1` of `ℤ[x]` are related by a
translation, and `2` is not a unit of `ℤ[x]` (the hypotheses of `rankOne_integral` and
`rankOne_translated`). -/
theorem translate_witness :
    translateFrame.x (MvPolynomial.X 0) = (ZFrame.polynomial 1).x (MvPolynomial.X 0) + 1 ∧
      ¬ IsUnit (2 : MvPolynomial (Fin 1) ℤ) := by
  refine ⟨?_, ?_⟩
  · simp only [translateFrame, ZFrame.polynomial, MvPolynomial.aeval_X]; rfl
  · intro hu
    have h2 : IsUnit (2 : ℤ) := by
      simpa only [map_ofNat] using hu.map (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin 1))
    rw [Int.isUnit_iff] at h2
    omega

/-- Paper: Complete Example A.7.4.8, p. 585 ("At `h = 0` the ordinary covariant derivative satisfies `Dᵏ(e) = e`
for every `k ≥ 1`. Its reduction modulo `2` is never zero, so the connection fails the
divided-power quasi-nilpotence condition"). On `R⟦h⟧e`: `D_{q,x}(e) = e`, and `Dᵏ(e) ∉ (2, h)M` for
every `k`.
Deviation: stated, more generally than the printed `R = ℤ[x]`, for any one-dimensional framed `R` in
which `2` is not a unit (`translate_witness` gives the printed case). -/
theorem rankOne_integral (F : ZFrame 1 R) (_h2 : ¬ IsUnit (2 : R)) :
    (show Ah(R) from (rankOne (intDatum F)).conn.D 0 (1 : Ah(R))) = 1 ∧
    ∀ k : ℕ, (show Ah(R) from (⇑((rankOne (intDatum F)).conn.D 0))^[k] (1 : Ah(R))) ∉
      Ideal.span {(2 : Ah(R)), algebraMap S Ah(R) h} := by
  have hδ1 : (intDatum F).δ 0 1 = 0 := by
    have hd := (intDatum F).diff 0 1
    rw [map_one] at hd
    have hmul : (intDatum F).c 0 * (intDatum F).δ 0 1 = (intDatum F).c 0 * 0 := by
      rw [mul_zero]
      exact (add_eq_left.mp hd.symm)
    exact (intDatum F).regular 0 hmul
  have hD1 : (show Ah(R) from (rankOne (intDatum F)).conn.D 0 (1 : Ah(R))) = 1 := by
    change (intDatum F).γ 0 1 + (intDatum F).δ 0 1 = 1
    rw [map_one, hδ1, add_zero]
  let D0 := (rankOne (intDatum F)).conn.D 0
  let oneM : (rankOne (intDatum F)).M := (1 : Ah(R))
  have hD1' : D0 oneM = oneM := hD1
  have hDk : ∀ k : ℕ, (⇑D0)^[k] oneM = oneM := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hD1']
  refine ⟨hD1, fun k hk ↦ ?_⟩
  change (show Ah(R) from (⇑D0)^[k] oneM) ∈ _ at hk
  rw [hDk k] at hk
  obtain ⟨e, heh, _⟩ := relBase_powerSeries R
  let ev : Ah(R) →+* R := (PowerSeries.constantCoeff (R := R)).comp e.toRingHom
  have hev_h : ev (algebraMap S Ah(R) h) = 0 := by
    change PowerSeries.constantCoeff (e (algebraMap S Ah(R) h)) = 0
    rw [heh, PowerSeries.constantCoeff_X]
  have h1 : (1 : R) ∈ Ideal.span {(2 : R)} := by
    have hmap : ev 1 ∈ Ideal.map ev (Ideal.span {(2 : Ah(R)), algebraMap S Ah(R) h}) :=
      Ideal.mem_map_of_mem ev hk
    rw [map_one, Ideal.map_span, Set.image_pair, map_ofNat, hev_h] at hmap
    have hpair : ({(2 : R), 0} : Set R) = insert 0 {(2 : R)} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
    rw [hpair, Ideal.span_insert_zero] at hmap
    exact hmap
  rw [Ideal.mem_span_singleton] at h1
  exact _h2 (isUnit_iff_dvd_one.mpr h1)

/-- Paper: Complete Example A.7.4.8, p. 585, displays (ADI 7.4.8)–(ADI 7.4.9), with its calculation, for `R = ℤ[x]` with
the coordinates `x` (`F = ZFrame.polynomial 1`) and `y = x + 1` (`F' = translateFrame`). Let `D` be
the ordinary rational covariant derivative of `e` (`logConn`). Then `D(e) = a_x e` with
`a_x ≡ 1 − hx/2` modulo `h²`; the coefficient `½` is not integral (no element of `R⟦h⟧` is congruent
to `1 + ½h`); and the `y`-connection `D'` of the rational comparison (`hyD' = exp(s·yD) − 1`, the
exponential iterating the operator `yD`, since `∂/∂y = ∂/∂x`) satisfies `D'(e) ≡ e + ½he` modulo
`h²`, and there is `u` with `u(0) = 1` (at `x = 0`), `u ≡ 1 − hx/2` modulo `h²` and `D'(u) = u`, so
`R⟦h⟧ue` is preserved by the translated Jackson connection. -/
theorem rankOne_translated :
    let F := ZFrame.polynomial 1
    let F' := translateFrame
    let X := rankOne (ratDatum F)
    let half : BQ(MvPolynomial (Fin 1) ℤ) := Ring.inverse 2
    let hh := algebraMap S BQ(MvPolynomial (Fin 1) ℤ) h
    (show BQ(MvPolynomial (Fin 1) ℤ) from logConn X 0 (1 : BQ(MvPolynomial (Fin 1) ℤ))) -
        (1 - half * hh * ratT F 0) ∈ hIdeal(BQ(MvPolynomial (Fin 1) ℤ)) ^ 2 ∧
    (¬ ∃ a, ratMap (MvPolynomial (Fin 1) ℤ) a - (1 + half * hh) ∈
      hIdeal(BQ(MvPolynomial (Fin 1) ℤ)) ^ 2) ∧
    ∃ C : TwConn (ratDatum F') X.M,
      (∀ n v, (hh * ratT F' 0) • C.D 0 v - ∑ k ∈ Finset.range n,
          (Ring.inverse (((k + 1).factorial : ℕ) : BQ(MvPolynomial (Fin 1) ℤ)) *
            logq (MvPolynomial (Fin 1) ℤ) ^ (k + 1)) •
              (fun w : X.M ↦ ratT F' 0 • logConn X 0 w)^[k + 1] v ∈
        (hIdeal(BQ(MvPolynomial (Fin 1) ℤ)) ^ (n + 1)) •
          (⊤ : Submodule BQ(MvPolynomial (Fin 1) ℤ) X.M)) ∧
      (show BQ(MvPolynomial (Fin 1) ℤ) from C.D 0 (1 : BQ(MvPolynomial (Fin 1) ℤ))) -
        (1 + half * hh) ∈ hIdeal(BQ(MvPolynomial (Fin 1) ℤ)) ^ 2 ∧
      ∃ u : BQ(MvPolynomial (Fin 1) ℤ), u - 1 ∈ Ideal.span {ratT F 0} ∧
        u - (1 - half * hh * ratT F 0) ∈ hIdeal(BQ(MvPolynomial (Fin 1) ℤ)) ^ 2 ∧
        (show BQ(MvPolynomial (Fin 1) ℤ) from C.D 0 u) = u := by
  sorry

/-! ### Joint non-vacuity witnesses for §§7.1–7.4 -/

section Witnesses

/-- Paper: Complete Lemma A.7.4.4, p. 583 ("including where a parameter vanishes"). Joint witness: the signed
coordinate `−x` on `ℤ[x]` is a signed permutation of `x`, is not a unit, and the unit object has a
nonzero connection operator. -/
theorem signedWitness :
    ∃ F' : ZFrame 1 (MvPolynomial (Fin 1) ℤ),
      SignedRel (ZFrame.polynomial 1) F' 1 (fun _ ↦ -1) ∧
      ¬ IsUnit (F'.x (MvPolynomial.X 0)) ∧
      (TwObj.unit (intDatum F')).conn.D 0 ≠ 0 := by
  let f : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun _ : Fin 1 ↦ -(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ)
  have hff : f.comp f = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [Fin.eq_zero i]
    simp only [f, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_neg, neg_neg]
  have hf_etale : f.toRingHom.Etale :=
    RingHom.Etale.of_bijective (Function.bijective_iff_has_inverse.mpr
      ⟨f, fun x ↦ AlgHom.congr_fun hff x, fun x ↦ AlgHom.congr_fun hff x⟩)
  let F' : ZFrame 1 (MvPolynomial (Fin 1) ℤ) := ⟨f, hf_etale⟩
  refine ⟨F', ?_, ?_, ?_⟩
  · intro j
    rw [Fin.eq_zero j]
    change f (MvPolynomial.X 0) = (((-1 : ℤˣ) : ℤ) : MvPolynomial (Fin 1) ℤ) *
      (ZFrame.polynomial 1).x (MvPolynomial.X 0)
    simp only [f, ZFrame.polynomial, MvPolynomial.aeval_X, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_mul]
    rfl
  · intro hu
    have hx : F'.x (MvPolynomial.X 0) = -(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) :=
      MvPolynomial.aeval_X _ 0
    rw [hx] at hu
    have hm := hu.map (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin 1))
    rw [map_neg, MvPolynomial.constantCoeff_X, neg_zero] at hm
    exact not_isUnit_zero hm
  · intro hD0
    have hval : F'.lift.partialOp 0 (F'.lift.t 0) = 0 := DFunLike.congr_fun hD0 (F'.lift.t 0)
    rw [sec7e2_partialOp_t F' 0] at hval
    exact sec7e2_one_ne_zero_Ah (MvPolynomial (Fin 1) ℤ) hval

section RelativeWitnessHelpers

open TauCeti

section RelativeLine

local notation "A" => MvPolynomial (Fin 1) ℤ
local notation "U" => MvPolynomial (Fin 1) A

private def rel344_89_splitVariables : MvPolynomial (Fin (1 + 1)) ℤ ≃ₐ[ℤ] U :=
  (MvPolynomial.renameEquiv ℤ (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 1) (Fin 1)))).trans
    (MvPolynomial.sumAlgEquiv ℤ (Fin 1) (Fin 1))

private theorem rel344_89_split_base (i : Fin 1) :
    rel344_89_splitVariables (MvPolynomial.X (Fin.castAdd 1 i)) = MvPolynomial.C (MvPolynomial.X i) := by
  rw [rel344_89_splitVariables, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X]
  have e : (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 1) (Fin 1))) (Fin.castAdd 1 i) = Sum.inr i := by
    fin_cases i
    decide
  rw [e, MvPolynomial.sumAlgEquiv_X_inr]

private theorem rel344_89_split_fiber (i : Fin 1) :
    rel344_89_splitVariables (MvPolynomial.X (Fin.natAdd 1 i)) = MvPolynomial.X i := by
  rw [rel344_89_splitVariables, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  have e : (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 1) (Fin 1))) (Fin.natAdd 1 i) = Sum.inl i := by
    fin_cases i
    decide
  rw [e, MvPolynomial.sumAlgEquiv_X_inl]

@[reducible] private def rel344_89_relativeLine : RelPres (ZFrame.polynomial 1) where
  E := ⟨CommAlgCat.of A U, inferInstanceAs (Algebra.Smooth A U)⟩
  n := 1
  ε := rel344_89_splitVariables.toAlgHom
  surj := rel344_89_splitVariables.surjective
  base := rel344_89_split_base

private theorem rel344_89_relVars_id :
    relVars (d := 1) (Function.Embedding.refl (Fin 1)) = Function.Embedding.refl (Fin 2) := by
  ext i
  fin_cases i <;> decide

private theorem rel344_89_relativeLine_framed : rel344_89_relativeLine.Framed := by
  let P := rel344_89_relativeLine
  let c := Function.Embedding.refl (Fin 1)
  haveI : IsEmpty {j : Fin 1 // j ∉ Set.range c} :=
    ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩
  refine ⟨1, 0, c, Equiv.equivOfIsEmpty _ _, Fin.elim0, ?_, ?_, ?_, ?_⟩
  · rw [show relVars (d := 1) c = Function.Embedding.refl (Fin 2) from rel344_89_relVars_id]
    have hr : MvPolynomial.rename (Function.Embedding.refl (Fin 2)) =
        AlgHom.id ℤ (MvPolynomial (Fin 2) ℤ) := MvPolynomial.rename_id
    rw [hr, AlgHom.comp_id]
    exact RingHom.Etale.of_bijective rel344_89_splitVariables.bijective
  · rw [Set.range_eq_empty, Ideal.span_empty]
    exact (RingHom.injective_iff_ker_eq_bot rel344_89_relativeLine.ε.toRingHom).mp
      rel344_89_splitVariables.injective
  · rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil _ _
  · rw [Matrix.det_isEmpty]
    exact isUnit_one

private def rel344_89_relativeLineId : rel344_89_relativeLine.Hom rel344_89_relativeLine where
  base := 𝟙 _
  vars := Function.Embedding.refl _
  comm x := by
    change rel344_89_relativeLine.ε x = rel344_89_relativeLine.ε
      (MvPolynomial.rename (relVars (Function.Embedding.refl (Fin 1))) x)
    rw [rel344_89_relVars_id]
    exact congrArg rel344_89_relativeLine.ε (MvPolynomial.rename_id_apply x).symm

private theorem rel344_89_relativeRing_map (r : A) (s : Sm 2) :
    relRingHom (ZFrame.polynomial 1) rel344_89_relativeLine.E 2 (r ⊗ₜ[ℤ] s) =
      MvPolynomial.C r ⊗ₜ[ℤ] s := by
  change Algebra.TensorProduct.map (baseAlgHom (ZFrame.polynomial 1) rel344_89_relativeLine.E)
    (AlgHom.id ℤ (Sm 2)) (r ⊗ₜ[ℤ] s) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

end RelativeLine

section RelativeIdentity

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)
local notation "Ploc[" e "]" => Localization (ADII.Ambient.denoms (toricAmbient p e) p)

private theorem rel344_89_envelope_id {e : ℕ} (I : Ideal Pₚ[e])
    (ι : Fin e ↪ Fin e) (hι : ∀ i, ι i = i)
    (hI : I ≤ I.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e]))
    (m : ℕ) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I hI m x = x := by
  have hloc : locRename p ι = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (ADII.Ambient.denoms (toricAmbient p e) p)
    refine RingHom.ext fun z ↦ ?_
    have hren : MvPolynomial.rename ι z = z := by
      have hfun : (ι : Fin e → Fin e) = id := funext hι
      rw [hfun, MvPolynomial.rename_id_apply]
    have hmap : locRename p ι (algebraMap Pₚ[e] Ploc[e] z) =
        algebraMap Pₚ[e] Ploc[e] (MvPolynomial.rename ι z) :=
      IsLocalization.map_eq (denoms_le_comap_rename p ι) z
    exact hmap.trans (congrArg _ hren)
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  change Ideal.quotientMap _ (envelopeAlgMap p I ι I hI) _ (x.val a) = x.val a
  rw [← hy, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (RingHom.congr_fun hloc y.val))

private theorem rel344_89_relativeFaceId :
    relFace p 2 rel344_89_relativeLineId = 𝟙 (relEntry p 2 rel344_89_relativeLine) := by
  classical
  let P := rel344_89_relativeLine
  let f := rel344_89_relativeLineId
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun K ↦ ?_)
  have hsingle : (fun I : Fin r ↪o Fin P.n ↦ if I = K then x K else 0) = x := by
    funext I
    have e : I = K := DFunLike.ext _ _ fun i ↦ Subsingleton.elim _ _
    rw [e, ite_eq_left rfl]
  have hd : (Matrix.of fun i j : Fin r ↦ if K i = f.vars (K j) then (1 : S) else 0).det = 1 := by
    have e : (Matrix.of fun i j : Fin r ↦ if K i = f.vars (K j) then (1 : S) else 0) = 1 := by
      apply Matrix.ext
      intro i j
      rw [Matrix.of_apply, Matrix.one_apply]
      change (if K i = K j then (1 : S) else 0) = (if i = j then 1 else 0)
      exact if_congr (Iff.intro (fun h ↦ K.injective h) (fun h ↦ congrArg K h)) rfl rfl
    rw [e, Matrix.det_one]
  have he : ∀ i, relVars f.vars i = i := fun i ↦
    congrFun (congrArg (fun v : Fin 2 ↪ Fin 2 ↦ (v : Fin 2 → Fin 2)) rel344_89_relVars_id) i
  have hs := relFace_spec p 2 f r K K (x K)
  rw [hsingle, hd, one_smul, rel344_89_envelope_id p _ _ he] at hs
  exact hs

end RelativeIdentity

section RelativeCoefficients

local instance rel344_89_relativePrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section PadicSpecialization

/-! As in the proof of `envelope_witness`, specialization at `q = 1` and integral
Frobenius-fixed variable values is integral on the envelope when it kills the presenting ideal. -/

variable (p : Nat.Primes)
variable {e : ℕ}
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)
local notation "Ploc[" e "]" => Localization (ADII.Ambient.denoms (toricAmbient p e) p)
private theorem rel344_89_padic_intCast_isUnit (n : ℤ) (hn : ¬ (p.val : ℤ) ∣ n) :
    IsUnit (n : ℤ_[p.val]) := by
  by_contra hu
  have hm : (n : ℤ_[p.val]) ∈ IsLocalRing.maximalIdeal ℤ_[p.val] := hu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  exact hn hm

private theorem rel344_89_padic_fermat (r : ℤ_[p.val]) :
    ∃ s : ℤ_[p.val], r - r ^ p.val = p.val * s := by
  have hm : r - r ^ p.val ∈ RingHom.ker (PadicInt.toZMod (p := p.val)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  exact hm

/-- `S_(p) → ℤ_p`, `q ↦ 1`. -/
private def rel344_89_padicBase : Sp p →+* ℤ_[p.val] :=
  IsLocalization.lift (M := primeToDenoms p)
    (g := Polynomial.eval₂RingHom (Int.castRingHom ℤ_[p.val]) 1) (by
      rintro ⟨_, n, hn, rfl⟩
      have hle : Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n} ≤
          (IsUnit.submonoid ℤ_[p.val]).comap (Int.castRingHom ℤ_[p.val]).toMonoidHom :=
        Submonoid.closure_le.mpr fun m hm ↦ rel344_89_padic_intCast_isUnit p m hm
      have hu : IsUnit (n : ℤ_[p.val]) := hle hn
      simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, eq_intCast, map_intCast]
        using hu)

private theorem rel344_89_padicBase_algebraMap (s : S) :
    rel344_89_padicBase p (algebraMap S (Sp p) s) = Polynomial.eval₂ (Int.castRingHom ℤ_[p.val]) 1 s :=
  IsLocalization.lift_eq _ _

/-- `S_(p)[x] → ℤ_p`, `xᵢ ↦ t`, `q ↦ 1`. -/
private def rel344_89_padicPolynomial (t : ℤ_[p.val]) : Pₚ[e] →+* ℤ_[p.val] :=
  MvPolynomial.eval₂Hom (rel344_89_padicBase p) fun _ ↦ t

private theorem rel344_89_padicPolynomial_algebraMap (t : ℤ_[p.val]) (s : S) :
    rel344_89_padicPolynomial (e := e) p t (algebraMap S Pₚ[e] s) =
      Polynomial.eval₂ (Int.castRingHom ℤ_[p.val]) 1 s := by
  rw [MvPolynomial.algebraMap_apply, rel344_89_padicPolynomial, MvPolynomial.eval₂Hom_C, rel344_89_padicBase_algebraMap]

private theorem rel344_89_padicPolynomial_adams (t : ℤ_[p.val]) (ht : t ^ p.val = t) (x : Pₚ[e]) :
    rel344_89_padicPolynomial p t ((toricAmbient p e).lambda.adams p.val x) = rel344_89_padicPolynomial p t x := by
  let := (toricAmbient p e).deltaRing p
  rw [← ADII.Ambient.frobenius_deltaRing]
  suffices H : (rel344_89_padicPolynomial p t).comp (DeltaRing.frobenius p.val Pₚ[e]) = rel344_89_padicPolynomial p t from
    RingHom.congr_fun H x
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
  · have hc : ((rel344_89_padicPolynomial (e := e) p t).comp ((DeltaRing.frobenius p.val Pₚ[e]).comp
        MvPolynomial.C)) = (rel344_89_padicPolynomial (e := e) p t).comp MvPolynomial.C := by
      refine IsLocalization.ringHom_ext (primeToDenoms p) (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
      · exact RingHom.congr_fun (RingHom.ext_int (((rel344_89_padicPolynomial p t).comp
          ((DeltaRing.frobenius p.val Pₚ[e]).comp MvPolynomial.C)).comp
            ((algebraMap S (Sp p)).comp Polynomial.C))
          (((rel344_89_padicPolynomial p t).comp MvPolynomial.C).comp
            ((algebraMap S (Sp p)).comp Polynomial.C))) a
      · have hq := toricFrobenius_q p e
        rw [MvPolynomial.algebraMap_apply] at hq
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [hq, map_pow, ← MvPolynomial.algebraMap_apply, rel344_89_padicPolynomial_algebraMap,
          Polynomial.eval₂_X, one_pow]
    exact RingHom.congr_fun hc c
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [toricFrobenius_X, map_pow, rel344_89_padicPolynomial, MvPolynomial.eval₂Hom_X', ht]

private theorem rel344_89_padicPolynomial_qInt (t : ℤ_[p.val]) :
    rel344_89_padicPolynomial (e := e) p t (algebraMap S Pₚ[e] (qInt p.val)) = p.val := by
  rw [rel344_89_padicPolynomial_algebraMap, ADII.qInt_eq_sum, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_X_pow, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]

private theorem rel344_89_padicPolynomial_denoms (t : ℤ_[p.val]) (ht : t ^ p.val = t) :
    ADII.Ambient.denoms (toricAmbient p e) p ≤ (IsUnit.submonoid ℚ_[p.val]).comap
      (PadicInt.Coe.ringHom.comp (rel344_89_padicPolynomial p t)).toMonoidHom := by
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rw [Submonoid.map_le_iff_le_comap]
    intro k hk
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, eq_intCast, map_intCast, isUnit_iff_ne_zero, ne_eq, Int.cast_eq_zero]
    exact nonZeroDivisors.ne_zero hk
  · rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Submonoid.mem_comap, IsUnit.mem_submonoid_iff,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_comp, Function.comp_apply]
    have hj : rel344_89_padicPolynomial p t (((toricAmbient p e).lambda.adams p.val)^[j]
        (algebraMap S Pₚ[e] (qInt p.val))) = p.val := by
      induction j with
      | zero => exact rel344_89_padicPolynomial_qInt p t
      | succ j ih => rw [Function.iterate_succ_apply', rel344_89_padicPolynomial_adams p t ht, ih]
    rw [hj, isUnit_iff_ne_zero, map_natCast, ne_eq, Nat.cast_eq_zero]
    exact p.property.ne_zero

/-- `P_loc → ℚ_p`, `xᵢ ↦ t`, `q ↦ 1`. -/
private def rel344_89_padicLocalization (t : ℤ_[p.val]) (ht : t ^ p.val = t) : Ploc[e] →+* ℚ_[p.val] :=
  IsLocalization.lift (M := ADII.Ambient.denoms (toricAmbient p e) p)
    (g := PadicInt.Coe.ringHom.comp (rel344_89_padicPolynomial p t)) fun s ↦ rel344_89_padicPolynomial_denoms p t ht s.2

private theorem rel344_89_padicLocalization_algebraMap (t : ℤ_[p.val]) (ht : t ^ p.val = t) (x : Pₚ[e]) :
    rel344_89_padicLocalization p t ht (algebraMap Pₚ[e] Ploc[e] x) = (rel344_89_padicPolynomial p t x : ℚ_[p.val]) :=
  IsLocalization.lift_eq _ _

private theorem rel344_89_padicLocalization_frobenius (t : ℤ_[p.val]) (ht : t ^ p.val = t) (z : Ploc[e]) :
    letI := (toricAmbient p e).localizationDelta p
    rel344_89_padicLocalization p t ht (DeltaRing.frobenius p.val Ploc[e] z) = rel344_89_padicLocalization p t ht z := by
  let := (toricAmbient p e).deltaRing p
  let := (toricAmbient p e).localizationDelta p
  suffices H : (rel344_89_padicLocalization p t ht).comp (DeltaRing.frobenius p.val Ploc[e]) = rel344_89_padicLocalization p t ht from
    RingHom.congr_fun H z
  refine IsLocalization.ringHom_ext (ADII.Ambient.denoms (toricAmbient p e) p) (RingHom.ext fun x ↦ ?_)
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [← ((toricAmbient p e).localizationCoeff_isDeltaMap p).map_frobenius, rel344_89_padicLocalization_algebraMap,
    rel344_89_padicLocalization_algebraMap, ADII.Ambient.frobenius_deltaRing, rel344_89_padicPolynomial_adams p t ht]

private theorem rel344_89_padicLocalization_fraction (t : ℤ_[p.val]) (ht : t ^ p.val = t) (x : Pₚ[e]) :
    rel344_89_padicLocalization p t ht ((toricAmbient p e).fraction p x) * p.val = (rel344_89_padicPolynomial p t x : ℚ_[p.val]) := by
  have hmk := IsLocalization.mk'_spec (Localization (ADII.Ambient.denoms (toricAmbient p e) p))
    ((toricAmbient p e).lambda.adams p.val x)
    (⟨algebraMap S Pₚ[e] (qInt p.val), (le_sup_right : Submonoid.closure _ ≤ _)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩ : ADII.Ambient.denoms (toricAmbient p e) p)
  dsimp only at hmk
  have hd : rel344_89_padicLocalization p t ht (algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] (qInt p.val))) =
      p.val := by
    rw [rel344_89_padicLocalization_algebraMap, rel344_89_padicPolynomial_qInt, PadicInt.coe_natCast]
  rw [← hd, ← map_mul, ADII.Ambient.fraction, Localization.mk_eq_mk', hmk, rel344_89_padicLocalization_algebraMap,
    rel344_89_padicPolynomial_adams p t ht]

private theorem rel344_89_padic_integral (I : Ideal Pₚ[e])
    (hI : ∀ x ∈ I, rel344_89_padicPolynomial p 1 x = 0) (z : envelopeAlg p I) :
    ∃ r : ℤ_[p.val], rel344_89_padicLocalization p 1 (one_pow _) (z : Ploc[e]) = r := by
  let := (toricAmbient p e).localizationDelta p
  let Θ := rel344_89_padicLocalization (e := e) p 1 (one_pow _)
  let A : Subring Ploc[e] := PadicInt.Coe.ringHom.range.comap Θ
  have hA (w : Ploc[e]) : w ∈ A ↔ ∃ r : ℤ_[p.val], Θ w = r := by
    simp only [A, Subring.mem_comap, RingHom.mem_range, PadicInt.Coe.ringHom_apply, eq_comm]
  refine (hA z).mp (envelopeAlg_le p I A (fun x ↦ ?_) (fun x hx ↦ ?_) (fun w hw ↦ ?_) z.2)
  · exact (hA _).mpr ⟨_, rel344_89_padicLocalization_algebraMap p _ _ x⟩
  · refine (hA _).mpr ⟨0, ?_⟩
    have h := rel344_89_padicLocalization_fraction p (1 : ℤ_[p.val]) (one_pow _) x
    rw [hI x hx, PadicInt.coe_zero] at h
    rw [PadicInt.coe_zero]
    exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr p.property.ne_zero)
  · obtain ⟨r, hr⟩ := (hA w).mp hw
    obtain ⟨s, hs⟩ := rel344_89_padic_fermat p r
    refine (hA _).mpr ⟨s, ?_⟩
    have h := congrArg Θ (DeltaRing.frobenius_apply (p := p.val) w)
    rw [rel344_89_padicLocalization_frobenius, map_add, map_mul, map_pow, map_natCast, hr] at h
    have h2 : (p.val : ℚ_[p.val]) * Θ (DeltaRing.delta p.val w) = p.val * (s : ℚ_[p.val]) := by
      have h3 := congrArg (fun r : ℤ_[p.val] ↦ (r : ℚ_[p.val])) hs
      simp only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_natCast] at h3
      rw [← h3]
      linear_combination -h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.property.ne_zero) h2

private theorem rel344_89_residue (I : Ideal Pₚ[e])
    (hI : ∀ x ∈ I, rel344_89_padicPolynomial p 1 x = 0) (m : ℕ) (hm : 0 < m) :
    ∃ ψ : envelopeHPrec p I m →+* (ℤ_[p.val] ⧸ Ideal.span {(p.val : ℤ_[p.val]) ^ 2}),
      ψ (algebraMap S _ (qInt p.val)) = Ideal.Quotient.mk _ (p.val : ℤ_[p.val]) := by
  let Θ := rel344_89_padicLocalization (e := e) p 1 (one_pow _)
  let E := envelopeAlg p I
  let φ : E →+* ℤ_[p.val] :=
    { toFun := fun z ↦ (rel344_89_padic_integral p I hI z).choose
      map_zero' := PadicInt.ext (by rw [← (rel344_89_padic_integral p I hI 0).choose_spec]; exact map_zero Θ)
      map_one' := PadicInt.ext (by rw [← (rel344_89_padic_integral p I hI 1).choose_spec]; exact map_one Θ)
      map_add' := fun x y ↦ PadicInt.ext (by
        rw [PadicInt.coe_add, ← (rel344_89_padic_integral p I hI (x + y)).choose_spec,
          ← (rel344_89_padic_integral p I hI x).choose_spec,
          ← (rel344_89_padic_integral p I hI y).choose_spec]
        exact map_add Θ (x : Ploc[e]) (y : Ploc[e]))
      map_mul' := fun x y ↦ PadicInt.ext (by
        rw [PadicInt.coe_mul, ← (rel344_89_padic_integral p I hI (x * y)).choose_spec,
          ← (rel344_89_padic_integral p I hI x).choose_spec,
          ← (rel344_89_padic_integral p I hI y).choose_spec]
        exact map_mul Θ (x : Ploc[e]) (y : Ploc[e])) }
  have hφ (x : Pₚ[e]) : φ (algebraMap Pₚ[e] E x) = rel344_89_padicPolynomial p 1 x := by
    apply PadicInt.ext
    change ((rel344_89_padic_integral p I hI (algebraMap Pₚ[e] E x)).choose : ℚ_[p.val]) = _
    rw [← (rel344_89_padic_integral p I hI (algebraMap Pₚ[e] E x)).choose_spec,
      Subalgebra.coe_algebraMap, rel344_89_padicLocalization_algebraMap]
  have hh : φ (algebraMap S E h) = 0 := by
    rw [IsScalarTower.algebraMap_apply S Pₚ[e] E, hφ, rel344_89_padicPolynomial_algebraMap, h,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one, sub_self]
  let J : Ideal ℤ_[p.val] := Ideal.span {(p.val : ℤ_[p.val]) ^ 2}
  let mk := Ideal.Quotient.mk J
  have hJ : rectIdeal p E 2 m ≤ RingHom.ker (mk.comp φ) := by
    rw [rectIdeal, Ideal.span_le, Set.pair_subset_iff]
    constructor
    · change mk (φ ((p.val : E) ^ 2)) = 0
      rw [map_pow, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    · change mk (φ ((algebraMap S E h) ^ m)) = 0
      rw [map_pow, hh, zero_pow hm.ne', map_zero]
  let g := Ideal.Quotient.lift (rectIdeal p E 2 m) (mk.comp φ) hJ
  refine ⟨g.comp (hPrecToRect p I m 2), ?_⟩
  change mk (φ (algebraMap S E (qInt p.val))) = _
  rw [IsScalarTower.algebraMap_apply S Pₚ[e] E, hφ, rel344_89_padicPolynomial_qInt]

private theorem rel344_89_prime_residue_ne_zero :
    Ideal.Quotient.mk (Ideal.span {(p.val : ℤ_[p.val]) ^ 2}) (p.val : ℤ_[p.val]) ≠ 0 := by
  intro hz
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hp : (p.val : ℤ_[p.val]) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have e : a * (p.val : ℤ_[p.val]) = 1 := by
    apply mul_right_cancel₀ hp
    rw [mul_assoc, ← pow_two, ha, one_mul]
  have h := congrArg (PadicInt.toZMod (p := p.val)) e
  rw [map_mul, map_natCast, map_one, ZMod.natCast_self, mul_zero] at h
  exact zero_ne_one h

end PadicSpecialization

section RelativeNonvanishing

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

private theorem rel344_89_jackson_envX {e : ℕ} (I : Ideal Pₚ[e]) (m : ℕ) (i : Fin e) :
    jacksonHPrec p I m i (envX p m I i) = 1 := by
  have hden : primeToDenoms p ≤ nonZeroDivisors S := by
    rw [primeToDenoms, Submonoid.map_le_iff_le_comap, Submonoid.closure_le]
    intro n hn
    apply mem_nonZeroDivisors_of_ne_zero
    simpa only [Int.coe_castRingHom, ne_eq, Int.cast_eq_zero] using
      (fun he : n = 0 ↦ hn (he ▸ dvd_zero _))
  letI : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hden
  have hh : algebraMap S Pₚ[e] h ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply S (Sp p) Pₚ[e], MvPolynomial.algebraMap_apply,
      ne_eq, MvPolynomial.C_eq_zero, Algebra.algebraMap_self_apply, map_eq_zero_iff _ (IsLocalization.injective _ hden)]
    exact Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hJ : polyJackson p i (MvPolynomial.X i) = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero hh (MvPolynomial.X_ne_zero i))
    rw [polyJackson_spec, scaling, MvPolynomial.aeval_X, ite_eq_left rfl, mul_one, h,
      map_sub, map_one, sub_mul, one_mul]
  refine Subtype.ext (funext fun a ↦ ?_)
  rw [jacksonHPrec_spec p I m i _ a _ (by rfl), jackson_algebraMap, hJ, map_one, map_one]
  rfl

private theorem rel344_89_d_zero {e : ℕ} {M : Type} [AddCommGroup M] [Module S M]
    (D : Fin e → M →ₗ[S] M) (hcomm : ∀ i j, Function.Commute (D i) (D j))
    (h0 : (ADII.jacksonComplex D hcomm).d 0 1 = 0) (J : Fin 1 ↪o Fin e) (x : M) :
    D (J 0) x = 0 := by
  have h := CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin e) → M))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential D b)) 0
  have he : CochainComplex.of.d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin e) → M))
      (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential D b)) 0 (0 + 1) = 0 := h0
  rw [h] at he
  have hv := congrFun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) (fun _ ↦ x)) J
  simp only [ModuleCat.hom_ofHom, ModuleCat.hom_zero, ADII.jacksonDifferential,
    LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero,
    one_smul] at hv
  exact hv

end RelativeNonvanishing

section RelativeNonzero

local notation "A" => MvPolynomial (Fin 1) ℤ
local notation "U" => MvPolynomial (Fin 1) A

variable (p : Nat.Primes)

private theorem rel344_89_relativeIdeal_eval :
    ∀ x ∈ rel344_89_relativeLine.idealAt p, rel344_89_padicPolynomial p 1 x = 0 := by
  let P := rel344_89_relativeLine
  let ε₀ : A →ₐ[ℤ] ℤ_[p.val] := MvPolynomial.aeval fun _ : Fin 1 ↦ 1
  let ε : U →ₐ[ℤ] ℤ_[p.val] :=
    ε₀.comp ((MvPolynomial.aeval fun _ : Fin 1 ↦ (1 : A)).restrictScalars ℤ)
  have hε (i : Fin (1 + P.n)) : ε (P.ε (MvPolynomial.X i)) = 1 := by
    fin_cases i
    · change ε (rel344_89_splitVariables (MvPolynomial.X (Fin.castAdd 1 (0 : Fin 1)))) = 1
      rw [rel344_89_split_base]
      simp only [ε, AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.aeval_C,
        Algebra.algebraMap_self_apply, ε₀, MvPolynomial.aeval_X]
    · change ε (rel344_89_splitVariables (MvPolynomial.X (Fin.natAdd 1 (0 : Fin 1)))) = 1
      rw [rel344_89_split_fiber]
      simp only [ε, AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X, map_one]
  letI : Algebra (Sp p) ℤ_[p.val] := (rel344_89_padicBase p).toAlgebra
  letI : Algebra S ℤ_[p.val] :=
    ((rel344_89_padicBase p).comp (algebraMap S (Sp p))).toAlgebra
  let : IsScalarTower S (Sp p) ℤ_[p.val] := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℤ S ℤ_[p.val] := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  let g₀ : S ⊗[ℤ] U →ₐ[S] ℤ_[p.val] := AlgHom.liftEquiv ℤ S U ℤ_[p.val] ε
  let g : Sp p ⊗[S] (S ⊗[ℤ] U) →ₐ[Sp p] ℤ_[p.val] :=
    AlgHom.liftEquiv S (Sp p) (S ⊗[ℤ] U) ℤ_[p.val] g₀
  have hg : (g.comp (P.augAt p)).toRingHom = rel344_89_padicPolynomial p 1 := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · rw [rel344_89_padicPolynomial, MvPolynomial.eval₂Hom_C]
      exact (g.comp (P.augAt p)).commutes a
    · change g (P.augAt p (MvPolynomial.X i)) = rel344_89_padicPolynomial p 1 (MvPolynomial.X i)
      rw [rel344_89_padicPolynomial, MvPolynomial.eval₂Hom_X', RelPres.augAt, MvPolynomial.aeval_X]
      dsimp only [g, g₀]
      rw [AlgHom.liftEquiv_tmul, one_smul, AlgHom.liftEquiv_tmul, one_smul]
      exact hε i
  intro x hx
  rw [← hg]
  change g (P.augAt p x) = 0
  have hx' : P.augAt p x = 0 := hx
  rw [hx', map_zero]

private theorem rel344_89_relative_nontrivial :
    Nontrivial (envelopeHPrec p (rel344_89_relativeLine.idealAt p) 2) := by
  obtain ⟨ψ, hψ⟩ := rel344_89_residue p (rel344_89_relativeLine.idealAt p)
    (rel344_89_relativeIdeal_eval p) 2 (by decide)
  refine nontrivial_of_ne (algebraMap S _ (qInt p.val)) 0 (fun h0 ↦ ?_)
  exact rel344_89_prime_residue_ne_zero p (hψ.symm.trans (by rw [h0, map_zero]))

private theorem rel344_89_relative_ops :
    (relEntry p 2 rel344_89_relativeLine).d 0 1 ≠ 0 ∧
    relBaseOp p 2 rel344_89_relativeLine 0 ≠ 0 := by
  let P := rel344_89_relativeLine
  let := rel344_89_relative_nontrivial p
  refine ⟨fun hd ↦ ?_, fun hb ↦ ?_⟩
  · let J : Fin 1 ↪o Fin P.n := OrderEmbedding.ofStrictMono id strictMono_id
    let i := Fin.natAdd 1 (J 0)
    have hz := rel344_89_d_zero
      (fun k ↦ jacksonHPrec p (P.idealAt p) 2 (Fin.natAdd 1 k))
      (fun i j ↦ jacksonHPrec_commute p (P.idealAt p) 2 _ _) hd J (envX p 2 (P.idealAt p) i)
    exact one_ne_zero ((rel344_89_jackson_envX p (P.idealAt p) 2 i).symm.trans hz)
  · let J : Fin 0 ↪o Fin P.n := OrderEmbedding.ofStrictMono Fin.elim0 (fun i ↦ i.elim0)
    let i := Fin.castAdd P.n (0 : Fin 1)
    have hv := relBaseOp_spec p 2 P 0 0 (fun _ ↦ envX p 2 (P.idealAt p) i) J
    rw [hb, HomologicalComplex.zero_f_apply, ModuleCat.hom_zero] at hv
    change 0 = jacksonHPrec p (P.idealAt p) 2 i (envX p 2 (P.idealAt p) i) at hv
    exact one_ne_zero ((rel344_89_jackson_envX p (P.idealAt p) 2 i).symm.trans hv.symm)

end RelativeNonzero
end RelativeCoefficients

section OrdinaryDifferential

local notation "A" => MvPolynomial (Fin 1) ℤ
local notation "U" => MvPolynomial (Fin 1) A
local notation "C" => A ⊗[ℤ] Sm 2
local notation "V" => U ⊗[ℤ] Sm 2

private theorem rel344_89_fiber_derivation :
    letI := (relRingHom (ZFrame.polynomial 1) rel344_89_relativeLine.E 2).toAlgebra
    ∃ D : Derivation C V V, D ((MvPolynomial.X (0 : Fin 1) : U) ⊗ₜ[ℤ] (1 : Sm 2)) = 1 := by
  letI : Algebra C V := (relRingHom (ZFrame.polynomial 1) rel344_89_relativeLine.E 2).toAlgebra
  let δ := MvPolynomial.pderiv (R := A) (0 : Fin 1)
  let L : V →ₗ[ℤ] V := TensorProduct.map (δ.toLinearMap.restrictScalars ℤ) LinearMap.id
  have hL (u : U) (s : Sm 2) : L (u ⊗ₜ[ℤ] s) = δ u ⊗ₜ[ℤ] s := TensorProduct.map_tmul _ _ _ _
  have hmul (x y : V) : L (x * y) = x * L y + y * L x := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' =>
      rw [add_mul, map_add, hx, hx', add_mul, map_add, mul_add, add_add_add_comm]
    | tmul u s =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' =>
        rw [mul_add, map_add, hy, hy', map_add, mul_add, add_mul, add_add_add_comm]
      | tmul v t =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hL, δ, Derivation.leibniz,
          smul_eq_mul, TensorProduct.add_tmul, mul_comm t s]
  have hz (x : C) : L (algebraMap C V x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul r s =>
      change L (relRingHom (ZFrame.polynomial 1) rel344_89_relativeLine.E 2 (r ⊗ₜ[ℤ] s)) = 0
      rw [rel344_89_relativeRing_map, hL, show MvPolynomial.C r = algebraMap A U r from rfl,
        δ.map_algebraMap, TensorProduct.zero_tmul]
  let D : Derivation C V V :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, hmul, hz, mul_zero, add_zero]
      map_one_eq_zero' := by
        change L 1 = 0
        exact (congrArg L (map_one (algebraMap C V))).symm.trans (hz 1)
      leibniz' := fun a b ↦ hmul a b }
  refine ⟨D, ?_⟩
  change L ((MvPolynomial.X (0 : Fin 1) : U) ⊗ₜ[ℤ] (1 : Sm 2)) = (1 : V)
  rw [hL, MvPolynomial.pderiv_X_self]
  rfl

private theorem rel344_89_ordinary_d :
    (relOrdinary (ZFrame.polynomial 1) rel344_89_relativeLine.E 2).d 0 1 ≠ 0 := by
  letI : Algebra C V := (relRingHom (ZFrame.polynomial 1) rel344_89_relativeLine.E 2).toAlgebra
  let x : V := (MvPolynomial.X (0 : Fin 1) : U) ⊗ₜ[ℤ] (1 : Sm 2)
  obtain ⟨D, hx⟩ := rel344_89_fiber_derivation
  let : Nontrivial V := by
    let ev : Sm 2 →+* ℤ := Ideal.Quotient.lift (Ideal.span {h ^ 2})
      (Polynomial.evalRingHom (1 : ℤ)) (by
        intro s hs
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hs
        rw [map_mul, map_pow, h]
        simp only [map_sub, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X,
          sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul])
    let e : U →ₐ[ℤ] ℤ :=
      (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin 1)).toIntAlgHom.comp
        ((MvPolynomial.constantCoeff (R := A) (σ := Fin 1)).toIntAlgHom)
    exact (Algebra.TensorProduct.lift e ev.toIntAlgHom (fun _ _ ↦ Commute.all _ _)).toRingHom.domain_nontrivial
  intro hd
  have hzero := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D («A» := C) (B := V) 0 (fun _ ↦ x)
  have hd' : (KaehlerDifferential.deRhamComplex C V).d 0 1 = 0 := hd
  rw [hd', ModuleCat.hom_zero] at hzero
  change 0 = exteriorPower.ιMulti V 1 (fun _ ↦ KaehlerDifferential.D C V x) at hzero
  have hdX := congrArg (exteriorPower.oneEquiv V (KaehlerDifferential C V)) hzero
  rw [map_zero, exteriorPower.oneEquiv_ιMulti] at hdX
  have e := congrArg D.liftKaehlerDifferential hdX
  rw [map_zero, Derivation.liftKaehlerDifferential_comp_D, hx] at e
  exact zero_ne_one e

end OrdinaryDifferential

/-- Paper: ADI Definitions 7.3.2–7.3.4 and Lemmas 7.3.3, 7.3.11, pp. 90–93. Joint witness: the relative
affine line over the polynomial base, framed, with an endomorphism over the identity inducing a
quasi-isomorphism, nonzero relative differential, base operator and ordinary relative differential. -/
theorem relativeWitness :
    ∃ (P : RelPres (ZFrame.polynomial 1)) (p : Nat.Primes) (f : P.Hom P),
      P.Framed ∧ f.base = 𝟙 P.E ∧ QuasiIso (relFace p 2 f) ∧
      (relEntry p 2 P).d 0 1 ≠ 0 ∧ relBaseOp p 2 P 0 ≠ 0 ∧
      (relOrdinary (ZFrame.polynomial 1) P.E 2).d 0 1 ≠ 0 := by
  have h := rel344_89_relative_ops primeTwo
  refine ⟨rel344_89_relativeLine, primeTwo, rel344_89_relativeLineId,
    rel344_89_relativeLine_framed, rfl, ?_, h.1, h.2, rel344_89_ordinary_d⟩
  rw [rel344_89_relativeFaceId]
  infer_instance

end RelativeWitnessHelpers

section GraphWitnessHelpers

local notation "A" => MvPolynomial (Fin 1) ℤ
local notation "B" => MvPolynomial (Fin 2) ℤ

private def graph1903_coord : Fin 1 ↪ Fin 2 := Fin.castAddEmb 1

private def graph1903_aug : B →ₐ[ℤ] A :=
  MvPolynomial.aeval (Fin.append (fun i : Fin 1 ↦ MvPolynomial.X i) (fun _ : Fin 1 ↦ 1))

private theorem graph1903_aug_coord :
    graph1903_aug.comp (MvPolynomial.rename graph1903_coord) = AlgHom.id ℤ A := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, graph1903_aug, MvPolynomial.aeval_X]
  exact Fin.append_left _ _ i

private theorem graph1903_aug_aux : graph1903_aug (MvPolynomial.X 1) = 1 := by
  rw [graph1903_aug, MvPolynomial.aeval_X]
  exact Fin.append_right _ _ (0 : Fin 1)

@[reducible] private def graph1903_pres : ZPres where
  R := ⟨CommRingCat.of A, ⟨1, ⟨ZFrame.polynomial 1⟩⟩⟩
  n := 2
  ε := graph1903_aug
  surj x := ⟨MvPolynomial.rename graph1903_coord x,
    AlgHom.congr_fun graph1903_aug_coord x⟩

private theorem graph1903_kernel :
    RingHom.ker graph1903_aug.toRingHom = Ideal.span {(MvPolynomial.X 1 : B) - 1} := by
  let I : Ideal B := Ideal.span {(MvPolynomial.X 1 : B) - 1}
  let q := Ideal.Quotient.mkₐ ℤ I
  have hq : q (MvPolynomial.X 1) = 1 := by
    have h : q (MvPolynomial.X 1 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one, sub_eq_zero] at h
    exact h
  have he : q = (q.comp (MvPolynomial.rename graph1903_coord)).comp graph1903_aug := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · have hc := AlgHom.congr_fun graph1903_aug_coord (MvPolynomial.X (0 : Fin 1))
      rw [AlgHom.comp_apply, MvPolynomial.rename_X] at hc
      change graph1903_aug (MvPolynomial.X 0) = MvPolynomial.X 0 at hc
      change q (MvPolynomial.X 0) = q (MvPolynomial.rename graph1903_coord (graph1903_aug (MvPolynomial.X 0)))
      rw [hc, MvPolynomial.rename_X]
      rfl
    · change q (MvPolynomial.X 1) = q (MvPolynomial.rename graph1903_coord (graph1903_aug (MvPolynomial.X 1)))
      rw [graph1903_aug_aux, map_one, map_one, hq]
  apply le_antisymm
  · intro x hx
    have hx' : graph1903_aug x = 0 := hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [he, AlgHom.comp_apply, hx', map_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change graph1903_aug (MvPolynomial.X 1 - 1) = 0
    rw [map_sub, graph1903_aug_aux, map_one, sub_self]

private theorem graph1903_framed : graph1903_pres.IsFramed := by
  let c := graph1903_coord
  let aux : Fin 1 ≃ {j : Fin 2 // j ∉ Set.range c} := Equiv.ofBijective
    (fun _ ↦ ⟨1, by rintro ⟨i, hi⟩; fin_cases i; exact (by decide : (0 : Fin 2) ≠ 1) hi⟩)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun j ↦ by
      refine ⟨0, Subtype.ext ?_⟩
      have hj := j.property
      have hn : j.val ≠ 0 := fun he ↦ hj ⟨0, he.symm⟩
      exact (Fin.eq_last_of_not_lt (by omega : ¬ j.val.val < 1)).symm⟩
  let r : B := MvPolynomial.X 1 - 1
  refine ⟨1, 1, c, aux, fun _ ↦ r, ?_, ?_, by decide, ?_, ?_⟩
  · change (graph1903_aug.comp (MvPolynomial.rename graph1903_coord)).toRingHom.Etale
    rw [graph1903_aug_coord]
    exact RingHom.Etale.of_bijective Function.bijective_id
  · rw [show Set.range (fun _ : Fin 1 ↦ r) = {r} from Set.range_const]
    exact graph1903_kernel
  · rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isRegular_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff, Ideal.ofList_singleton]
    refine ⟨IsSMulRegular.of_ne_zero ?_, ?_⟩
    · intro hr
      have he := congrArg (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℤ)) hr
      simp only [r, map_sub, MvPolynomial.constantCoeff_X, map_one, map_zero, zero_sub] at he
      omega
    · change (⊤ : Ideal B) ≠ Ideal.span {r} * ⊤
      rw [Ideal.mul_top, ← graph1903_kernel]
      intro he
      have hz : (1 : B) ∈ RingHom.ker graph1903_aug.toRingHom := he ▸ Submodule.mem_top
      exact one_ne_zero ((map_one graph1903_aug).symm.trans hz)
  · rw [Matrix.det_fin_one]
    change IsUnit (graph1903_aug (MvPolynomial.pderiv 1 r))
    dsimp only [r]
    rw [map_sub, MvPolynomial.pderiv_X_self, Derivation.map_one_eq_zero, sub_zero, map_one]
    exact isUnit_one

section Residues

local instance graph1903_primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem graph1903_ideal_eval (p : Nat.Primes) (P : ZPres) (ε : P.R.ring →ₐ[ℤ] ℤ_[p.val])
    (hε : ∀ i, ε (P.ε (MvPolynomial.X i)) = 1) :
    ∀ x ∈ P.idealAt p, rel344_89_padicPolynomial p 1 x = 0 := by
  letI : Algebra (Sp p) ℤ_[p.val] := (rel344_89_padicBase p).toAlgebra
  letI : Algebra S ℤ_[p.val] := ((rel344_89_padicBase p).comp (algebraMap S (Sp p))).toAlgebra
  let : IsScalarTower S (Sp p) ℤ_[p.val] := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℤ S ℤ_[p.val] := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  let g₀ : S ⊗[ℤ] P.R.ring →ₐ[S] ℤ_[p.val] := AlgHom.liftEquiv ℤ S P.R.ring ℤ_[p.val] ε
  let g : Sp p ⊗[S] (S ⊗[ℤ] P.R.ring) →ₐ[Sp p] ℤ_[p.val] :=
    AlgHom.liftEquiv S (Sp p) (S ⊗[ℤ] P.R.ring) ℤ_[p.val] g₀
  have hg : (g.comp (P.augAt p)).toRingHom = rel344_89_padicPolynomial p 1 := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · rw [rel344_89_padicPolynomial, MvPolynomial.eval₂Hom_C]
      exact (g.comp (P.augAt p)).commutes a
    · change g (P.augAt p (MvPolynomial.X i)) = rel344_89_padicPolynomial p 1 (MvPolynomial.X i)
      rw [rel344_89_padicPolynomial, MvPolynomial.eval₂Hom_X', ZPres.augAt, MvPolynomial.aeval_X,
        ZPres.augS, MvPolynomial.aeval_X]
      dsimp only [g, g₀]
      rw [AlgHom.liftEquiv_tmul, one_smul, AlgHom.liftEquiv_tmul, one_smul]
      exact hε i
  intro x hx
  rw [← hg]
  change g (P.augAt p x) = 0
  have hx' : P.augAt p x = 0 := hx
  rw [hx', map_zero]

private theorem graph1903_qInt_nonzero (p : Nat.Primes) (P : ZPres) (ε : P.R.ring →ₐ[ℤ] ℤ_[p.val])
    (hε : ∀ i, ε (P.ε (MvPolynomial.X i)) = 1) :
    algebraMap S (envelopeHPrec p (P.idealAt p) 2) (qInt p.val) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := rel344_89_residue p (P.idealAt p) (graph1903_ideal_eval p P ε hε) 2 (by decide)
  intro h0
  exact rel344_89_prime_residue_ne_zero p (hψ.symm.trans (by rw [h0, map_zero]))

private theorem graph1903_pres_eval (p : Nat.Primes) :
    ∃ ε : graph1903_pres.R.ring →ₐ[ℤ] ℤ_[p.val], ∀ i, ε (graph1903_pres.ε (MvPolynomial.X i)) = 1 := by
  refine ⟨MvPolynomial.aeval (fun _ : Fin 1 ↦ 1), ?_⟩
  intro i
  fin_cases i
  · have hc := AlgHom.congr_fun graph1903_aug_coord (MvPolynomial.X (0 : Fin 1))
    rw [AlgHom.comp_apply, MvPolynomial.rename_X] at hc
    change graph1903_aug (MvPolynomial.X 0) = MvPolynomial.X 0 at hc
    change (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℤ_[p.val]))) (graph1903_aug (MvPolynomial.X 0)) = 1
    rw [hc, MvPolynomial.aeval_X]
  · change (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℤ_[p.val]))) (graph1903_aug (MvPolynomial.X 1)) = 1
    rw [graph1903_aug_aux, map_one]

private theorem graph1903_tensor_eval {D : Type} [CommRing D] (P : ZPres) (ε : P.R.ring →ₐ[ℤ] D)
    (hε : ∀ i, ε (P.ε (MvPolynomial.X i)) = 1) :
    ∃ η : (P.tensor P).R.ring →ₐ[ℤ] D, ∀ i, η ((P.tensor P).ε (MvPolynomial.X i)) = 1 := by
  let η : P.R.ring ⊗[ℤ] P.R.ring →ₐ[ℤ] D := Algebra.TensorProduct.lift ε ε (fun _ _ ↦ Commute.all _ _)
  refine ⟨η, ?_⟩
  intro i
  change Fin (P.n + P.n) at i
  let v : Fin (P.n + P.n) → (P.tensor P).R.ring :=
    Fin.append (fun i ↦ P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P.R.ring))
      (fun j ↦ (1 : P.R.ring) ⊗ₜ[ℤ] P.ε (MvPolynomial.X j))
  have hval : (P.tensor P).ε (MvPolynomial.X i) = v i := MvPolynomial.aeval_X v i
  calc
    η ((P.tensor P).ε (MvPolynomial.X i)) = η (v i) := congrArg η hval
    _ = 1 := by
      change η (Fin.append (fun i ↦ P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P.R.ring))
        (fun j ↦ (1 : P.R.ring) ⊗ₜ[ℤ] P.ε (MvPolynomial.X j)) i) = 1
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left, Algebra.TensorProduct.lift_tmul, hε, map_one, mul_one]
      | right i => rw [Fin.append_right, Algebra.TensorProduct.lift_tmul, hε, map_one, mul_one]

end Residues

end GraphWitnessHelpers

/-- Paper: ADI Definition 7.1.2 and Lemmas 7.1.3, 7.2.2–7.2.3, pp. 85–88. Joint witness: a framed
generated presentation with two variables (`z ↦ 1` beside a free variable) over a nonzero ring, a
prime with `p ∤ −1`, and an endomorphism over the identity whose primewise map is a
quasi-isomorphism, with nonzero differential, external product, Frobenius and parameter graph
operators. -/
theorem graphWitness :
    ∃ P : ZPres, P.IsFramed ∧ P.Generated ∧ P.n = 2 ∧ Nontrivial P.R.ring ∧
      ∃ (p : Nat.Primes) (ha : ¬ ((p : ℕ) : ℤ) ∣ (-1 : ℤ)) (f : P ⟶ P),
        f.base = 𝟙 P.R ∧ QuasiIso (primeMap p 2 f) ∧
        (primeEntry p 2 P).d 0 1 ≠ 0 ∧ primeExt p 2 P P 1 1 ≠ 0 ∧
        graphFrob p 2 P 1 ≠ 0 ∧ graphParam p P (-1) ha 1 ≠ 0 := by
  classical
  let P := graph1903_pres
  have hfr : P.IsFramed := graph1903_framed
  let p := primeTwo
  have hpa : ¬ ((p : ℕ) : ℤ) ∣ (-1 : ℤ) := by decide
  obtain ⟨ε, hε⟩ := graph1903_pres_eval p
  obtain ⟨η, hη⟩ := graph1903_tensor_eval P ε hε
  have hq := graph1903_qInt_nonzero p P ε hε
  have hqt := graph1903_qInt_nonzero p (P.tensor P) η hη
  let : Nontrivial (envelopeHPrec p (P.idealAt p) 2) := nontrivial_of_ne _ _ hq
  let : Nontrivial (envelopeHPrec p ((P.tensor P).idealAt p) 2) := nontrivial_of_ne _ _ hqt
  let : Nontrivial (envelopeComplete p (P.idealAt p)) := (completeToHPrec p (P.idealAt p) 2).domain_nontrivial
  let J : Fin 1 ↪o Fin P.n := Fin.castLEOrderEmb (by decide : 1 ≤ 2)
  refine ⟨P, hfr, ZPres.Generated.framed hfr, rfl, inferInstanceAs (Nontrivial (MvPolynomial (Fin 1) ℤ)), p, hpa, 𝟙 P, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(primeMap_functorial p 2).1]
    infer_instance
  · intro hz
    have h0 := rel344_89_d_zero (fun i ↦ jacksonHPrec p (P.idealAt p) 2 i)
      (fun i j ↦ jacksonHPrec_commute p (P.idealAt p) 2 i j) hz J (envX p 2 (P.idealAt p) (J 0))
    rw [rel344_89_jackson_envX] at h0
    exact one_ne_zero h0
  · intro hz
    have hv := congrFun (DFunLike.congr_fun (DFunLike.congr_fun hz (fun _ ↦ 1)) (fun _ ↦ 1)) (concatEmb J J)
    change primeExt p 2 P P 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (concatEmb J J) = 0 at hv
    have he := extForm_concat
      (envelopeHPrecMap p (P.idealAt p) (Fin.castAddEmb P.n) ((P.tensor P).idealAt p)
        (idealAt_le_tensor_left p P P) 2)
      (envelopeHPrecMap p (P.idealAt p) (Fin.natAddEmb P.n) ((P.tensor P).idealAt p)
        (idealAt_le_tensor_right p P P) 2) (fun _ ↦ 1) (fun _ ↦ 1) J J
    have he' : primeExt p 2 P P 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (concatEmb J J) = 1 :=
      he.trans (by rw [map_one, map_one, one_mul]; rfl)
    exact one_ne_zero (he'.symm.trans hv)
  · intro hz
    have hv := congrFun (DFunLike.congr_fun hz (fun _ ↦ 1)) J
    change frobCoeff p 2 P 1 J * envFrob p 2 (P.idealAt p) 1 = 0 at hv
    rw [map_one, mul_one, frobCoeff, pow_one, Fin.prod_univ_one] at hv
    have hp2 : (p : ℕ) - 1 = 1 := rfl
    rw [hp2, pow_one] at hv
    have h := congrArg (jacksonHPrec p (P.idealAt p) 2 (J 0)) hv
    change jacksonHPrec p (P.idealAt p) 2 (J 0) ((qInt p.val) • envX p 2 (P.idealAt p) (J 0)) = _ at h
    rw [map_smul, rel344_89_jackson_envX, map_zero, Algebra.smul_def, mul_one] at h
    exact hq h
  · intro hz
    have h : graphParam p P (-1) hpa 1 (fun _ ↦ 1) = graphParam p P (-1) hpa 1 0 := by
      rw [hz, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]
    exact one_ne_zero (congrFun ((graphParam_bijective p P (-1) hpa 1).injective h) J)

/-- Paper: ADI Definition 7.2.5 and Lemmas 7.2.6, 7.4.5 and Proposition 7.4.6, pp. 89–96. Joint witness:
on the rank-one object over the rational datum of `ℤ[t]`, the scaling difference, the logarithmic
connection and its coordinate-free form are nonzero on a nonzero module; the Tate form is nonzero and
the Tate class of every model of `𝒦_{ℙ¹}` is nonzero. -/
theorem rationalWitness :
    let F := ZFrame.polynomial 1
    let X := rankOne (ratDatum F)
    scalingDiff X 0 ≠ 0 ∧ logConn X 0 ≠ 0 ∧
      (logObj X).conn.nabla (ratDeriv F 0) ≠ 0 ∧
      Nontrivial (logObj X).M ∧ tateForm ≠ 0 ∧
      ∀ (M : GlobalModel (projLinePow 1).hom) (T : TateCover), tateClass M T ≠ 0 := by
  intro F X
  let R₀ := MvPolynomial (Fin 1) ℤ
  obtain ⟨e, heh, hec⟩ := relBase_powerSeries (RQ R₀)
  let evRQ : RQ R₀ →+* ℚ :=
    (Algebra.TensorProduct.lift
      ((Int.castRingHom ℚ).comp (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ)))).toIntAlgHom
      (AlgHom.id ℤ ℚ) fun _ _ ↦ Commute.all _ _).toRingHom
  have hNontrivBQ : Nontrivial BQ(R₀) := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have := congrArg (fun z ↦ evRQ (PowerSeries.constantCoeff (e z))) h10
    simp only [map_one, map_zero] at this
    exact one_ne_zero this
  have hδ1 : (ratDatum F).δ 0 1 = 0 := by
    have hd := (ratDatum F).diff 0 1
    rw [map_one] at hd
    exact (ratDatum F).regular 0 (show (ratDatum F).c 0 • (ratDatum F).δ 0 1 =
      (ratDatum F).c 0 • 0 by rw [smul_zero, smul_eq_mul]; exact add_eq_left.mp hd.symm)
  let oneM : X.M := (1 : BQ(R₀))
  have hD1 : X.conn.D 0 oneM = oneM := by
    change (ratDatum F).γ 0 1 + (ratDatum F).δ 0 1 = 1
    rw [map_one, hδ1, add_zero]
  have hSD1 : scalingDiff X 0 oneM = ((ratDatum F).c 0 : X.M) := by
    change (ratDatum F).c 0 • X.conn.D 0 oneM = (ratDatum F).c 0
    rw [hD1]
    change (ratDatum F).c 0 * (1 : BQ(R₀)) = (ratDatum F).c 0
    exact mul_one _
  have hSDne : scalingDiff X 0 ≠ 0 := by
    intro h0
    have hc0 : (ratDatum F).c 0 • (1 : BQ(R₀)) = (ratDatum F).c 0 • (0 : BQ(R₀)) := by
      rw [smul_zero, smul_eq_mul, mul_one]
      have hv := DFunLike.congr_fun h0 oneM
      rw [hSD1] at hv
      exact hv
    exact one_ne_zero ((ratDatum F).regular 0 hc0)
  have hLCne : logConn X 0 ≠ 0 := by
    intro h0
    have hsp := logConn_spec X 0 1 oneM
    rw [h0, AddMonoidHom.zero_apply, smul_zero, zero_sub, Finset.range_one, Finset.sum_singleton] at hsp
    have hneg := (hIdeal(BQ(R₀)) ^ 2 • (⊤ : Submodule BQ(R₀) X.M)).neg_mem hsp
    have h1 : Ring.inverse (1 : BQ(R₀)) = 1 := Ring.inverse_one (BQ(R₀))
    rw [neg_neg, pow_zero, Nat.cast_one, h1, mul_one, one_smul, Function.iterate_one, hSD1] at hneg
    have hmem : (ratDatum F).c 0 ∈ hIdeal(BQ(R₀)) ^ 2 := by
      change (ratDatum F).c 0 ∈ hIdeal(BQ(R₀)) ^ 2 • (⊤ : Ideal BQ(R₀)) at hneg
      rw [smul_eq_mul, Ideal.mul_top] at hneg
      exact hneg
    have hcoeff := (sec7e2_mem_hIdeal_pow_iff e heh 2 _).mp hmem 1 (by decide)
    have het : e (ratT F 0) = PowerSeries.C (algebraMap R₀ (RQ R₀) (MvPolynomial.X 0)) := by
      rw [sec7e2_ratT_eq_constIncl, hec]
      rfl
    have hec0 : e ((ratDatum F).c 0) =
        PowerSeries.X * PowerSeries.C (algebraMap R₀ (RQ R₀) (MvPolynomial.X 0)) := by
      change e (algebraMap S BQ(R₀) h * ratT F 0) = _
      rw [map_mul, heh, het]
    rw [hec0, mul_comm, ← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow] at hcoeff
    simp only [↓reduceIte] at hcoeff
    have h10 : evRQ (algebraMap R₀ (RQ R₀) (MvPolynomial.X 0)) = 0 := by
      rw [hcoeff, map_zero]
    rw [rq_algebraMap] at h10
    change ((MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ)) (MvPolynomial.X 0) : ℤ) : ℚ) * 1 = 0 at h10
    simp only [MvPolynomial.eval_X, Int.cast_one, mul_one] at h10
    exact one_ne_zero h10
  have hNabne : (logObj X).conn.nabla (ratDeriv F 0) ≠ 0 := by
    intro h0
    apply hLCne
    ext v
    have hv := DFunLike.congr_fun h0 v
    change (∑ i : Fin 1, (ratDeriv F 0 (ratT F i)) • logConn X i v) = 0 at hv
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ratDeriv_spec F 0 0,
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), one_smul] at hv
    exact hv
  have htateForm : tateForm ≠ 0 := by
    intro h0
    have hiso_inj : ∀ {A B : ModuleCat.{0} Sh} (i : A ≅ B) (x : B), i.inv.hom x = 0 → x = 0 :=
      fun i x hx ↦ by
        have h1 := congrArg i.hom.hom hx
        rw [map_zero] at h1
        have hcomp : i.hom.hom (i.inv.hom x) = (i.inv ≫ i.hom).hom x := rfl
        rw [hcomp, Iso.inv_hom_id] at h1
        exact h1
    have hof : AdicCompletion.of (Ideal.span (Set.singleton h))
        ((constChart laurentFrame).complex.X 1)
        (fun _ ↦ algebraMap (S ⊗[ℤ] LaurentPolynomial ℤ) Ah(LaurentPolynomial ℤ)
          ((1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T (-1))) = 0 := hiso_inj _ _ h0
    have hTne : (LaurentPolynomial.T (R := ℤ) (-1)) ≠ 0 := by
      intro hT0
      have h10 : (1 : LaurentPolynomial ℤ) = 0 := by
        have := congrArg (· * LaurentPolynomial.T (R := ℤ) 1) hT0
        rw [zero_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero] at this
        exact this
      exact one_ne_zero h10
    exact sec7e2_constChart_X1_of_ne_zero laurentFrame (LaurentPolynomial.T (-1)) hTne hof
  have htateClass : ∀ (M : GlobalModel (projLinePow 1).hom) (T : TateCover), tateClass M T ≠ 0 := by
    intro M T h0
    have hinj := (tate_generator M T).1
    have h10 : (1 : Sh) = 0 := hinj (by simp only [h0, smul_zero])
    have hev := congrArg (AdicCompletion.evalOneₐ (Ideal.span (Set.singleton h))) h10
    rw [map_zero, map_one] at hev
    have hmem : (1 : S) ∈ Ideal.span {h} := Ideal.Quotient.eq_zero_iff_mem.mp hev
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have h10' := congrArg (Polynomial.eval (1 : ℤ)) hq
    simp only [Polynomial.eval_one, Polynomial.eval_mul, show h = Polynomial.X - 1 from rfl,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul] at h10'
    exact one_ne_zero h10'
  exact ⟨hSDne, hLCne, hNabne, hNontrivBQ, htateForm, htateClass⟩

/-- Paper: Complete Theorem A.7.3.6, Lemma A.7.3.7 and Proposition A.7.3.8, pp. 578, 579. Joint witness over the
polynomial base `ℤ[t]`: a relative construction with a model whose termwise reductions compute the
derived ones, with exact layer sequences and projective cohomology. -/
theorem relTowerWitness :
    let F := ZFrame.polynomial 1
    ∃ K Knat, IsRelConstruction F K ∧ CompatiblePrec K ∧ IsRelativeComplexModel F K Knat ∧
      ComputesPrec Knat ∧ LayerSequences Knat ∧ ProperProjective Knat := by
  obtain ⟨K, Knat, h1, h2, h3, h4, h5⟩ := scholze_relative_projectivity (ZFrame.polynomial 1)
  exact ⟨K, Knat, h1, h1.2.1, h2, h3, h4, h5⟩

/-- Paper: Complete Proposition A.7.2.4, p. 574. Joint witness on one functor: the Frobenius operations exist
for every prime, and the change of parameter `q ↦ q⁻¹` (`a = −1`, invertible everywhere) is a
natural automorphism, realized on charts by `constantAction`, which is not the identity. -/
theorem operationsWitness :
    ∃ (Φ : SmoothZ ⥤ IAlgebra) (D : Action), IsScholzeFunctor Φ D ∧
      ∃ c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
          DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅
            DerivedCategory.Q.obj (chartCx F),
        (∀ (p : Nat.Primes) (L : DPCompletion p), FrobeniusPart Φ c p L) ∧
        ∃ G : ∀ R : SmoothZ, IsUnit ((-1 : ℤ) : R.obj) →
            ChainAlgebra.SemilinearEnd (R := CommRingCat.of Sh) (qPow (-1))
              ((Φ ⋙ IAlgebra.presentation.functor).obj R),
          (∀ R hR I n, Function.Bijective ((G R hR).app I n)) ∧
          (∀ (R : SmoothZ) (hR : IsUnit ((-1 : ℤ) : R.obj)) {d : ℕ} (F : ZFrame d R.obj),
            OnChart (qPow (-1)) (IAlgebra.underlying.obj (Φ.obj R)) (chartCx F) (c R F)
              (fun n ↦ ⇑((G R hR).app oneI n)) (chartDeg0 F) (constantAction R (-1) hR)) ∧
          ∃ (R : SmoothZ) (hR : IsUnit ((-1 : ℤ) : R.obj)) (I : FintypeCat.{0})
            (x : (((Φ ⋙ IAlgebra.presentation.functor).obj R).level I).X 0),
            (G R hR).app I 0 x ≠ x := by
  obtain ⟨Φ, D, hScholze, c, -, hFrob, hParam⟩ := scholze_operations
  obtain ⟨G, hBij, _, hChart⟩ := hParam (-1) (by decide)
  refine ⟨Φ, D, hScholze, c, hFrob, G, hBij, hChart, ?_⟩
  by_contra hall
  push Not at hall
  let R0 : SmoothZ := zaffIncl.obj ZAff.int
  have hR0 : IsUnit ((-1 : ℤ) : R0.obj) := isUnit_one.neg
  let F0 : ZFrame 0 R0.obj := zframe_int.some
  have hId : ∀ x : (IAlgebra.underlying.obj (Φ.obj R0)).X 0,
      (G R0 hR0).app oneI 0 x = x := hall R0 hR0 oneI
  obtain ⟨hq, hqpow⟩ := Masullo.ADII.Scholze.qPow_X (-1)
  let q : Sh := algebraMap S Sh Polynomial.X
  let a : Sh := qPow (-1) q - q
  have ha_X : ∀ x : (IAlgebra.underlying.obj (Φ.obj R0)).X 0, a • x = 0 := fun x ↦ by
    dsimp only [a]
    rw [sub_smul, sub_eq_zero]
    have hsem := (G R0 hR0).semilinear oneI 0 q x
    change (G R0 hR0).app oneI 0 (q • x) = qPow (-1) q • (G R0 hR0).app oneI 0 x at hsem
    rw [hId x, hId (q • x)] at hsem
    exact hsem.symm
  have ha_H0 : ∀ z : (IAlgebra.underlying.obj (Φ.obj R0)).homology 0, a • z = 0 := by
    intro z
    have hsurj := (ModuleCat.epi_iff_surjective
      ((IAlgebra.underlying.obj (Φ.obj R0)).homologyπ 0)).mp inferInstance
    obtain ⟨y, rfl⟩ := hsurj z
    rw [← LinearMap.map_smul]
    have hy0 : a • y = 0 := by
      have hinj := (ModuleCat.mono_iff_injective
        ((IAlgebra.underlying.obj (Φ.obj R0)).iCycles 0)).mp inferInstance
      apply hinj
      rw [LinearMap.map_smul, map_zero]
      exact ha_X _
    rw [hy0, map_zero]
  let isoH : (IAlgebra.underlying.obj (Φ.obj R0)).homology 0 ≅ (chartCx F0).homology 0 :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).symm.app _ ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0).mapIso (c R0 F0) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app _
  have ha_chartH0 : ∀ w : (chartCx F0).homology 0, a • w = 0 := by
    intro w
    have hw : w = isoH.hom.hom (isoH.inv.hom w) := by
      change w = (isoH.inv ≫ isoH.hom).hom w
      rw [Iso.inv_hom_id]
      rfl
    rw [hw, ← LinearMap.map_smul, ha_H0, map_zero]
  have hf : ((chartCx F0).sc' (-1) 0 1).f = 0 := by
    have hz : IsZero ((chartCx F0).X (-1)) :=
      HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat (-1)
        (fun n hn ↦ by change (n : ℤ) = -1 at hn; omega)
    exact hz.eq_of_src _ _
  have hg : ((chartCx F0).sc' (-1) 0 1).g = 0 := by
    have hsub : Subsingleton ((chartCx F0).X 1) := by
      let iso1 := HomologicalComplex.extendXIso
        ((Masullo.ADII.ToricPresentation.hCompletion.mapHomologicalComplex
          (ComplexShape.up ℕ)).obj F0.lift.L)
        ComplexShape.embeddingUpNat (i := 1) rfl
      have hsubL : Subsingleton (F0.lift.L.X 1) :=
        ⟨fun f g ↦ funext fun e ↦ Fin.elim0 (e 0)⟩
      have hsubA : Subsingleton (AdicCompletion (Ideal.span (Set.singleton h)) (F0.lift.L.X 1)) :=
        ⟨fun x y ↦ Subtype.ext (funext fun n ↦ by
          obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
          obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 n)
          rw [← ha, ← hb, Subsingleton.elim a b])⟩
      exact ⟨fun x y ↦ by
        have h1 : iso1.hom.hom x = iso1.hom.hom y := @Subsingleton.elim _ hsubA _ _
        have h2 := congrArg iso1.inv.hom h1
        change (iso1.hom ≫ iso1.inv).hom x = (iso1.hom ≫ iso1.inv).hom y at h2
        rw [Iso.hom_inv_id] at h2
        exact h2⟩
    have hz : IsZero ((chartCx F0).X 1) := ModuleCat.isZero_iff_subsingleton.mpr hsub
    exact hz.eq_of_tgt _ _
  let iso0 : (chartCx F0).X 0 ≅ (chartCx F0).homology 0 :=
    (ShortComplex.LeftHomologyData.ofZeros ((chartCx F0).sc' (-1) 0 1) hf hg).homologyIso.symm ≪≫
      ((chartCx F0).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).symm
  have ha_X0 : ∀ x : (chartCx F0).X 0, a • x = 0 := by
    intro x
    have hx : x = iso0.inv.hom (iso0.hom.hom x) := by
      change x = (iso0.hom ≫ iso0.inv).hom x
      rw [Iso.hom_inv_id]
      rfl
    rw [hx, ← LinearMap.map_smul, ha_chartH0, map_zero]
  have hqa : q * a = -(algebraMap S Sh (h * (Polynomial.C 2 + h))) := by
    dsimp only [a, q]
    rw [mul_sub, hqpow]
    have hqqinv : algebraMap S Sh Polynomial.X * ((hq.unit ^ (-1 : ℤ) : Shˣ) : Sh) = 1 := by
      rw [zpow_neg_one]
      have h1 : (hq.unit : Sh) * ((hq.unit⁻¹ : Shˣ) : Sh) = 1 := Units.mul_inv hq.unit
      rwa [hq.unit_spec] at h1
    rw [hqqinv]
    have hX : algebraMap S Sh Polynomial.X = algebraMap S Sh h + 1 := by
      rw [← map_one (algebraMap S Sh), ← map_add]
      congr 1
      change Polynomial.X = (Polynomial.X - 1) + 1
      ring
    rw [map_mul, map_add, hX, show algebraMap S Sh (Polynomial.C 2) = 2 from by
      rw [show Polynomial.C (2 : ℤ) = (2 : S) from rfl, map_ofNat]]
    ring
  let elem0 : F0.lift.L.X 0 := fun _ ↦ (1 : Ah(R0.obj))
  have hzero : (h * (Polynomial.C 2 + h)) •
      AdicCompletion.of (Ideal.span (Set.singleton h)) (F0.lift.L.X 0) elem0 = 0 := by
    have h1 : (q * a) • chartDeg0 F0 (1 : Ah(R0.obj)) = 0 := by
      rw [mul_smul, ha_X0, smul_zero]
    rw [hqa, neg_smul, neg_eq_zero] at h1
    have hiso_inj : ∀ {A B : ModuleCat.{0} Sh} (i : A ≅ B) (r : Sh) (x : B),
        r • i.inv.hom x = 0 → r • x = 0 :=
      fun i r x hx ↦ by
        have h2 := congrArg i.hom.hom hx
        rw [LinearMap.map_smul, map_zero] at h2
        have hcomp : i.hom.hom (i.inv.hom x) = (i.inv ≫ i.hom).hom x := rfl
        rw [hcomp, Iso.inv_hom_id] at h2
        exact h2
    have h2 : algebraMap S Sh (h * (Polynomial.C 2 + h)) •
        AdicCompletion.of (Ideal.span (Set.singleton h)) (F0.lift.L.X 0) elem0 = 0 :=
      hiso_inj _ _ _ h1
    simpa only [algebraMap_smul] using h2
  have hev2 := congrArg (AdicCompletion.eval (Ideal.span (Set.singleton h)) (F0.lift.L.X 0) 2) hzero
  rw [map_zero, map_smul, AdicCompletion.eval_of, ← map_smul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hev2
  obtain ⟨eZ, heZh, _⟩ := relBase_powerSeries R0.obj
  let idx0 : Fin 0 ↪o Fin 0 := (OrderIso.refl (Fin 0)).toOrderEmbedding
  have hc1 : PowerSeries.coeff 1 (eZ (((h * (Polynomial.C 2 + h)) • elem0) idx0)) = 0 := by
    refine Submodule.smul_induction_on hev2 ?_ ?_
    · intro s hs g _
      have hs' : s ∈ Ideal.span {h} ^ 2 := hs
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs'
      obtain ⟨r, rfl⟩ := hs'
      have hsm : ((h ^ 2 * r) • g) idx0 =
          algebraMap S Ah(R0.obj) h ^ 2 * (algebraMap S Ah(R0.obj) r * g idx0) := by
        have h1 : ((h ^ 2 * r) • g) idx0 = (h ^ 2 * r) • (g idx0 : Ah(R0.obj)) := rfl
        rw [h1, Algebra.smul_def, map_mul, map_pow, mul_assoc]
      rw [hsm, map_mul, map_pow, heZh]
      have hdvd : PowerSeries.X ^ 2 ∣
          PowerSeries.X ^ 2 * eZ (algebraMap S Ah(R0.obj) r * g idx0) := dvd_mul_right _ _
      exact PowerSeries.X_pow_dvd_iff.mp hdvd 1 (by decide)
    · intro x y hx hy
      have hab : (x + y) idx0 = x idx0 + y idx0 := rfl
      rw [hab, map_add, map_add, hx, hy, add_zero]
  have hval : eZ (((h * (Polynomial.C 2 + h)) • elem0) idx0) =
      PowerSeries.X * (2 + PowerSeries.X) := by
    have hsm : ((h * (Polynomial.C 2 + h)) • elem0) idx0 =
        algebraMap S Ah(R0.obj) (h * (Polynomial.C 2 + h)) * 1 := by
      have h1 : ((h * (Polynomial.C 2 + h)) • elem0) idx0 =
          (h * (Polynomial.C 2 + h)) • (1 : Ah(R0.obj)) := rfl
      rw [h1, Algebra.smul_def]
    rw [hsm, mul_one, map_mul, map_add, show algebraMap S Ah(R0.obj) (Polynomial.C 2) = 2 from by
      rw [show Polynomial.C (2 : ℤ) = (2 : S) from rfl, map_ofNat], map_mul, map_add, map_ofNat, heZh]
  rw [hval, mul_add, map_add, show PowerSeries.X * (2 : PowerSeries R0.obj) =
      PowerSeries.C (2 : R0.obj) * PowerSeries.X ^ 1 from by rw [pow_one, mul_comm]; rfl,
    PowerSeries.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ← pow_two PowerSeries.X, PowerSeries.X_pow_dvd_iff.mp (dvd_refl (PowerSeries.X ^ 2)) 1 (by decide),
    add_zero] at hc1
  change (2 : ℤ) = 0 at hc1
  omega

section KanWitnessHelpers

open scoped ChangeOfRings

private theorem kan1903_rankZero_degree_zero {R : Type} [CommRing R] [Nontrivial R]
    (g : Chart S (S ⊗[ℤ] R) 0) : ¬ IsZero ((lComplex 2 g).X 0) := by
  let M := (Fin 0 ↪o Fin 0) → Ah(R)
  let v : M := fun _ ↦ 1
  let w : (lComplex 2 g).X 0 := (1 : Sm 2) ⊗ₜ[S, algebraMap S (Sm 2)] v
  intro hz
  have hsub := ModuleCat.subsingleton_of_isZero hz
  have hw : w = 0 := @Subsingleton.elim _ hsub _ _
  let I : Ideal S := Ideal.span {h ^ 2}
  let E := TensorProduct.quotTensorEquivQuotSMul M I
  have hw' : (1 : S ⧸ I) ⊗ₜ[S] v = 0 := hw
  have hmem := congrArg E hw'
  dsimp only [E] at hmem
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero, Submodule.Quotient.mk_eq_zero] at hmem
  obtain ⟨e, heh, _⟩ := relBase_powerSeries R
  let J : Fin 0 ↪o Fin 0 := OrderEmbedding.ofIsEmpty
  have hzero : PowerSeries.constantCoeff (e (v J)) = 0 := by
    refine Submodule.smul_induction_on hmem (fun s hs f _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hs
      have hm : ((h ^ 2 * t) • f) J = algebraMap S Ah(R) (h ^ 2 * t) * f J := by
        change (h ^ 2 * t) • f J = _
        rw [Algebra.smul_def]
      rw [hm]
      simp only [map_mul, map_pow, heh, PowerSeries.constantCoeff_X,
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    · change PowerSeries.constantCoeff (e (x J + y J)) = 0
      rw [map_add, map_add, hx, hy, add_zero]
  change PowerSeries.constantCoeff (e 1) = 0 at hzero
  rw [map_one, map_one] at hzero
  exact one_ne_zero hzero

private theorem kan1903_rankZero_nonzero {R : Type} [CommRing R] [Nontrivial R] {a : ℕ}
    (g : Chart S (S ⊗[ℤ] R) a) (ha : a = 0) :
    ¬ IsZero (DerivedCategory.Q.obj ((extZ 2).obj (lComplex 2 g))) := by
  subst a
  let K := lComplex 2 g
  have hsub : Subsingleton (g.complex.X 1) := ⟨fun x y ↦ funext fun I ↦ Fin.elim0 (I 0)⟩
  have hz1 : IsZero (K.X 1) := (ModuleCat.extendScalars (algebraMap S (Sm 2))).map_isZero
    (ModuleCat.isZero_iff_subsingleton.mpr hsub)
  have hD : K.d 0 1 = 0 := hz1.eq_of_tgt _ _
  have hI : IsIso (K.iCycles 0) := K.isIso_iCycles 0 1 (by simp) hD
  let i : K.X 0 ≅ K.homology 0 := (asIso (K.iCycles 0)).symm ≪≫ asIso (K.homologyπ 0)
  intro hz
  have hzH : IsZero (((extZ 2).obj K).homology 0) :=
    IsZero.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{0} (Sm 2)) 0).map_isZero hz)
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} (Sm 2)) 0).app _).symm
  have hK : IsZero (K.homology 0) := hzH.of_iso
    (K.extendHomologyIso ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f 0 = 0)).symm
  exact kan1903_rankZero_degree_zero g (hK.of_iso i)

end KanWitnessHelpers

/-- Paper: Complete Lemma A.7.1.5, p. 571. Joint witness: a coherent Kan model and an algebra-valued functor at
precision `h²` with the common value, whose value on the constant family of `ℤ` is nonzero. -/
theorem kanWitness :
    ∃ (Ch : Choices) (K : KanModel Ch) (_ : Coherent K)
      (Φ : ZAff ⥤ ChainAlgebra (CommRingCat.of (Sm 2))),
      common (Φ ⋙ ChainAlgebra.evaluation _) (constFamily ⋙ K.G 2) ∧
      ¬ IsZero ((qm K 2).obj (constFamily.obj ZAff.int)) := by
  classical
  let Ch₀ := Classical.choice choices_nonempty
  let R₀ := constFamily.obj ZAff.int
  let data : ∀ R : AffObj, Σ a : ℕ, Chart S R.ring a := fun R ↦
    if he : R = R₀ then he.symm ▸ ⟨0, constChart zframe_int.some⟩ else ⟨Ch₀.dim R, Ch₀.chart R⟩
  let Ch : Choices :=
    { dim := fun R ↦ (data R).1
      chart := fun R ↦ (data R).2
      pres := fun R hR ↦ by
        let := hR
        exact (FramedPresentation.exists_of_chart (data R).2).choose }
  have hd : Ch.dim R₀ = 0 := by
    simp only [Ch, data, dite_eq_left rfl]
  obtain ⟨K, ⟨H⟩⟩ := kan Ch
  obtain ⟨Φ, hΦ, _⟩ := products_kan K H 2
  refine ⟨Ch, K, H, Φ, hΦ, ?_⟩
  obtain ⟨e⟩ := qm_obj_iso K 2 R₀
  intro hz
  have hnon := kan1903_rankZero_nonzero (R := ℤ) (Ch.chart R₀) hd
  exact hnon (hz.of_iso e.symm)

/-- Paper: Complete Lemma A.7.4.2 and Proposition A.7.4.3, p. 582. Joint witness on `ℤ[x^{±1}]`: the dilation of the
unit object is a torus scaling, `x^{−1}` is the monomial change by `−1`, and the tensor square of the
unit object and the monomial dilation are nonzero. -/
theorem tensorWitness :
    let F := laurentFrame
    let X := TwObj.unit (intDatum F)
    ∃ (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
      (s : IntScaling F X.M), (∀ i v, s.G i v = X.dilation i v) ∧
      MonomialRel F laurentInvFrame hT (-1) ∧ (X.tensor X).conn.D 0 ≠ 0 ∧
      (monomialDilation F (-1) X 0) ≠ 0 := by
  intro F X
  obtain ⟨hT, hRel, _⟩ := toric_connections_witness
  obtain ⟨s, hs⟩ := sec7e2_unit_intScaling F hT
  exact ⟨hT, s, hs, hRel, sec7e2_unit_tensor_D_ne_zero F,
    sec7e2_unit_monomialDilation_neg_one_ne_zero F⟩

end Witnesses

end Masullo.ADI.Scholze
