module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Hensel
import TauCeti.RingTheory.Huber.Henselian.Independence
import TauCeti.RingTheory.Huber.Henselian.Basic
import TauCeti.RingTheory.Henselian.Basic
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Localization.Integral

/-!
# Approximation of a simple root on a rational chart

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Approximate a polynomial on a rational
open by a polynomial from the ambient affinoid. Clearing denominators and adding a
small term of higher degree gives a monic equation after rescaling. Its root lies in
the same Hensel disc as the original root.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open TauCeti Huber Polynomial Filter Topology
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Complete.BettiLattices.ProperBeta

section Approximation
variable {E : Test} {p : ℕ}

private theorem small_coeffs {ι : Type} {l : Filter ι} {u : ι → E.R}
    (hu : Tendsto u l (𝓝 0)) (hp : IsPseudoUniformizer (p : E.R)) (P : E.R[X]) :
    ∀ᶠ i in l, ∃ Q : E.pair.plus[X],
      C (u i) * P = C (p : E.R) * Q.map E.pair.plus.subtype := by
  obtain ⟨v, hv⟩ := hp.isUnit.exists_right_inv
  have h : ∀ᶠ i in l, ∀ k ∈ P.support, v * u i * P.coeff k ∈ E.pair.plus := by
    refine (eventually_all_finite P.support.finite_toSet).mpr fun k _ ↦ ?_
    have ht := (hu.const_mul v).mul_const (P.coeff k)
    rw [mul_zero, zero_mul] at ht
    exact ht.eventually (E.pair.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem _))
  filter_upwards [h] with i hi
  have hm : C (v * u i) * P ∈ (mapRingHom E.pair.plus.subtype).range := by
    refine (mem_map_range _).mpr fun k ↦ ?_
    rw [coeff_C_mul]
    refine ⟨⟨_, ?_⟩, rfl⟩
    change v * u i * P.coeff k ∈ E.pair.plus
    by_cases hk : k ∈ P.support
    · exact hi k hk
    rw [notMem_support_iff.mp hk, mul_zero]
    exact zero_mem _
  obtain ⟨Q, he⟩ := hm
  change Q.map _ = _ at he
  exact ⟨Q, by rw [he, ← mul_assoc, ← C_mul, ← mul_assoc, hv, one_mul]⟩

private theorem dense_equation {A D : Type} [CommRing A] [CommRing D]
    [TopologicalSpace D] [IsTopologicalRing D] (e : A →+* D) (he : DenseRange e)
    (a : D →+* E.R) (ha : Continuous a) (hp : IsPseudoUniformizer (p : E.R))
    (F : D[X]) (x r d : E.R) :
    ∃ (H : A[X]) (Q : E.pair.plus[X]),
      C d * expansion (H.map (a.comp e)) x r =
        C d * expansion (F.map a) x r + C (p : E.R) * Q.map E.pair.plus.subtype := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨H, Q, h⟩ := hF
    obtain ⟨K, R, k⟩ := hG
    refine ⟨H + K, Q + R, ?_⟩
    simp only [Polynomial.map_add, expansion, add_comp, mul_add] at h k ⊢
    rw [h, k, add_add_add_comm]
  | monomial n b =>
    have ht : Tendsto (fun t ↦ a t - a b) (𝓝 b) (𝓝 0) := by
      simpa only [sub_self] using (ha.tendsto b).sub_const (a b)
    obtain ⟨c, Q, hQ⟩ := he.exists_mem_open
      (isOpen_interior (s := {t | ∃ Q : E.pair.plus[X],
        C (a t - a b) * (C d * (C r * X + C x) ^ n) =
          C (p : E.R) * Q.map E.pair.plus.subtype}))
      ⟨b, mem_interior_iff_mem_nhds.mpr
        (small_coeffs ht hp (C d * (C r * X + C x) ^ n))⟩ |>.imp fun _ h ↦ interior_subset h
    refine ⟨monomial n c, Q, ?_⟩
    rw [← hQ, map_sub, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, expansion, mul_comp,
      C_comp, pow_comp, X_comp, RingHom.comp_apply]
    ring

private theorem clear_equation {B : Type} [CommRing B] (s : B)
    (j : Localization.Away s →+* E.R) (H : (Localization.Away s)[X]) :
    ∃ (K : B[X]) (v : E.R), IsUnit v ∧
      H.map j = C v * K.map (j.comp (algebraMap B (Localization.Away s))) := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (Submonoid.powers s) H
  have hu := (IsLocalization.map_units (Localization.Away s)
    (⟨b, hb⟩ : Submonoid.powers s)).map j
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨IsLocalization.integerNormalization (Submonoid.powers s) H, v,
    isUnit_of_mul_isUnit_left (hv ▸ isUnit_one), ?_⟩
  rw [← Polynomial.map_map, h, ← IsScalarTower.algebraMap_smul (Localization.Away s) b H,
    smul_eq_C_mul, Polynomial.map_mul, map_C, ← mul_assoc, ← C_mul, hv, map_one, one_mul]

private theorem normalize_disc {F : E.R[X]} {x r d : E.R}
    (hp : IsPseudoUniformizer (p : E.R)) (hd : IsUnit d)
    (P Q : E.pair.plus[X]) (h1 : P.coeff 1 = 1) (h0 : (p : E.pair.plus) ∣ P.coeff 0)
    (h : C d * expansion F x r =
      P.map E.pair.plus.subtype + C (p : E.R) * Q.map E.pair.plus.subtype) :
    SimpleDisc E p F x r := by
  have : HenselianRing E.pair.plus (Ideal.span {(p : E.pair.plus)}) :=
    henselianRing_span_singleton_of_isOpen_subring E.pair.isRingOfIntegralElements.isOpen
      E.pair.isRingOfIntegralElements.le_powerBoundedSubring _ (by
        rw [Subring.coe_natCast]; exact hp.isTopologicallyNilpotent)
  let J := Ideal.span {(p : E.pair.plus)}
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := E.pair.plus) (I := J))
  let R := P + C (p : E.pair.plus) * Q
  have hu : IsUnit (R.coeff 1) := by
    apply isUnit_of_map_unit (Ideal.Quotient.mk J)
    have hz : Ideal.Quotient.mk J (p : E.pair.plus) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [show R = _ from rfl, coeff_add, coeff_C_mul, h1, map_add, map_one, map_mul,
      hz, zero_mul, add_zero]
    exact isUnit_one
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hvu : IsUnit v := isUnit_iff_exists_inv.mpr ⟨_, hv⟩
  refine ⟨v.val * d, C v * R, (hvu.map E.pair.plus.subtype).mul hd,
    by rw [coeff_C_mul, hv], ?_, ?_⟩
  · rw [coeff_C_mul, show R = _ from rfl, coeff_add, coeff_C_mul]
    exact dvd_mul_of_dvd_right (dvd_add h0 (dvd_mul_right _ _)) _
  · rw [Polynomial.map_mul, map_C, show R = _ from rfl, Polynomial.map_add,
      Polynomial.map_mul, map_C, map_natCast, ← h, ← mul_assoc, ← C_mul]
    rfl


private theorem simple_derivative {F : E.R[X]} {x r : E.R}
    (h : SimpleDisc E p F x r) : IsUnit (F.derivative.eval x) := by
  obtain ⟨d, P, _, h1, _, e⟩ := h
  have k : (P.map E.pair.plus.subtype).derivative.eval 0 = 1 := by
    rw [← taylor_coeff_one, taylor_zero, coeff_map, h1, map_one]
  rw [e, derivative_C_mul, expansion, derivative_comp, eval_mul, eval_C, eval_mul,
    eval_comp, eval_add, eval_mul, eval_X, mul_zero, zero_add, eval_C] at k
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (k ▸ isUnit_one))

private theorem make_monic {B : Type} [CommRing B] (j : B →+* E.R)
    (hpB : IsUnit (p : B)) (hp : IsPseudoUniformizer (p : E.R))
    (K : B[X]) (x r d : E.R) (hd : IsUnit d) :
    ∃ (H : B[X]) (v : E.R) (Q : E.pair.plus[X]), H.Monic ∧ IsUnit v ∧
      C v * expansion (H.map j) x r =
        C d * expansion (K.map j) x r + C (p : E.R) * Q.map E.pair.plus.subtype := by
  let n := K.natDegree + 1
  have ht : Tendsto (fun k : ℕ ↦ d * (p : E.R) ^ k) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (p : E.R) ^ k) atTop (𝓝 0) := hp.isTopologicallyNilpotent
    simpa only [mul_zero] using ht.const_mul d
  obtain ⟨k, Q, hQ⟩ := (small_coeffs ht hp ((C r * X + C x) ^ n)).exists
  obtain ⟨b, hb⟩ := (hpB.pow k).exists_right_inv
  have h : (p : E.R) ^ k * j b = 1 := by
    simpa only [map_mul, map_pow, map_natCast, map_one] using congrArg j hb
  refine ⟨X ^ n + C b * K, _, Q, monic_X_pow_add (degree_le_natDegree.trans_lt ?_),
    hd.mul (hp.isUnit.pow k), ?_⟩
  · exact_mod_cast (natDegree_C_mul_le b K).trans_lt (Nat.lt_succ_self _)
  · rw [← hQ, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C,
      expansion, add_comp, pow_comp, X_comp, C_mul_comp, mul_add, ← mul_assoc _ (C (j b)),
      ← C_mul, mul_assoc d, h, mul_one, add_comm]
    rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On a test over a rational open, a
simple root can be approximated in its Hensel disc by a simple root of a monic
polynomial from the ambient ring. -/
theorem approximate_disc {B D : Type} [CommRing B] [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D] (s : B) (e : Localization.Away s →+* D) (he : DenseRange e)
    (a : D →+* E.R) (ha : Continuous a) (hpB : IsUnit (p : B))
    (hp : IsPseudoUniformizer (p : E.R)) (F : D[X]) (x r : E.R)
    (hs : SimpleDisc E p (F.map a) x r) :
    ∃ (H : B[X]) (z : E.R), H.Monic ∧ Near E p r x z ∧
      (H.map ((a.comp e).comp (algebraMap B (Localization.Away s)))).eval z = 0 ∧
      IsUnit ((H.map ((a.comp e).comp (algebraMap B (Localization.Away s)))).derivative.eval z) := by
  obtain ⟨d, P, hd, h1, h0, hP⟩ := hs
  obtain ⟨G, Q, hQ⟩ := dense_equation e he a ha hp F x r d
  obtain ⟨K, b, hb, hK⟩ := clear_equation s (a.comp e) G
  let j := (a.comp e).comp (algebraMap B (Localization.Away s))
  obtain ⟨H, v, R, hm, hv, hR⟩ := make_monic j hpB hp K x r _ (hd.mul hb)
  have hk : C (d * b) * expansion (K.map j) x r =
      P.map E.pair.plus.subtype + C (p : E.R) * Q.map E.pair.plus.subtype := by
    rw [hK, expansion, C_mul_comp, ← mul_assoc, ← C_mul, ← hP] at hQ
    exact hQ
  have ht : SimpleDisc E p (H.map j) x r := by
    apply normalize_disc hp hv P (Q + R) h1 h0
    rw [hR, hk, Polynomial.map_add, mul_add, add_assoc]
  obtain ⟨z, ⟨hz, hn⟩, _⟩ := ht.solve hp
  exact ⟨H, z, hm, hn, hz, simple_derivative (ht.translate hp hn)⟩

end Approximation
end Masullo.Complete.BettiLattices.FormalGluing
