module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Charts
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Hensel_Imports

/-!
# The implicit equation on a small disc

The algebraic derivative is only a unit in the Tate ring. Rescale the variable
and divide by the linear coefficient before applying Hensel's lemma in the
plus ring. The condition on the rescaled equation persists under translation
inside the disc.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBeta

open Masullo.Foundations.PrismaticSite.Analytification
open TauCeti Huber Polynomial CategoryTheory Filter Topology

variable {B D : Test}

section Algebra

variable {R : Type} [CommRing R]

/-- Expansion in the coordinate z with original coordinate x + rz. -/
@[expose] def expansion (F : R[X]) (x r : R) : R[X] :=
  F.comp (C r * X + C x)

theorem expansion_map (F : R[X]) (x r : R) {S : Type} [CommRing S] (f : R →+* S) :
    (expansion F x r).map f = expansion (F.map f) (f x) (f r) := by
  rw [expansion, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, map_C,
    map_X, map_C, expansion]

private theorem coeff_scale (F : R[X]) (r : R) (k : ℕ) :
    (F.comp (C r * X)).coeff k = F.coeff k * r ^ k := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial, Finsupp.single_apply]
    by_cases h : n = k
    · subst k
      simp only [ite_true]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]

private theorem expansion_coeff (F : R[X]) (x r : R) (k : ℕ) :
    (expansion F x r).coeff k = (taylor x F).coeff k * r ^ k := by
  rw [← coeff_scale, taylor_apply, comp_assoc, add_comp, X_comp, C_comp, expansion]

end Algebra

/-- Congruence modulo the pseudouniformizer in the rescaled coordinate. -/
@[expose] def Near (B : Test) (p : ℕ) (r x y : B.R) : Prop :=
  ∃ z : B.pair.plus, y = r * ((p : B.R) * z.val) + x

theorem Near.symm {p : ℕ} {r x y : B.R} (h : Near B p r x y) : Near B p r y x := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨-z, ?_⟩
  rw [Subring.coe_neg, mul_neg, mul_neg, neg_add_cancel_left]

theorem Near.map {p : ℕ} {r x y : B.R} (h : Near B p r x y) (f : D.space ⟶ B.space) :
    Near D p ((Test.pull f).toRingHom r) ((Test.pull f).toRingHom x) ((Test.pull f).toRingHom y) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨⟨_, (Test.pull f).map_mem_plus _ z.property⟩, ?_⟩
  rw [map_add, map_mul, map_mul, map_natCast]

/-- The rescaled equation has integral coefficients, linear coefficient
one and constant coefficient divisible by the pseudouniformizer. -/
@[expose] def SimpleDisc (B : Test) (p : ℕ) (F : B.R[X]) (x r : B.R) : Prop :=
  ∃ (d : B.R) (P : B.pair.plus[X]), IsUnit d ∧ P.coeff 1 = 1 ∧
    (p : B.pair.plus) ∣ P.coeff 0 ∧ P.map B.pair.plus.subtype = C d * expansion F x r

section Simple

variable {p : ℕ} {F : B.R[X]} {x y r : B.R}

private theorem henselian (hp : IsPseudoUniformizer (p : B.R)) :
    HenselianRing B.pair.plus (Ideal.span {(p : B.pair.plus)}) :=
  henselianRing_span_singleton_of_isOpen_subring B.pair.isRingOfIntegralElements.isOpen
    B.pair.isRingOfIntegralElements.le_powerBoundedSubring _ (by
      rw [Subring.coe_natCast]; exact hp.isTopologicallyNilpotent)

theorem SimpleDisc.map (h : SimpleDisc B p F x r) (f : D.space ⟶ B.space) :
    let t := (Test.pull f).toRingHom
    SimpleDisc D p (F.map t) (t x) (t r) := by
  obtain ⟨d, P, hd, h1, h0, he⟩ := h
  let t := (Test.pull f).toRingHom
  let l : B.pair.plus →+* D.pair.plus := (t.comp B.pair.plus.subtype).codRestrict _
    (fun a => (Test.pull f).map_mem_plus _ a.property)
  refine ⟨t d, P.map l, hd.map _, by rw [coeff_map, h1, map_one], ?_, ?_⟩
  · rw [coeff_map, ← map_natCast l]
    exact map_dvd _ h0
  · have eq : D.pair.plus.subtype.comp l = t.comp B.pair.plus.subtype := rfl
    rw [Polynomial.map_map, eq, ← Polynomial.map_map, he, Polynomial.map_mul, map_C, expansion_map]

theorem SimpleDisc.solve (h : SimpleDisc B p F x r) (hp : IsPseudoUniformizer (p : B.R)) :
    ∃! y : B.R, F.eval y = 0 ∧ Near B p r x y := by
  obtain ⟨d, P, hd, h1, h0, he⟩ := h
  have := henselian (B := B) hp
  let J := Ideal.span {(p : B.pair.plus)}
  have h₁ : P.eval 0 ∈ J := by rw [← coeff_zero_eq_eval_zero]; exact Ideal.mem_span_singleton.mpr h0
  have h₂ : P.derivative.eval 0 = 1 := by rw [← taylor_coeff_one, taylor_zero, h1]
  obtain ⟨a, ⟨ha, ha'⟩, hu⟩ := Polynomial.existsUnique_isRoot_sub_mem P h₁
    (by rw [h₂, map_one]; exact isUnit_one)
  have eq (z : B.pair.plus) : P.IsRoot z ↔ F.eval (r * z.val + x) = 0 := by
    have hin : Function.Injective B.pair.plus.subtype := fun _ _ e => Subtype.ext e
    rw [Polynomial.IsRoot, ← hin.eq_iff, ← eval_map_apply, he, eval_mul, eval_C,
      expansion, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, map_zero]
    exact hd.mul_right_eq_zero
  refine ⟨_, ⟨(eq a).mp ha, ?_⟩, ?_⟩
  · rw [sub_zero] at ha'
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ha'
    exact ⟨z, by rw [hz, Subring.coe_mul, Subring.coe_natCast]⟩
  · rintro _ ⟨hy, z, rfl⟩
    have hz : (p : B.pair.plus) * z = a :=
      hu _ ⟨(eq _).mpr (by rw [Subring.coe_mul, Subring.coe_natCast]; exact hy),
        by rw [sub_zero]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
    rw [← hz, Subring.coe_mul, Subring.coe_natCast]

theorem SimpleDisc.translate (h : SimpleDisc B p F x r) (hp : IsPseudoUniformizer (p : B.R))
    (hy : Near B p r x y) : SimpleDisc B p F y r := by
  obtain ⟨d, P, hd, h1, h0, he⟩ := h
  obtain ⟨z, rfl⟩ := hy
  let w := (p : B.pair.plus) * z
  let J := Ideal.span {(p : B.pair.plus)}
  let q := Ideal.Quotient.mk J
  have := henselian (B := B) hp
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := B.pair.plus) (I := J))
  have hw : q w = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have ht (k : ℕ) : q ((taylor w P).coeff k) = q (P.coeff k) := by
    rw [← coeff_map, map_taylor, hw, taylor_zero, coeff_map]
  have hu : IsUnit ((taylor w P).coeff 1) :=
    isUnit_of_map_unit q _ (by rw [ht, h1, map_one]; exact isUnit_one)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
  have hv' : IsUnit v := isUnit_iff_exists_inv.mpr ⟨_, hv⟩
  refine ⟨v.val * d, C v * taylor w P, (hv'.map B.pair.plus.subtype).mul hd, ?_, ?_, ?_⟩
  · rw [coeff_C_mul, hv]
  · rw [coeff_C_mul]
    apply dvd_mul_of_dvd_right
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [ht]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h0)
  · rw [Polynomial.map_mul, map_C, map_taylor, he, taylor_mul, taylor_C, ← mul_assoc,
      ← C_mul, expansion, taylor_apply, comp_assoc, add_comp, mul_comp, C_comp, X_comp,
      C_comp, mul_add, add_assoc, ← C_mul, ← C_add]
    simp only [Subring.subtype_apply, w, Subring.coe_mul, Subring.coe_natCast, expansion]

theorem SimpleDisc.perturb (h : SimpleDisc B p F x r) (hp : IsPseudoUniformizer (p : B.R)) :
    ∀ᶠ m : ℕ in atTop, SimpleDisc B p (F - C ((p : B.R) ^ m)) x r := by
  obtain ⟨d, P, hd, h1, h0, he⟩ := h
  have ht : Tendsto (fun n : ℕ => (p : B.R) ^ n) atTop (𝓝 0) :=
    hp.isTopologicallyNilpotent
  have h := ht.const_mul d
  rw [mul_zero] at h
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h.eventually
    (B.pair.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem B.pair.plus)))
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  let w : B.pair.plus := ⟨_, hn (n + l) (Nat.le_add_right _ _)⟩
  refine ⟨d, P - C ((p : B.pair.plus) * w), hd, ?_, ?_, ?_⟩
  · rw [coeff_sub, coeff_C_of_ne_zero one_ne_zero, sub_zero, h1]
  · rw [coeff_sub, coeff_C_zero]
    exact dvd_sub h0 (dvd_mul_right _ _)
  · rw [Polynomial.map_sub, he, map_C, map_mul, map_natCast, expansion, expansion, sub_comp,
      C_comp, mul_sub, ← C_mul, show n + 1 + l = n + l + 1 by omega, pow_succ,
      ← mul_assoc, mul_comm _ (p : B.R)]
    rfl

theorem simpleDisc_of_coeffs {d : B.R} (hd : IsUnit d)
    (h1 : d * (expansion F x r).coeff 1 = 1)
    (h0 : ∃ z : B.pair.plus, d * (expansion F x r).coeff 0 = (p : B.R) * z.val)
    (hc : ∀ k, d * (expansion F x r).coeff k ∈ B.pair.plus) :
    SimpleDisc B p F x r := by
  have hm : C d * expansion F x r ∈ (mapRingHom B.pair.plus.subtype).range := by
    refine (mem_map_range _).mpr fun k => ?_
    rw [coeff_C_mul]
    exact ⟨⟨_, hc k⟩, rfl⟩
  obtain ⟨P, he⟩ := hm
  change P.map B.pair.plus.subtype = _ at he
  have eq (k : ℕ) : B.pair.plus.subtype (P.coeff k) = d * (expansion F x r).coeff k := by
    rw [← coeff_map, he, coeff_C_mul]
  refine ⟨d, P, hd, Subtype.ext ((eq 1).trans h1), ?_, he⟩
  obtain ⟨z, hz⟩ := h0
  exact ⟨z, Subtype.ext (by rw [Subring.coe_mul, Subring.coe_natCast]; exact (eq 0).trans hz)⟩

/-- A simple root in the Tate ring gives an integral implicit equation
on a sufficiently small disc. -/
theorem simpleDisc_exists (hp : IsPseudoUniformizer (p : B.R)) (hx : F.eval x = 0)
    (hu : IsUnit (F.derivative.eval x)) :
    ∃ m : ℕ, SimpleDisc B p F x ((p : B.R) ^ m) := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
  let G := taylor x F
  have he : ∀ᶠ m : ℕ in atTop, ∀ k ∈ G.support, (p : B.R) ^ m * (v * G.coeff k) ∈
      B.pair.plus := by
    apply (eventually_all_finite G.support.finite_toSet).mpr
    intro k _
    have ht : Tendsto (fun n : ℕ => (p : B.R) ^ n) atTop (𝓝 0) :=
      hp.isTopologicallyNilpotent
    have h := ht.mul_const (v * G.coeff k)
    rw [zero_mul] at h
    exact h.eventually (B.pair.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem B.pair.plus))
  obtain ⟨m, hm⟩ := he.exists
  let a := (p : B.R) ^ m
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp (hp.isUnit.pow m)
  have hba : b * a = 1 := hb
  have h₁ : v * b * (expansion F x a).coeff 1 = 1 := by
    rw [expansion_coeff, taylor_coeff_one, pow_one, mul_mul_mul_comm, hv, hba, one_mul]
  have h₀ : v * b * (expansion F x a).coeff 0 = 0 := by
    rw [expansion_coeff, taylor_coeff_zero, hx, zero_mul, mul_zero]
  refine ⟨m, simpleDisc_of_coeffs (isUnit_of_mul_isUnit_left (h₁ ▸ isUnit_one)) h₁
    ⟨0, by rw [h₀, Subring.coe_zero, mul_zero]⟩ ?_⟩
  intro k
  change v * b * (expansion F x a).coeff k ∈ B.pair.plus
  match k with
  | 0 => rw [h₀]; exact zero_mem _
  | 1 => rw [h₁]; exact one_mem _
  | k + 2 =>
    rw [expansion_coeff, pow_succ, mul_mul_mul_comm, ← mul_assoc b, mul_comm b, mul_assoc _ b]
    have hk : a * (v * G.coeff (k + 2)) ∈ B.pair.plus := by
      by_cases h : k + 2 ∈ G.support
      · exact hm _ h
      · rw [notMem_support_iff.mp h, mul_zero, mul_zero]; exact zero_mem _
    rw [hba, mul_one, pow_succ, mul_comm (a ^ k), ← mul_assoc, mul_comm _ a]
    have hp' : (p : B.R) ∈ B.pair.plus := by
      simpa only [Subring.coe_natCast] using (p : B.pair.plus).property
    exact mul_mem hk (pow_mem (pow_mem hp' m) k)

end Simple

end Masullo.Complete.BettiLattices.ProperBeta
