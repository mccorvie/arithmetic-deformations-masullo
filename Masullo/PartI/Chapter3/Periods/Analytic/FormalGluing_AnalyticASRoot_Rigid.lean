module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Retract
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Ring automorphisms of the generic torus preserve the integral torus

Paper: Complete Theorem I.3.5.3.2, p. 103. Let `D = 𝒪⟨H⟩` be the completed group ring of a lattice
`H` and `E = D[1/p]`. The unit ball `D` of `E` is determined by the ring structure of `E` alone, if
`H` has an element `t` which is not divisible by `p + 1`:

* for `x` in `D` and `y` in `E` there is an `N` such that `1 + y (p^N x^j)^(p+1)` is a `(p+1)`-st
  power for all `j`, by Hensel's lemma;
* an equation `v^(p+1) = 1 + t u^(p+1)` in `E` implies that `u` is in `D`.

Hence every ring automorphism of `E` preserves `D`. No continuity or linearity is assumed. This
gives the integral control of the identification of the ring of the circle with the level zero of
the Kummer tower.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.KummerTorus

open TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped NormedField Valued nonZeroDivisors

section Hensel

/-- In a `p`-adically complete ring an element congruent to one modulo `p` is a `(p+1)`-st power. -/
private theorem exists_root {A : Type} [CommRing A] (p : ℕ)
    (hA : IsAdicComplete (Ideal.span {(p : A)}) A) (z : A) :
    ∃ a : A, a ^ (p + 1) = 1 + (p : A) * z := by
  have hz : (p : A) * z ∈ Ideal.span {(p : A)} := Ideal.mem_span_singleton.mpr ⟨z, rfl⟩
  have h := HenselianRing.is_henselian (I := Ideal.span {(p : A)})
    (Polynomial.X ^ (p + 1) - Polynomial.C (1 + (p : A) * z))
    (Polynomial.monic_X_pow_sub_C _ p.succ_ne_zero) 1
    (by
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow,
        sub_add_cancel_left]
      exact neg_mem hz)
    (by
      have e : (Polynomial.derivative (Polynomial.X ^ (p + 1) -
          Polynomial.C (1 + (p : A) * z))).eval 1 = 1 + (p : A) := by
        rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
          Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, one_pow, mul_one]
        push_cast
        ring
      have h0 : Ideal.Quotient.mk (Ideal.span {(p : A)}) (p : A) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [e, map_add, h0, add_zero, map_one]
      exact isUnit_one)
  obtain ⟨a, ha, -⟩ := h
  refine ⟨a, sub_eq_zero.mp ?_⟩
  rwa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at ha

end Hensel

section Equation
variable {E : Type} [CommRing E]

/-- The equation `v^n = 1 + T u^n` has only integral solutions `u`, if `T` becomes the `n`-th power
of `t` under an endomorphism `φ` with a retraction `r` which kills `t⁻¹`. -/
private theorem equation_bounded [IsDomain E] (w : AbsoluteValue E ℝ) {n : ℕ} (hn : 0 < n)
    (φ : E →+* E) (r : E →+ E) (hr : ∀ a x, r (φ a * x) = a * r x) (h1 : r 1 = 1)
    (hw : ∀ x, w x ≤ 1 → w (r x) ≤ 1) {ζ T t s u v : E} (hζ : IsPrimitiveRoot ζ n) (hφ : φ ζ = ζ)
    (hT : φ T = t ^ n) (hs : s * t = 1) (hs' : w s ≤ 1) (hr' : r s = 0)
    (h : v ^ n = 1 + T * u ^ n) : w u ≤ 1 := by
  have e : ∏ η ∈ Polynomial.nthRootsFinset n (1 : E), (φ v - η * (t * φ u)) = 1 := by
    rw [← hζ.pow_sub_pow_eq_prod_sub_mul _ _ hn, ← map_pow, h, map_add, map_one, map_mul, map_pow,
      hT, mul_pow]
    ring
  obtain ⟨η, hη, hle⟩ : ∃ η ∈ Polynomial.nthRootsFinset n (1 : E),
      w (φ v - η * (t * φ u)) ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hne : (Polynomial.nthRootsFinset n (1 : E)).Nonempty :=
      ⟨1, (Polynomial.mem_nthRootsFinset hn _).mpr (one_pow n)⟩
    have hlt := Finset.prod_induction_nonempty (fun η ↦ w (φ v - η * (t * φ u)))
      (fun x : ℝ ↦ 1 < x) (fun _ _ hx hy ↦ one_lt_mul_of_lt_of_le hx hy.le) hne hcon
    rw [← map_prod, e, map_one] at hlt
    exact lt_irrefl _ hlt
  have hη' : η ^ n = 1 := (Polynomial.mem_nthRootsFinset hn _).mp hη
  have hwη : w η = 1 := by
    have := congrArg w hη'
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg (w.nonneg _) hn.ne').mp this
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη'
  have hx : r (s * (φ v - ζ ^ i * (t * φ u))) = -(ζ ^ i * u) := by
    have e₁ : s * (φ v - ζ ^ i * (t * φ u)) = φ v * s - φ (ζ ^ i * u) * 1 := by
      rw [map_mul, map_pow, hφ, mul_one]
      linear_combination (-(ζ ^ i * φ u)) * hs
    rw [e₁, map_sub, hr, hr, hr', h1, mul_zero, zero_sub, mul_one]
  have h2 := hw (s * (φ v - ζ ^ i * (t * φ u))) (by
    rw [map_mul]
    exact (mul_le_mul hs' hle (w.nonneg _) zero_le_one).trans_eq (mul_one 1))
  rwa [hx, AbsoluteValue.map_neg, map_mul, hwη, one_mul] at h2

end Equation

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  (H : AddSubgroup (Fin d → ℚ))

local notation "O" => 𝒪[Cyclo.C c]
local notation "q" => (p : ℕ)
local notation "D" => Torus(q, O, H)
local notation "E" => GenericRing q D

/-- The integers of `C` contain the roots of unity of any order. -/
private theorem exists_primitive (n : ℕ) [NeZero n] : ∃ ζ : O, IsPrimitiveRoot ζ n := by
  have : CharZero c.C :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  have : NeZero (n : c.C) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot c.C n
  have h : ‖z‖ = 1 := by
    have h := congrArg norm hz.pow_eq_one
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).mp h
  exact ⟨⟨z, by exact h.le⟩, IsPrimitiveRoot.of_map_of_injective (f := (Valued.integer c.C).subtype) hz
    Subtype.val_injective⟩

/-- Multiplication by `p + 1` on the exponents. -/
private def times (n : ℕ) : H →+ H := nsmulAddMonoidHom n

private theorem times_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (times d H n) := by
  intro x y h
  have h : n • x.val = n • y.val := congrArg Subtype.val h
  exact Subtype.ext (nsmul_right_injective hn h)

/-- The monomials of the torus. -/
private def monomial (m : H) : D := algebraMap (AddMonoidAlgebra O H) _ (.single m 1)

private theorem monomial_mul (m n : H) :
    monomial c d H m * monomial c d H n = monomial c d H (m + n) := by
  rw [monomial, monomial, monomial, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

private theorem monomial_zero : monomial c d H 0 = 1 := by
  rw [monomial, ← AddMonoidAlgebra.one_def, map_one]

private theorem monomial_pow (m : H) (n : ℕ) :
    monomial c d H m ^ n = monomial c d H (n • m) := by
  rw [monomial, monomial, ← map_pow, AddMonoidAlgebra.single_pow, one_pow]

private theorem push_monomial (f : H →+ H) (m : H) :
    push q O f (monomial c d H m) = monomial c d H (f m) := by
  rw [monomial, push_of, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem pull_monomial (f : H →+ H) (hf : Function.Injective f) (m : H)
    (hm : ∀ x, f x ≠ m) : pull q O f hf (monomial c d H m) = 0 := by
  classical
  refine (pull_of q O f hf _).trans
    ((congrArg _ (AddMonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_))).trans (map_zero _))
  rw [restrictSupport_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (hm x).symm]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. **Ring endomorphisms onto the generic torus preserve
the integral torus.** Let `H` be a lattice with an element `t` not divisible by `p + 1`, let
`D = 𝒪⟨H⟩` and `E = D[1/p]`. Every surjective ring map `E → E` takes `D` to `D`. -/
theorem generic_map_range (t : H) (ht : ∀ m : H, (q + 1) • m ≠ t) (θ : E →+* E)
    (hθ : Function.Surjective θ) (x : E) (hx : x ∈ (algebraMap D E).range) :
    θ x ∈ (algebraMap D E).range := by
  obtain ⟨⟨w, -, hG, hw, -⟩, -⟩ := cycloGauss c d H
  have hreg : (q : D) ∈ D⁰ := by
    have : UniqueSums H :=
      UniqueSums.of_injective_addHom H.subtype.toAddHom Subtype.val_injective inferInstance
    exact regular _ (prime_norm c).1
  have : Nontrivial D :=
    ⟨q, 1, fun e ↦ (nonunit (R := O) (p := q) H).out (e.symm ▸ isUnit_one)⟩
  have : Nontrivial E := (away_injective E hreg).nontrivial
  have : NoZeroDivisors E := ⟨fun {x y} h ↦ by
    have h' : w x * w y = 0 := (map_mul w x y).symm.trans ((congrArg w h).trans (map_zero w))
    exact (mul_eq_zero.mp h').imp w.eq_zero.mp w.eq_zero.mp⟩
  have : IsDomain E := NoZeroDivisors.to_isDomain E
  have hinj := away_injective E hreg
  let f := times d H (q + 1)
  have hf : Function.Injective f := times_injective d H (Nat.succ_ne_zero _)
  let φ : E →+* E := localMap q E E (push q O f).toRingHom
  let r : E →+ E := localAdd q E E hreg hreg (pull q O f hf)
  obtain ⟨ζ, hζ⟩ := exists_primitive c (q + 1)
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, hy⟩ := hθ (algebraMap D E (monomial c d H t))
  obtain ⟨N, b, hb⟩ := IsLocalization.Away.surj (q : D) y
  rw [map_natCast] at hb
  have key (j : ℕ) : w ((q : E) ^ (N + 1) * θ (algebraMap D E x) ^ j) ≤ 1 := by
    obtain ⟨a, ha⟩ := exists_root q (complete q (AddMonoidAlgebra O H))
      ((q : D) ^ ((N + 1) * q) * b * x ^ (j * (q + 1)))
    refine equation_bounded w (n := q + 1) (Nat.succ_pos _) φ r
      (localAdd_mul q E E hreg hreg _ (push q O f).toRingHom (pull_mul q O f hf)) ?_ ?_
      (ζ := algebraMap D E (algebraMap O D ζ)) (T := algebraMap D E (monomial c d H t))
      (t := algebraMap D E (monomial c d H t)) (s := algebraMap D E (monomial c d H (-t)))
      (v := θ (algebraMap D E a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← map_one (algebraMap D E), localAdd_apply, pull_one]
    · intro z hz
      obtain ⟨z, rfl⟩ := (hw z).mp hz
      exact (hw _).mpr ⟨_, (localAdd_apply q E E hreg hreg _ z).symm⟩
    · refine (hζ.map_of_injective (f := algebraMap O D) ?_).map_of_injective hinj
      refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
      have h := hG (.single 0 a)
      rw [AddMonoidAlgebra.gaussNorm_single] at h
      have h0 : algebraMap (AddMonoidAlgebra O H) D (.single 0 a) = 0 :=
        (IsScalarTower.algebraMap_apply O (AddMonoidAlgebra O H) D a).symm.trans ha
      rw [h0, map_zero, map_zero] at h
      exact Subtype.ext (norm_eq_zero.mp h.symm)
    · refine (localMap_apply q E E _ _).trans (congrArg _ ?_)
      exact (push q O f).commutes ζ
    · rw [← map_pow, monomial_pow]
      exact (localMap_apply q E E _ _).trans (congrArg _ (push_monomial c d H f t))
    · rw [← map_mul, monomial_mul, neg_add_cancel, monomial_zero, map_one]
    · exact (hw _).mpr ⟨_, rfl⟩
    · rw [localAdd_apply, pull_monomial c d H f hf (-t) fun m hm ↦ ht (-m) ?_, map_zero]
      rw [smul_neg]
      exact (congrArg Neg.neg hm).trans (neg_neg t)
    · rw [← map_pow, ← map_pow, ha, ← hy]
      have e : algebraMap D E (1 + (q : D) * ((q : D) ^ ((N + 1) * q) * b * x ^ (j * (q + 1)))) =
          1 + y * ((q : E) ^ (N + 1) * algebraMap D E x ^ j) ^ (q + 1) := by
        rw [map_add, map_one, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hb]
        ring
      rw [e, map_add, map_one, map_mul, map_pow, map_mul, map_pow, map_pow, map_natCast]
  refine (hw _).mp (not_lt.mp fun hlt ↦ ?_)
  have hp0 : 0 < w ((q : E) ^ (N + 1)) := by
    refine w.pos (pow_ne_zero _ fun h ↦ nonZeroDivisors.ne_zero hreg (hinj ?_))
    rw [map_natCast, map_zero]
    exact h
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (w ((q : E) ^ (N + 1)))⁻¹ hlt
  have h := key j
  rw [map_mul, ← map_pow θ, map_pow θ, map_pow w (θ _)] at h
  have h' := mul_lt_mul_of_pos_left hj hp0
  rw [mul_inv_cancel₀ hp0.ne'] at h'
  exact absurd h (not_le.mpr h')

end Masullo.Foundations.PrismaticSite.KummerTorus
