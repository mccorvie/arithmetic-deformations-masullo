module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerPerfectoidProof_Cyclic_Imports

/-!
# Frobenius in a cyclic Kummer step

For BS Theorem 17.2, p. 118, footnote 22. This is the degree p case needed
for the tower, proved algebraically before completion. Write δ for a p²-th
root of p. Two successive changes of variable write the eigenunit as
t = r + δ^(p + 1) z with r invariant. The binomial equation for z has linear
coefficient δ times a unit modulo δ². The product of the conjugate
differences of z is δ times a unit. Each of these losses can therefore be
cancelled inside the integral closure.
-/

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Finset
open scoped nonZeroDivisors

section Approximation

variable {R : Type} [CommRing R] {p : ℕ} {d x y : R}

private def Approx (p : ℕ) (d x : R) : Prop := ∃ y, d ∣ x - y ^ p

private theorem Approx.weaken (hx : Approx p d x) {e : R} (he : e ∣ d) :
    Approx p e x := by
  obtain ⟨u, hu⟩ := hx
  exact ⟨u, he.trans hu⟩

private theorem Approx.congr (hx : Approx p d x) (h : d ∣ y - x) : Approx p d y := by
  obtain ⟨u, hu⟩ := hx
  exact ⟨u, by simpa only [sub_add_sub_cancel] using dvd_add h hu⟩

private theorem Approx.mul (hx : Approx p d x) (hy : Approx p d y) : Approx p d (x * y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨u * v, ?_⟩
  rw [mul_pow, show x * y - u ^ p * v ^ p = (x - u ^ p) * y + u ^ p * (y - v ^ p) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right hv _)

private theorem sub_pow_error (hp : p.Prime) (x y : R) :
    (p : R) ∣ x ^ p - y ^ p - (x - y) ^ p := by
  obtain ⟨w, hw⟩ := exists_add_pow_prime_eq hp (x - y) y
  rw [sub_add_cancel] at hw
  exact ⟨(x - y) * y * w, by rw [hw]; ring⟩

private theorem Approx.sub (hx : Approx p d x) (hy : Approx p d y)
    (hp : p.Prime) (hd : d ∣ (p : R)) : Approx p d (x - y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨u - v, ?_⟩
  convert dvd_add (dvd_sub hu hv) (hd.trans (sub_pow_error hp u v)) using 1
  ring

private theorem regular_factor (hr : (p : R) ∈ R⁰) (hd : d ∣ (p : R)) : d ∈ R⁰ := by
  obtain ⟨u, hu⟩ := hd
  rw [hu] at hr
  exact (mul_mem_nonZeroDivisors.mp hr).1

/-- If d x is a p-th power modulo d e, its approximate root is divisible
by a p-th root of d. Cancelling gives the required precision e for x. -/
private theorem Approx.cancel (hp : p.Prime) (hd : d ∣ (p : R)) (hr : (p : R) ∈ R⁰)
    (hs : ∀ a b : R, a ∣ (p : R) → a ^ p ∣ b ^ p → a ∣ b)
    (root : ∃ w : R, w ^ p = d) {e : R} (hx : Approx p (d * e) (d * x)) :
    Approx p e x := by
  obtain ⟨w, hw⟩ := root
  obtain ⟨y, hy⟩ := hx
  have h : w ^ p ∣ y ^ p := by
    rw [hw, ← dvd_sub_right (dvd_mul_right d x)]
    exact (dvd_mul_right d e).trans hy
  have hwp : w ∣ (p : R) := (dvd_pow_self w hp.ne_zero).trans (hw ▸ hd)
  obtain ⟨v, rfl⟩ := hs w y hwp h
  rw [mul_pow, hw, ← mul_sub, dvd_cancel_left_mem_nonZeroDivisors (regular_factor hr hd)] at hy
  exact ⟨v, hy⟩

/-- Correct one digit at a time. All mixed terms vanish at every
precision up to and including p. -/
private theorem bootstrap (hp : p.Prime) (hd : d ^ (p * p) = (p : R))
    (root : ∃ w : R, w ^ p = d) (h : ∀ x, Approx p d x) (x : R) : Approx p (p : R) x := by
  obtain ⟨w, hw⟩ := root
  suffices ∀ n ≤ p * p, ∀ z : R, Approx p (d ^ n) z by
    simpa only [hd] using this _ le_rfl x
  intro n
  induction n with
  | zero => exact fun _ z => ⟨0, by rw [pow_zero]; exact one_dvd _⟩
  | succ n ih =>
    intro hn z
    obtain ⟨a, b, hb⟩ := h z
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hn) b
    obtain ⟨e, he⟩ := exists_add_pow_prime_eq hp a (w * v)
    refine ⟨a + w * v, ?_⟩
    rw [he, mul_pow, hw, show z - (a ^ p + d * v ^ p + p * a * (w * v) * e) =
      d * (b - v ^ p) - (p : R) * a * (w * v) * e by rw [sub_eq_iff_eq_add.mp hb]; ring]
    apply dvd_sub
    · rw [pow_succ']
      exact mul_dvd_mul_left _ hv
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((pow_dvd_pow d hn).trans (dvd_of_eq hd)) _) _) _

end Approximation

section ChangeOfVariable

variable {R : Type} [CommRing R] {p : ℕ}

/-- Separate the linear term and keep a factor of p even in the remainder. -/
private theorem binomial (hp : p.Prime) (x r : R) :
    ∃ e, (x + r) ^ p = x ^ p + r ^ p + p * (x * r ^ (p - 1) + x ^ 2 * e) := by
  let f (k : ℕ) := x ^ k * r ^ (p - k) * (↑(p.choose k / p) : R)
  have h1 : 1 ∈ Ioo 0 p := mem_Ioo.mpr ⟨zero_lt_one, hp.one_lt⟩
  have h : x ^ 2 ∣ ∑ k ∈ (Ioo 0 p).erase 1, f k := by
    apply dvd_sum
    intro k hk
    obtain ⟨hn, hk'⟩ := mem_erase.mp hk
    have := (mem_Ioo.mp hk').1
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow x (by omega)) _) _
  obtain ⟨e, he⟩ := h
  have hf : f 1 = x * r ^ (p - 1) := by
    dsimp only [f]
    rw [pow_one, Nat.choose_one_right, Nat.div_self hp.pos,
      Nat.cast_one, mul_one]
  exact ⟨e, by rw [add_pow_prime_eq' hp, ← add_sum_erase _ f h1, hf, he]⟩

private theorem expansion (hp : p.Prime) {a b : R} (hab : a ^ (p - 1) * b = p)
    (z r : R) :
    ∃ e, (a * z + r) ^ p = r ^ p + a ^ p *
      (z ^ p + b * (z * r ^ (p - 1) + a * e)) := by
  obtain ⟨e, he⟩ := binomial hp (a * z) r
  have ha : (p : R) * a = a ^ p * b := by
    rw [← hab, mul_right_comm, pow_sub_one_mul hp.ne_zero]
  refine ⟨z ^ 2 * e, ?_⟩
  rw [he, mul_pow, show a * z * r ^ (p - 1) + (a * z) ^ 2 * e =
    a * (z * r ^ (p - 1) + a * (z ^ 2 * e)) by ring, ← mul_assoc, ha]
  ring

private structure Step (p : ℕ) (R : Type) [CommRing R] where
  prime : p.Prime
  reg : (p : R) ∈ R⁰
  saturated : ∀ a b : R, a ∣ (p : R) → a ^ p ∣ b ^ p → a ∣ b
  σ : R →+* R
  lift : ∀ x, σ x = x → ∃ y, σ y = y ∧ (p : R) ∣ x - y ^ p
  t : R
  unit : IsUnit t
  fixed : σ (t ^ p) = t ^ p
  δ : R
  power : δ ^ (p * p) = p
  scalar : σ δ = δ
  root : ∃ w : R, w ^ p = δ

namespace Step

variable (s : Step p R)

private theorem divides {k : ℕ} (hk : k ≤ p * p) : s.δ ^ k ∣ (p : R) :=
  (pow_dvd_pow s.δ hk).trans (dvd_of_eq s.power)

private theorem divides_one : s.δ ∣ (p : R) :=
  (dvd_pow_self _ (mul_ne_zero s.prime.ne_zero s.prime.ne_zero)).trans (dvd_of_eq s.power)

private theorem split {a : R} (ha : a ^ p ∣ (p : R)) :
    ∃ r z, s.σ r = r ∧ s.t = a * z + r := by
  obtain ⟨r, hr, hy⟩ := s.lift _ s.fixed
  have h' := ha.trans (dvd_sub hy (sub_pow_error s.prime s.t r))
  rw [sub_sub_cancel] at h'
  obtain ⟨z, hz⟩ := s.saturated a _ ((dvd_pow_self _ s.prime.ne_zero).trans ha) h'
  exact ⟨r, z, hr, sub_eq_iff_eq_add.mp hz⟩

private theorem fixed_expansion {a b z r : R} (hab : a ^ (p - 1) * b = p)
    (ha : a ∈ R⁰) (hf : s.σ a = a) (hr : s.σ r = r) (ht : s.t = a * z + r) :
    ∃ e, let u := z ^ p + b * (z * r ^ (p - 1) + a * e)
         s.σ u = u := by
  obtain ⟨e, he⟩ := expansion s.prime hab z r
  refine ⟨e, ?_⟩
  have h := s.fixed
  rw [ht, he, map_add, map_mul, map_pow, map_pow, hf, hr, add_right_inj,
    mul_cancel_left_mem_nonZeroDivisors (pow_mem ha p)] at h
  exact h

/-- The first divided equation gives a new fixed approximation to z
modulo δ, gaining a factor of δ in the approximation to t. -/
private theorem improve {a : R} (hab : a ^ (p - 1) * s.δ ^ p = p) (ha : a ∈ R⁰)
    (hf : s.σ a = a) (h : ∃ r z, s.σ r = r ∧ s.t = a * z + r) :
    ∃ r z, s.σ r = r ∧ s.t = a * s.δ * z + r := by
  obtain ⟨r, z, hr, ht⟩ := h
  obtain ⟨e, he⟩ := s.fixed_expansion hab ha hf hr ht
  obtain ⟨y, hy, hu⟩ := s.lift _ he
  have hd := s.divides (Nat.le_mul_of_pos_right p s.prime.pos)
  have hz : s.δ ^ p ∣ z ^ p - y ^ p := by
    convert dvd_sub (hd.trans hu) (dvd_mul_right (s.δ ^ p)
      (z * r ^ (p - 1) + a * e)) using 1
    ring
  have hz' := dvd_sub hz (hd.trans (sub_pow_error s.prime z y))
  rw [sub_sub_cancel] at hz'
  obtain ⟨w, hw⟩ := s.saturated s.δ _ s.divides_one hz'
  exact ⟨a * y + r, w, by rw [map_add, map_mul, hf, hy, hr],
    by rw [ht, sub_eq_iff_eq_add.mp hw]; ring⟩

private theorem second_power : (s.δ ^ (p + 1)) ^ (p - 1) * s.δ = p := by
  rw [← pow_mul, ← pow_succ, show (p + 1) * (p - 1) + 1 = p * p by
    have := s.prime.pos
    cases p with
    | zero => omega
    | succ n => rw [Nat.succ_sub_one]; ring, s.power]

private theorem coordinates : ∃ r z, s.σ r = r ∧ s.t = s.δ ^ (p + 1) * z + r := by
  have hd := s.divides (Nat.le_mul_of_pos_right p s.prime.pos)
  have h : (s.δ ^ p) ^ p = p := by rw [← pow_mul, s.power]
  rw [pow_succ]
  refine s.improve ?_ (regular_factor s.reg hd) (by rw [map_pow, s.scalar]) (s.split (dvd_of_eq h))
  rw [pow_sub_one_mul s.prime.ne_zero, h]

private theorem approx_fixed {x : R} (hx : s.σ x = x) : Approx p (p : R) x := by
  obtain ⟨y, _, hy⟩ := s.lift x hx
  exact ⟨y, hy⟩

private theorem square_dvd : s.δ ^ 2 ∣ (p : R) :=
  s.divides (s.prime.two_le.trans (Nat.le_mul_of_pos_left _ s.prime.pos))

private theorem scale_regular : s.δ ^ (p + 1) ∈ R⁰ :=
  pow_mem (regular_factor s.reg s.divides_one) _

/-- The second divided equation is fixed by σ. Subtract z^p, cancel δ,
then multiply by the fixed element r / t^p, inverse to r^(p - 1) modulo δ². -/
private theorem approx_coordinate {r z : R} (hr : s.σ r = r)
    (ht : s.t = s.δ ^ (p + 1) * z + r) : Approx p (s.δ ^ 2) z := by
  have h2 := s.prime.two_le
  have h4 := Nat.mul_le_mul h2 h2
  obtain ⟨e, he⟩ := s.fixed_expansion s.second_power s.scale_regular
    (by rw [map_pow, s.scalar]) hr ht
  have hz : Approx p (p : R) (z ^ p) := ⟨z, by rw [sub_self]; exact dvd_zero _⟩
  have h := (s.approx_fixed he).sub hz s.prime dvd_rfl
  rw [add_sub_cancel_left] at h
  have hd : s.δ * s.δ ^ 2 ∣ (p : R) := by rw [← pow_succ']; exact s.divides (by omega)
  have hz' := Approx.cancel s.prime s.divides_one s.reg s.saturated s.root (h.weaken hd)
  have hz'' : Approx p (s.δ ^ 2) (z * r ^ (p - 1)) := by
    apply hz'.congr
    rw [← sub_sub, sub_self, zero_sub, dvd_neg]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (s.unit.pow p)
  have hfu : s.σ u = u := by
    apply (s.unit.pow p).mul_right_inj.mp
    calc
      _ = s.σ (s.t ^ p * u) := by rw [map_mul, s.fixed]
      _ = _ := by rw [hu, map_one]
  have hru := (s.approx_fixed (show s.σ (r * u) = r * u by rw [map_mul, hr, hfu])).weaken
    s.square_dvd
  apply (hz''.mul hru).congr
  have htr : s.δ ^ 2 ∣ s.t - r := by
    rw [ht, add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hd' := htr.trans (sub_dvd_pow_sub_pow s.t r p)
  convert dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' z) u using 1
  rw [mul_assoc z, ← mul_assoc (r ^ _), pow_sub_one_mul s.prime.ne_zero]
  rw [mul_assoc z, sub_mul, hu]
  ring

end Step
end ChangeOfVariable

section Trace

variable {p : ℕ} {R : Type} [CommRing R] (s : Step p R)
  (f : ℕ → R →+* R)

/-- Trace a product of translated differences, one factor at a time.
The empty product gives the ordinary trace, which is fixed. The induction
uses subtraction and multiplication by z, preserving p-th powers modulo δ². -/
private theorem trace_polynomial (hf : ∀ n x, s.σ (f n x) = f (n + 1) x)
    (hper : ∀ x, f p x = f 0 x) (z : R) (hz : Approx p (s.δ ^ 2) z)
    (v : ℕ → R) (I : Finset ℕ) (x : R) :
    Approx p (s.δ ^ 2) (∑ j ∈ range p, f j x * ∏ i ∈ I, (z - f j (v i))) := by
  induction I using Finset.induction_on generalizing x with
  | empty =>
    simp only [prod_empty, mul_one]
    apply Approx.weaken _ s.square_dvd
    apply s.approx_fixed
    rw [map_sum]
    simp only [hf]
    have e := (sum_range_succ' (fun j => f j x) p).symm.trans
      (sum_range_succ (fun j => f j x) p)
    rw [hper] at e
    exact add_right_cancel e
  | @insert i I hi ih =>
    convert ((ih x).mul hz).sub (ih (x * v i)) s.prime s.square_dvd using 1
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [prod_insert hi, map_mul]
    ring

private theorem conjugate_product {z t a δ ζ : R}
    (had : a ^ (p - 1) * δ = (p : R)) (ha : a ∈ R⁰)
    (hζ : ∏ i ∈ range (p - 1), (1 - ζ ^ (i + 1)) = (p : R))
    (h : ∀ i, a * (z - f i z) = (1 - ζ ^ i) * t) :
    ∏ i ∈ range (p - 1), (z - f (i + 1) z) = δ * t ^ (p - 1) := by
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem ha (p - 1))).mp
  rw [← mul_assoc, had, ← hζ]
  simpa only [prod_mul_distrib, prod_const, card_range] using
    prod_congr (s₁ := range (p - 1)) rfl (fun i _ => h (i + 1))

/-- In the trace of the translated product, every translate except the
identity contains a zero factor. Dividing x by the unit t^(p - 1) leaves
exactly δ x in the identity summand. -/
private theorem trace_delta (hf : ∀ n x, s.σ (f n x) = f (n + 1) x)
    (hzero : ∀ x, f 0 x = x) (hper : ∀ x, f p x = x)
    (z : R) (hz : Approx p (s.δ ^ 2) z)
    (hprod : ∏ i ∈ range (p - 1), (z - f (i + 1) z) = s.δ * s.t ^ (p - 1))
    (x : R) : Approx p (s.δ ^ 2) (s.δ * x) := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (s.unit.pow (p - 1))
  have h := trace_polynomial s f hf (fun y => (hper y).trans (hzero y).symm) z hz
    (fun i => f (i + 1) z) (range (p - 1)) (x * u)
  have hadd (i j : ℕ) : f j (f i z) = f (i + j) z := by
    induction j with
    | zero => rw [hzero, Nat.add_zero]
    | succ j ih => rw [← hf, ih, hf, ← Nat.add_assoc]
  rw [sum_eq_single 0] at h
  · simp only [hzero, hprod] at h
    convert h using 1
    rw [show x * u * (s.δ * s.t ^ (p - 1)) = s.δ * x * (s.t ^ (p - 1) * u) by ring, hu, mul_one]
  · intro j hj hj0
    have := mem_range.mp hj
    rw [prod_eq_zero (i := p - j - 1) (mem_range.mpr (by omega)) _, mul_zero]
    rw [hadd, show p - j - 1 + 1 + j = p by omega, hper, sub_self]
  · exact fun h0 => (h0 (mem_range.mpr s.prime.pos)).elim

end Trace

/-- Frobenius lifts modulo p across a cyclic Kummer step. The saturation
hypothesis holds in the integral closure in any ring where p is invertible.
The scalar δ and its p-th root can both be taken in the coefficient ring. -/
public theorem cyclic_frobenius {p : ℕ} (hp : p.Prime) {R : Type} [CommRing R]
    (reg : (p : R) ∈ R⁰)
    (sat : ∀ a b : R, a ∣ (p : R) → a ^ p ∣ b ^ p → a ∣ b)
    (f : ℕ → R →+* R) (hf : ∀ n x, f 1 (f n x) = f (n + 1) x)
    (hzero : ∀ x, f 0 x = x) (hper : ∀ x, f p x = x)
    (lift : ∀ x, f 1 x = x → ∃ y, f 1 y = y ∧ (p : R) ∣ x - y ^ p)
    (δ : R) (power : δ ^ (p * p) = p) (scalar : f 1 δ = δ) (root : ∃ w : R, w ^ p = δ)
    (ζ : R) (order : ζ ^ p = 1) (product : ∏ i ∈ range (p - 1), (1 - ζ ^ (i + 1)) = (p : R))
    (t : R) (unit : IsUnit t) (eigen : ∀ n, f n t = ζ ^ n * t)
    (x : R) : ∃ y, (p : R) ∣ x - y ^ p := by
  have fixed : f 1 (t ^ p) = t ^ p := by
    rw [map_pow, eigen, pow_one, mul_pow, order, one_mul]
  let s : Step p R := ⟨hp, reg, sat, f 1, lift, t, unit, fixed, δ, power, scalar, root⟩
  obtain ⟨r, z, hr, ht⟩ := s.coordinates
  have fix (u : R) (hu : s.σ u = u) (n : ℕ) : f n u = u := by
    induction n with
    | zero => exact hzero u
    | succ n ih => rw [← hf, ih]; exact hu
  have hdiff (i : ℕ) : s.δ ^ (p + 1) * (z - f i z) = (1 - ζ ^ i) * s.t := by
    have hi : f i s.t = ζ ^ i * s.t := eigen i
    rw [ht, map_add, map_mul, map_pow, fix _ s.scalar, fix _ hr] at hi
    rw [sub_mul, one_mul, ht, ← hi]
    ring
  have hprod := conjugate_product f s.second_power s.scale_regular product hdiff
  have h := trace_delta s f hf hzero hper z (s.approx_coordinate hr ht) hprod
  apply bootstrap hp s.power s.root _ x
  intro y
  apply Approx.cancel s.prime s.divides_one s.reg s.saturated s.root
  rw [← sq]
  exact h y

end Masullo.Foundations.PrismaticSite.EnlargedKummer
