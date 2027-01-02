module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Valuation.Integral

/-!
# Algebraic approximation in a valuation ring

Auxiliary algebra for Complete, Theorem II.3.8.4.1, pp. 211–212. The elements
approximable modulo every power of `p` by elements algebraic over `K` form a
subring. In a valuation ring with algebraically closed fraction field, this
subring contains every root in the ring of each monic polynomial over it.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open Polynomial

variable {W Ω : Type*} [CommRing W] [Field Ω] [Algebra W Ω]

/-- Each residue of `c` modulo a power of `p` has a representative in `W`
whose image in `Ω` is algebraic over `K`. -/
@[expose] def Approximable (p : ℕ) (K : Subfield Ω) (c : W) : Prop :=
  ∀ m : ℕ, ∃ b : W, IsAlgebraic K (algebraMap W Ω b) ∧ (p : W) ^ m ∣ c - b

variable {p : ℕ} {K : Subfield Ω} {c d : W}

namespace Approximable

/-- An algebraic element is its own representative at every precision. -/
theorem of_isAlgebraic (h : IsAlgebraic K (algebraMap W Ω c)) : Approximable p K c :=
  fun _ ↦ ⟨c, h, by rw [sub_self]; exact dvd_zero _⟩

/-- In particular, elements mapping into the base field are approximable. -/
theorem of_mem (h : algebraMap W Ω c ∈ K) : Approximable p K c :=
  of_isAlgebraic (isAlgebraic_algebraMap (A := Ω) (⟨_, h⟩ : K))

theorem zero (p : ℕ) (K : Subfield Ω) : Approximable p K (0 : W) :=
  of_mem (by rw [map_zero]; exact K.zero_mem)

theorem one (p : ℕ) (K : Subfield Ω) : Approximable p K (1 : W) :=
  of_mem (by rw [map_one]; exact K.one_mem)

theorem add (hc : Approximable p K c) (hd : Approximable p K d) : Approximable p K (c + d) := by
  intro m
  obtain ⟨a, ha, hca⟩ := hc m
  obtain ⟨b, hb, hdb⟩ := hd m
  refine ⟨a + b, ?_, ?_⟩
  · rw [map_add]
    exact ha.add hb
  · rw [add_sub_add_comm]
    exact dvd_add hca hdb

theorem neg (hc : Approximable p K c) : Approximable p K (-c) := by
  intro m
  obtain ⟨a, ha, hca⟩ := hc m
  refine ⟨-a, ?_, ?_⟩
  · rw [map_neg]
    exact ha.neg
  · rw [neg_sub_neg]
    exact dvd_sub_comm.mp hca

theorem sub (hc : Approximable p K c) (hd : Approximable p K d) : Approximable p K (c - d) := by
  rw [sub_eq_add_neg]
  exact hc.add hd.neg

theorem mul (hc : Approximable p K c) (hd : Approximable p K d) : Approximable p K (c * d) := by
  intro m
  obtain ⟨a, ha, hca⟩ := hc m
  obtain ⟨b, hb, hdb⟩ := hd m
  refine ⟨a * b, ?_, ?_⟩
  · rw [map_mul]
    exact ha.mul hb
  · rw [← sub_add_sub_cancel (c * d) (a * d) (a * b), ← sub_mul, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left hca d) (dvd_mul_of_dvd_right hdb a)

end Approximable

/-- The subring of elements approximable by algebraic elements of `W`. -/
@[expose] def approximableSubring (p : ℕ) (K : Subfield Ω) : Subring W where
  carrier := {c | Approximable p K c}
  zero_mem' := Approximable.zero p K
  one_mem' := Approximable.one p K
  add_mem' := Approximable.add
  neg_mem' := Approximable.neg
  mul_mem' := Approximable.mul

@[simp] theorem mem_approximableSubring : c ∈ approximableSubring p K ↔ Approximable p K c :=
  Iff.rfl

theorem Approximable.pow (hc : Approximable p K c) (n : ℕ) : Approximable p K (c ^ n) :=
  (approximableSubring (W := W) p K).pow_mem hc n

/-- A fraction with algebraic numerator and denominator approximates `c` if the
error after clearing denominators is divisible by the denominator times the
required power of `p`. The divisibility itself puts the fraction in `W`. -/
theorem Approximable.of_fraction [IsFractionRing W Ω]
    (h : ∀ m : ℕ, ∃ u v : W, IsAlgebraic K (algebraMap W Ω u) ∧
      IsAlgebraic K (algebraMap W Ω v) ∧ v ≠ 0 ∧ v * (p : W) ^ m ∣ u - v * c) :
    Approximable p K c := by
  intro m
  obtain ⟨u, v, hu, hv, hv0, a, ha⟩ := h m
  have he : u = v * (c + (p : W) ^ m * a) := by
    rw [mul_add, ← mul_assoc, ← ha, add_sub_cancel]
  refine ⟨c + (p : W) ^ m * a, ?_, ?_⟩
  · rw [he, map_mul] at hu
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective W Ω)).mpr hv0)) hv hu
  · rw [dvd_sub_comm, add_sub_cancel_left]
    exact dvd_mul_right _ _

section PolynomialApproximation

variable {F : W[X]}

/-- Keep the leading term fixed and replace the lower coefficients independently. -/
private theorem approximate_monic [Nontrivial W] (hF : F.Monic)
    (hc : ∀ i, Approximable p K (F.coeff i)) (N : ℕ) :
    ∃ G : W[X], G.Monic ∧ G.natDegree = F.natDegree ∧
      (∀ i, IsAlgebraic K (algebraMap W Ω (G.coeff i))) ∧
      ∀ i, (p : W) ^ N ∣ F.coeff i - G.coeff i := by
  classical
  let b : Fin F.natDegree → W := fun i ↦ (hc i N).choose
  let G : W[X] := X ^ F.natDegree + ofFn F.natDegree b
  have hm : G.Monic := monic_X_pow_add (ofFn_degree_lt b)
  have hd : G.natDegree = F.natDegree := by
    unfold G
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact ofFn_degree_lt b
  have hcoeff (i : ℕ) : IsAlgebraic K (algebraMap W Ω (G.coeff i)) ∧
      (p : W) ^ N ∣ F.coeff i - G.coeff i := by
    rcases lt_trichotomy i F.natDegree with hi | rfl | hi
    · simp only [G, coeff_add, coeff_X_pow, ite_eq_right hi.ne, zero_add,
        ofFn_coeff_eq_val_of_lt b hi]
      exact (hc i N).choose_spec
    · rw [hF.coeff_natDegree, ← hd, hm.coeff_natDegree, map_one, sub_self]
      exact ⟨isAlgebraic_one, dvd_zero _⟩
    · rw [coeff_eq_zero_of_natDegree_lt hi, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),
        map_zero, sub_self]
      exact ⟨isAlgebraic_zero, dvd_zero _⟩
  exact ⟨G, hm, hd, fun i ↦ (hcoeff i).1, fun i ↦ (hcoeff i).2⟩

private theorem dvd_eval_of_coeff {G : W[X]} {t : W} (ht : F.IsRoot t)
    (hd : G.natDegree = F.natDegree) {a : W} (hc : ∀ i, a ∣ F.coeff i - G.coeff i) :
    a ∣ G.eval t := by
  have he : a ∣ F.eval t - G.eval t := by
    rw [eval_eq_sum_range, eval_eq_sum_range, hd, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (hc i) _
  rw [IsRoot.def.mp ht, zero_sub, dvd_neg] at he
  exact he

private theorem algebraic_of_root {G : W[X]} {r : W} (hm : G.Monic)
    (hd : G.natDegree ≠ 0) (hc : ∀ i, IsAlgebraic K (algebraMap W Ω (G.coeff i)))
    (hr : G.IsRoot r) : IsAlgebraic K (algebraMap W Ω r) := by
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_aeval_monic_of_isIntegral_coeff (hm.map (algebraMap W Ω))
  · rwa [hm.natDegree_map]
  · rw [eval_map_apply, IsRoot.def.mp hr, map_zero]
    exact isIntegral_zero
  · intro i
    rw [coeff_map]
    exact (hc i).isIntegral

end PolynomialApproximation

section Valuation

variable [IsDomain W] [ValuationRing W]

/-- If the first factor is not divisible by `a`, then it divides `a` and
is nonzero. Cancel it to obtain the required bound on the remaining product. -/
private theorem exists_dvd_of_pow_dvd_prod {a : W} {s : Multiset W}
    (hs : s ≠ 0) (h : a ^ s.card ∣ s.prod) : ∃ x ∈ s, a ∣ x := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons x s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons] at h
    by_cases hx : a ∣ x
    · exact ⟨x, Multiset.mem_cons_self _ _, hx⟩
    by_cases h0 : s = 0
    · subst s
      rw [Multiset.card_zero, pow_zero, Multiset.prod_zero, mul_one, mul_one] at h
      exact (hx h).elim
    have hx0 : x ≠ 0 := fun e ↦ hx (e ▸ dvd_zero _)
    have hxa := (ValuationRing.dvd_total a x).resolve_left hx
    have hd := (mul_dvd_mul_iff_left hx0).mp ((mul_dvd_mul_right hxa (a ^ s.card)).trans h)
    obtain ⟨y, hy, hay⟩ := ih h0 hd
    exact ⟨y, Multiset.mem_cons_of_mem hy, hay⟩

private theorem splits_monic (Ω : Type*) [Field Ω] [Algebra W Ω] [IsFractionRing W Ω]
    [IsAlgClosed Ω] {G : W[X]} (hm : G.Monic) : G.Splits := by
  let : IsIntegrallyClosed W := (ValuationRing.integers W Ω).isIntegrallyClosed
  refine Splits.of_splits_map_of_injective (IsFractionRing.injective W Ω)
    (IsAlgClosed.splits _) fun r hr ↦ ?_
  rw [mem_roots (hm.map _).ne_zero, IsRoot.def, eval_map_algebraMap] at hr
  exact IsIntegrallyClosed.isIntegral_iff.mp ⟨G, hm, hr⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Auxiliary approximation lemma
for the generic fibre. Every root of a monic polynomial with approximable
coefficients is approximable. At precision `m` we approximate the coefficients
to precision `m * F.natDegree` and use all roots with multiplicity. -/
theorem Approximable.of_monic [IsFractionRing W Ω] [IsAlgClosed Ω] {F : W[X]} {t : W}
    (hF : F.Monic) (hc : ∀ i, Approximable p K (F.coeff i)) (ht : F.IsRoot t) :
    Approximable p K t := by
  intro m
  have hpos : 0 < F.natDegree := hF.natDegree_pos.mpr fun e ↦ by
    rw [IsRoot.def, e, eval_one] at ht
    exact one_ne_zero ht
  obtain ⟨G, hm, hd, ha, he⟩ := approximate_monic hF hc (m * F.natDegree)
  have hs := splits_monic Ω hm
  have hprod := dvd_eval_of_coeff ht hd he
  rw [pow_mul, ← hd, hs.natDegree_eq_card_roots, hs.eval_eq_prod_roots_of_monic hm] at hprod
  have hcard : 0 < G.roots.card := by rw [← hs.natDegree_eq_card_roots, hd]; exact hpos
  have hne : G.roots.map (t - ·) ≠ 0 := Multiset.card_pos.mp (by rwa [Multiset.card_map])
  obtain ⟨x, hx, hxdiv⟩ := exists_dvd_of_pow_dvd_prod hne (by rwa [Multiset.card_map])
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨r, algebraic_of_root hm (hd.trans_ne hpos.ne') ha ((mem_roots hm.ne_zero).mp hr), hxdiv⟩

/-- An integral element is approximable if the image of the coefficient ring
is approximable. This applies in particular to `approximableSubring p K`. -/
theorem Approximable.of_isIntegral [IsFractionRing W Ω] [IsAlgClosed Ω]
    {A : Type*} [CommRing A] [Algebra A W] {t : W}
    (ha : ∀ a : A, Approximable p K (algebraMap A W a)) (ht : IsIntegral A t) :
    Approximable p K t := by
  obtain ⟨F, hm, he⟩ := ht
  refine of_monic (hm.map (algebraMap A W)) (fun i ↦ ?_) ?_
  · rw [coeff_map]
    exact ha _
  · rwa [IsRoot.def, eval_map_algebraMap]

end Valuation

end Masullo.Foundations.PrismaticSite.AdicConstants
