module

public import Masullo.PartIV.Chapter1.LocalChartWeights
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Masullo.PartIV.Chapter1.LocalCompletionRestriction_Gauss_Imports

/-! Complete IV.1.6.4, pp. 393–394. Geometric bands as Gauss completions.

We use the same radius ρ = |π| for the parameter on all charts, raising the
coefficient norm to the N-th power on U_N. Reduction then has norm at most
one, and every zero-preserving section on coefficients is nonexpanding. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand

open TauCeti LocalChart AddMonoidAlgebra UniformSpace

universe u

/-- A coefficient norm, with values in the closed unit interval. -/
structure Weight (R : Type u) [CommRing R] where
  v : R → ℝ
  zero : v 0 = 0
  pos : ∀ x, x ≠ 0 → 0 < v x
  one : v 1 = 1
  mul : ∀ x y, v (x * y) = v x * v y
  add : ∀ x y, v (x + y) ≤ max (v x) (v y)
  neg : ∀ x, v (-x) = v x
  bound : ∀ x, v x ≤ 1

/-- The radius of the topologically nilpotent parameter. -/
structure Radius where
  val : ℝ
  pos : 0 < val
  lt : val < 1

variable {R : Type u} [CommRing R] {p : ℕ} (w : Weight R) (r : Radius)

theorem Weight.nonneg (x : R) : 0 ≤ w.v x := by
  by_cases h : x = 0
  · rw [h, w.zero]
  exact (w.pos x h).le

/-- Size of a monomial on a band. -/
@[expose] def term (i : exponents p) (a : R) : ℝ :=
  w.v a * r.val ^ (i.val : ℝ)

private theorem term_nn (i : exponents p) (a : R) : 0 ≤ term w r i a :=
  mul_nonneg (w.nonneg a) (Real.rpow_nonneg r.pos.le _)

private theorem term_pos (i : exponents p) (a : R) (ha : a ≠ 0) : 0 < term w r i a :=
  mul_pos (w.pos a ha) (Real.rpow_pos_of_pos r.pos _)

theorem term_zero (i : exponents p) : term w r i 0 = 0 := by
  rw [term, w.zero, zero_mul]

private theorem term_add (i : exponents p) (a b : R) :
    term w r i (a + b) ≤ max (term w r i a) (term w r i b) := by
  simp only [term]
  rw [← max_mul_of_nonneg _ _ (Real.rpow_nonneg r.pos.le _)]
  exact mul_le_mul_of_nonneg_right (w.add a b) (Real.rpow_nonneg r.pos.le _)

theorem term_mul (i j : exponents p) (a b : R) :
    term w r (i + j) (a * b) = term w r i a * term w r j b := by
  rw [term, term, term, w.mul, AddSubgroup.coe_add, Rat.cast_add, Real.rpow_add r.pos, mul_mul_mul_comm]

section Gauss

local notation "P" => AddMonoidAlgebra R (exponents p)

/-- The maximum includes the zero exponent even for the zero polynomial. -/
def gauss (x : P) : ℝ :=
  (insert 0 x.coeff.support).sup' (Finset.insert_nonempty _ _) fun i ↦ term w r i (x.coeff i)

private theorem gauss_attained (x : P) :
    ∃ i, gauss w r x = term w r i (x.coeff i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty 0 x.coeff.support)
    (fun i ↦ term w r i (x.coeff i))
  exact ⟨i, hi⟩

private theorem gauss_nn (x : P) : 0 ≤ gauss w r x := by
  obtain ⟨i, hi⟩ := gauss_attained w r x
  exact hi ▸ term_nn w r i (x.coeff i)

theorem term_le (x : P) (i : exponents p) : term w r i (x.coeff i) ≤ gauss w r x := by
  by_cases h : x.coeff i = 0
  · rw [h, term_zero]
    exact gauss_nn w r x
  exact Finset.le_sup' (f := fun j ↦ term w r j (x.coeff j))
    (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr h))

theorem gauss_le (x : P) {c : ℝ} (h : ∀ i, term w r i (x.coeff i) ≤ c) :
    gauss w r x ≤ c := Finset.sup'_le _ _ fun i _ ↦ h i

private theorem gauss_single (i : exponents p) (a : R) :
    gauss w r (single i a) = term w r i a := by
  refine le_antisymm (gauss_le w r _ ?_) ?_
  · intro j
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst j
      exact le_rfl
    · rw [term_zero]
      exact term_nn _ _ _ _
  · simpa only [coeff_single, Finsupp.single_eq_same] using term_le w r (single i a) i

private theorem gauss_zero : gauss w r (0 : P) = 0 :=
  le_antisymm (gauss_le w r _ fun i ↦ (term_zero w r i).le) (gauss_nn _ _ _)

private theorem gauss_one : gauss w r (1 : P) = 1 := by
  rw [show (1 : P) = single 0 1 from rfl, gauss_single, term, w.one, AddSubgroup.coe_zero,
    Rat.cast_zero, Real.rpow_zero, mul_one]

private theorem gauss_add (x y : P) :
    gauss w r (x + y) ≤ max (gauss w r x) (gauss w r y) := by
  refine gauss_le w r _ fun i ↦ ?_
  rw [coeff_add, Finsupp.add_apply]
  exact (term_add w r i _ _).trans (max_le_max (term_le w r x i) (term_le w r y i))

private theorem gauss_neg (x : P) : gauss w r (-x) = gauss w r x := by
  have h (y : P) : gauss w r (-y) ≤ gauss w r y := by
    refine gauss_le w r _ fun i ↦ ?_
    rw [coeff_neg, Finsupp.neg_apply, term, w.neg]
    exact term_le _ _ _ _
  exact le_antisymm (h x) (by simpa only [neg_neg] using h (-x))

private theorem gauss_pos (x : P) (hx : x ≠ 0) : 0 < gauss w r x := by
  have h : ∃ i, x.coeff i ≠ 0 := by
    by_contra! h
    exact hx (AddMonoidAlgebra.ext (Finsupp.ext h))
  obtain ⟨i, hi⟩ := h
  exact (term_pos w r i _ hi).trans_le (term_le w r x i)

/-- Among all terms of maximal size take the last exponent. -/
private theorem last_term (x : P) (hx : x ≠ 0) :
    ∃ i ∈ x.coeff.support, term w r i (x.coeff i) = gauss w r x ∧
      ∀ j, i < j → term w r j (x.coeff j) < gauss w r x := by
  classical
  have hp := gauss_pos w r x hx
  let s := x.coeff.support.filter (fun i ↦ term w r i (x.coeff i) = gauss w r x)
  have hs (i) (hi : term w r i (x.coeff i) = gauss w r x) : i ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, hi⟩
    intro hz
    rw [hz, term_zero] at hi
    exact hp.ne hi
  obtain ⟨i, hi⟩ := gauss_attained w r x
  have hn : s.Nonempty := ⟨i, hs i hi.symm⟩
  have h := Finset.mem_filter.mp (s.max'_mem hn)
  exact ⟨_, h.1, h.2, fun j hj ↦ (term_le w r x j).lt_of_ne fun he ↦
    hj.not_ge (Finset.le_max' _ _ (hs j he))⟩

private theorem term_sum {ι : Type*} (k : exponents p) (f : ι → R) (s : Finset ι)
    {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, term w r k (f i) < c) :
    term w r k (∑ i ∈ s, f i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty, term_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (term_add w r k _ _).trans_lt (max_lt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private theorem product_term (x y : P) (k i : exponents p) :
    term w r k (x.coeff i * y.coeff (-i + k)) =
    term w r i (x.coeff i) * term w r (-i + k) (y.coeff (-i + k)) := by
  rw [← term_mul, add_neg_cancel_left]

private theorem gauss_mul_le (x y : P) : gauss w r (x * y) ≤ gauss w r x * gauss w r y := by
  refine gauss_le w r _ fun k ↦ le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rw [coeff_mul_apply_left, Finsupp.sum]
  exact (term_sum w r k _ _ ((mul_nonneg (gauss_nn w r x) (gauss_nn w r y)).trans_lt hc)
    fun i _ ↦ by
      rw [product_term]
      exact (mul_le_mul (term_le w r x i) (term_le w r y _) (term_nn w r _ _) (gauss_nn w r x)).trans_lt hc).le

/-- At the sum of the two last maximal exponents there is a unique
summand of maximal size in the convolution. -/
private theorem gauss_mul (x y : P) : gauss w r (x * y) = gauss w r x * gauss w r y := by
  classical
  by_cases hx : x = 0
  · rw [hx, zero_mul, gauss_zero, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, gauss_zero, mul_zero]
  obtain ⟨i, hi, ei, li⟩ := last_term w r x hx
  obtain ⟨j, _, ej, lj⟩ := last_term w r y hy
  let k := i + j
  let f (a : exponents p) := x.coeff a * y.coeff (-a + k)
  have hp := gauss_pos w r x hx
  have hq := gauss_pos w r y hy
  have hl : term w r k (f i) = gauss w r x * gauss w r y := by
    simp only [f, k, neg_add_cancel_left, term_mul, ei, ej]
  have hs : term w r k (∑ a ∈ x.coeff.support.erase i, f a) < gauss w r x * gauss w r y := by
    apply term_sum w r _ _ _ (mul_pos hp hq)
    intro a ha
    dsimp only [f]
    rw [product_term]
    rcases (Finset.mem_erase.mp ha).1.lt_or_gt with h | h
    · have h' : j < -a + k := by
        rw [lt_neg_add_iff_add_lt]
        exact add_lt_add_left h _
      exact (mul_le_mul_of_nonneg_right (term_le w r x a) (term_nn w r _ _)).trans_lt
        (mul_lt_mul_of_pos_left (lj _ h') hp)
    · exact (mul_le_mul_of_nonneg_left (term_le w r y _) (term_nn w r _ _)).trans_lt
        (mul_lt_mul_of_pos_right (li _ h) hq)
  refine le_antisymm (gauss_mul_le w r x y) (le_trans ?_ (term_le w r (x * y) k))
  rw [coeff_mul_apply_left, Finsupp.sum]
  let z := ∑ a ∈ x.coeff.support.erase i, f a
  have he : (∑ a ∈ x.coeff.support, f a) + -z = f i := by
    rw [← Finset.add_sum_erase _ f hi, add_neg_cancel_right]
  have h := term_add w r k (∑ a ∈ x.coeff.support, f a) (-z)
  rw [he, hl, show term w r k (-z) = term w r k z by rw [term, w.neg]; rfl] at h
  exact (le_max_iff.mp h).resolve_right hs.not_ge

end Gauss

/-- Completion of the Laurent polynomials in the weighted Gauss norm. -/
structure Model (p : ℕ) where
  A : Type u
  [ring : NormedCommRing A]
  [complete : CompleteSpace A]
  [ultra : IsUltrametricDist A]
  [one : NormOneClass A]
  [mul : NormMulClass A]
  poly : AddMonoidAlgebra R (exponents p) →+* A
  dense : DenseRange poly
  size : ∀ x, ‖poly x‖ = gauss w r x

attribute [instance] Model.ring Model.complete Model.ultra Model.one Model.mul

private def polyNorm (p : ℕ) : RingNorm (AddMonoidAlgebra R (exponents p)) where
  toFun := gauss w r
  map_zero' := gauss_zero w r
  add_le' x y := (gauss_add w r x y).trans (max_le_add_of_nonneg (gauss_nn w r x) (gauss_nn w r y))
  neg' := gauss_neg w r
  mul_le' := gauss_mul_le w r
  eq_zero_of_map_eq_zero' x hx := by_contra fun hn ↦ (gauss_pos w r x hn).ne' hx

@[instance_reducible] private def polyRing (p : ℕ) : NormedCommRing (AddMonoidAlgebra R (exponents p)) where
  __ := (polyNorm w r p).toNormedRing
  mul_comm := mul_comm

open Completion in
/-- Complete the polynomial ring, extending multiplicativity by continuity. -/
theorem model_exists (p : ℕ) : Nonempty (Model w r p) := by
  let P := AddMonoidAlgebra R (exponents p)
  let : NormedCommRing P := polyRing w r p
  have : IsUltrametricDist P :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (gauss_add w r)
  have ho : ‖(1 : P)‖ = 1 := gauss_one w r
  have : NormOneClass (Completion P) := ⟨by rw [← coe_one, norm_coe, ho]⟩
  have : NormMulClass (Completion P) := by
    constructor
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x y =>
      rw [← coe_mul, norm_coe, norm_coe, norm_coe]
      exact gauss_mul w r x y
  exact ⟨{ A := Completion P
           poly := coeRingHom (α := P)
           dense := denseRange_coe
           size := norm_coe }⟩

namespace Model

variable {w r} (L : Model w r p)

private theorem single_size (i : exponents p) (a : R) :
    ‖L.poly (single i a)‖ = term w r i a := (L.size _).trans (gauss_single w r i a)

theorem coeff_size (a : R) : ‖L.poly (single 0 a)‖ = w.v a := by
  rw [single_size, term, AddSubgroup.coe_zero, Rat.cast_zero, Real.rpow_zero, mul_one]

theorem root_size : ‖L.poly (single (rootIndex p 0) 1)‖ = r.val := by
  simp only [single_size, term, w.one, rootIndex, pow_zero, inv_one, Rat.cast_one, Real.rpow_one,
    one_mul]

theorem single_unit (i : exponents p) : IsUnit (L.poly (single i 1)) := by
  apply IsUnit.map
  exact IsUnit.of_mul_eq_one (single (-i) 1) (by rw [single_mul_single, add_neg_cancel, one_mul]; rfl)

theorem parameter : Huber.IsPseudoUniformizer (L.poly (single (rootIndex p 0) 1)) :=
  .of_norm_lt_one (L.single_unit _) (L.root_size.trans_lt r.lt)

theorem pow_mul : IsPowMul (‖·‖ : L.A → ℝ) := fun x n _ ↦ norm_pow x n

/-- Multiplicativity excludes zero divisors, also after completion. -/
theorem domain : IsDomain L.A := by
  have : Nontrivial L.A := ⟨0, 1, fun h ↦ by
    have hh := congrArg norm h
    rw [norm_zero, norm_one] at hh
    exact zero_ne_one hh⟩
  exact NoZeroDivisors.to_isDomain _

variable {B : Type u} [CommRing B]

/-- Equip the completion with its full ring of power-bounded elements. -/
@[expose] def test (f : B →+* R) : UniformTateTest B := by
  letI : Huber.IsTateRing L.A := Huber.IsTateRing.of_isUnit_norm_lt_one
    (L.single_unit (rootIndex p 0)) (L.root_size.trans_lt r.lt)
  letI : Huber.IsUniform L.A := Huber.IsUniform.of_isPowMul L.parameter L.pow_mul
  exact { carrier := L.A
          plus := Huber.powerBoundedSubring _
          isOpen_plus := Huber.isOpen_powerBoundedSubring _
          le_powerBounded := le_rfl
          isIntegrallyClosed_plus := fun _ hx ↦ Huber.mem_powerBoundedSubring.mpr
            (Huber.isPowerBounded_of_isIntegral hx)
          algebraMapB := (L.poly.comp singleZeroRingHom).comp f
          map_mem_plus := fun b ↦ Huber.mem_powerBoundedSubring.mpr
            (Huber.IsPowerBounded.of_norm_le_one ((L.coeff_size (f b)).trans_le (w.bound _))) }

theorem plus (f : B →+* R) (x : L.A) : x ∈ (L.test f).plus ↔ ‖x‖ ≤ 1 :=
  Huber.mem_powerBoundedSubring.trans (L.parameter.isPowerBounded_iff_norm_le_one L.pow_mul)

local notation "P" => AddMonoidAlgebra R (exponents p)

/-- Continuous homomorphisms are determined by the Laurent monomials. -/
theorem ext {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    {f g : L.A →+* S} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i a, f (L.poly (single i a)) = g (L.poly (single i a))) : f = g := by
  have he : f.comp L.poly = g.comp L.poly := by
    apply RingHom.ext
    intro x
    rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ h _ _
  exact RingHom.ext fun x ↦ L.dense.induction_on x (isClosed_eq hf hg)
    (fun y ↦ RingHom.congr_fun he y)

private theorem bounded (S : UniformTateTest B) (f : P →+* S.carrier)
    (hf : ∀ i a, term w r i a ≤ 1 → f (single i a) ∈ S.plus)
    (x : P) (hx : gauss w r x ≤ 1) : f x ∈ S.plus := by
  rw [← sum_coeff_single x, Finsupp.sum, map_sum]
  exact S.plus.sum_mem fun i _ ↦ hf _ _ ((term_le w r x i).trans hx)

private theorem cont (S : UniformTateTest B) (f : P →+* S.carrier)
    (hf : ∀ i a, term w r i a ≤ 1 → f (single i a) ∈ S.plus)
    (ht : IsTopologicallyNilpotent (f (single (rootIndex p 0) 1))) :
    let := polyRing w r p
    UniformContinuous f := by
  let : NormedCommRing P := polyRing w r p
  apply uniformContinuous_of_continuousAt_zero
  intro U hU
  rw [map_zero] at hU
  have hb := Huber.IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset ht hU
  let t : P := single (rootIndex p 0) 1
  have hu : IsUnit t :=
    IsUnit.of_mul_eq_one (single (-rootIndex p 0) 1) (by rw [single_mul_single, add_neg_cancel, one_mul]; rfl)
  have he : gauss w r t = r.val := by
    simp only [t, gauss_single, term, w.one, rootIndex, pow_zero, inv_one, Rat.cast_one,
      Real.rpow_one, one_mul]
  have hn' : gauss w r (t ^ n) = r.val ^ n := by
    clear hn
    induction n with
    | zero => rw [pow_zero, gauss_one, pow_zero]
    | succ n ih => rw [pow_succ, gauss_mul, ih, he, pow_succ]
  refine Filter.mem_map.mpr (Metric.mem_nhds_iff.mpr ⟨r.val ^ n, pow_pos r.pos n, ?_⟩)
  intro x hx
  have hx' : gauss w r x < r.val ^ n := mem_ball_zero_iff.mp hx
  obtain ⟨y, hy⟩ := ((hu.pow n).dvd : t ^ n ∣ x)
  rw [hy, gauss_mul, hn'] at hx'
  have hy' : gauss w r y ≤ 1 := le_of_lt ((mul_lt_mul_iff_right₀ (pow_pos r.pos n)).mp
    (hx'.trans_eq (mul_one _).symm))
  exact hn ⟨_, Set.mem_singleton _, _, bounded S f hf y hy', by rw [hy, map_mul, map_pow]⟩

private theorem poly_isometry :
    let := polyRing w r p
    Isometry L.poly := by
  let : NormedCommRing P := polyRing w r p
  refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, L.size]
  rfl

/-- Evaluation on polynomials extends if it preserves the unit ball on
monomials and takes the parameter to a topologically nilpotent element. -/
theorem extend (S : UniformTateTest B) (f : P →+* S.carrier)
    (hf : ∀ i a, term w r i a ≤ 1 → f (single i a) ∈ S.plus)
    (ht : IsTopologicallyNilpotent (f (single (rootIndex p 0) 1))) :
    ∃ g : L.A →+* S.carrier, Continuous g ∧ (∀ x, ‖x‖ ≤ 1 → g x ∈ S.plus) ∧
      ∀ x, g (L.poly x) = f x := by
  let : NormedCommRing P := polyRing w r p
  have hi := L.poly_isometry.isUniformInducing
  have h := cont S f hf ht
  let g := IsDenseInducing.extendRingHom hi L.dense h
  have hg : Continuous g := IsDenseInducing.continuous_extendRingHom hi L.dense h
  have he : ∀ x, g (L.poly x) = f x := IsDenseInducing.extendRingHom_eq hi L.dense h
  refine ⟨g, hg, ?_, he⟩
  intro x hx
  by_contra hn
  have hc : IsClosed (S.plus : Set S.carrier) :=
    S.plus.toAddSubgroup.isClosed_of_isOpen S.isOpen_plus
  obtain ⟨y, hy, hy'⟩ := L.dense.exists_mem_open
    ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).inter (hc.isOpen_compl.preimage hg))
    ⟨x, mem_closedBall_zero_iff.mpr hx, hn⟩
  exact hy' ((he y).symm ▸ bounded S f hf y ((L.size y).symm.trans_le (mem_closedBall_zero_iff.mp hy)))

/-- Extend a coefficientwise section of reduction. This does not require
an additive or multiplicative section of the residue homomorphism. -/
theorem section_of_map {K : Type u} [CommRing K] {v : Weight K} (Z : Model v r p)
    (red : R →+* K) (hs : Function.Surjective red) (hv : ∀ x, x ≠ 0 → v.v x = 1)
    (f : L.A →+* Z.A) (hf : Continuous f)
    (he : ∀ x, f (L.poly x) = Z.poly (mapRingHom _ red x)) :
    ∃ s : Z.A → L.A, Continuous s ∧ Function.RightInverse s f := by
  classical
  choose t ht using hs
  let a (k : K) := if k = 0 then 0 else t k
  have h0 : a 0 = 0 := ite_eq_left rfl
  have ha (k) : red (a k) = k := by
    by_cases h : k = 0
    · rw [h, h0, map_zero]
    · exact (congrArg red (ite_eq_right h : a k = t k)).trans (ht k)
  let Q := AddMonoidAlgebra K (exponents p)
  let : NormedCommRing Q := polyRing v r p
  let b (x : Q) : P := ofCoeff (Finsupp.mapRange a h0 x.coeff)
  have hb (x : Q) : mapRingHom _ red (b x) = x := by
    apply AddMonoidAlgebra.ext
    exact Finsupp.ext fun i ↦ (coeff_mapRingHom _ _ _).trans (ha _)
  have hu : UniformContinuous (fun x ↦ L.poly (b x)) := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, L.size]
    rw [dist_eq_norm] at hxy
    refine lt_of_le_of_lt (b := gauss v r (x - y)) (gauss_le w r _ fun i ↦ ?_) hxy
    refine le_trans ?_ (term_le v r (x - y) i)
    simp only [term, coeff_sub, Finsupp.sub_apply, b, Finsupp.mapRange_apply]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg r.pos.le _)
    change w.v (a (x.coeff i) - a (y.coeff i)) ≤ v.v (x.coeff i - y.coeff i)
    by_cases h : x.coeff i = y.coeff i
    · rw [h, sub_self, sub_self, w.zero, v.zero]
    · rw [hv _ (sub_ne_zero.mpr h)]
      exact w.bound _
  have hi := Z.poly_isometry.isUniformInducing
  let s := (hi.isDenseInducing Z.dense).extend (fun x ↦ L.poly (b x))
  have hc : Continuous s := (uniformContinuous_uniformly_extend hi Z.dense hu).continuous
  refine ⟨s, hc, fun x ↦ Z.dense.induction_on x (isClosed_eq (hf.comp hc) continuous_id) ?_⟩
  intro y
  have hy : s (Z.poly y) = L.poly (b y) :=
    (hi.isDenseInducing Z.dense).extend_eq hu.continuous y
  exact (congrArg f hy).trans ((he _).trans (congrArg Z.poly (hb y)))

end Model

end Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand
