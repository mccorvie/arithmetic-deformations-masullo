module

public import Masullo.PartIV.Chapter1.LocalCompletionRestriction_Gauss
public import Masullo.PartIV.Chapter1.LocalCompletionGeometry
import Masullo.PartIV.Chapter1.LocalCompletionRestriction_Roots
import TauCeti.RingTheory.Huber.Normed
import TauCeti.Topology.MetricSpace.Ultra.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Module.Completion

/-! Complete IV.1.6.4, pp. 393–394. The Gauss models represent the base-changed bands.
The same construction with trivially valued coefficients gives the closed puncture. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory
open LocalChart (exponents rootIndex mem_exponents)
open AddMonoidAlgebra

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g} {B : Base D} {N : ℕ} {r : Radius}

local notation "V" => D.w.w.adicCompletionIntegers H
local notation "I" => exponents D.w.p

/-- The valuation properties needed to evaluate bounded monomials. -/
structure Spec (B : Base D) (r : Radius) (N : ℕ) where
  w : Weight B.R
  large : 1 < N
  cont : Continuous B.ι
  coeff : ∀ L : Model w r D.w.p, Continuous (L.poly.comp singleZeroRingHom)
  bound : w.v (B.ι D.w.π) ≤ r.val ^ N
  dvd : ∀ (x : B.R) (m : ℕ), w.v x ≤ (r.val ^ N) ^ m → B.ι D.w.π ^ m ∣ x

namespace Spec

variable (s : Spec B r N) (L : Model s.w r D.w.p) (T : TowerParameter D.w M)

local notation "c₀" => (B.ι.comp (algebraMap (𝓞 H) V))

private def over : OverV D where
  test := L.test c₀
  ι := (L.poly.comp singleZeroRingHom).comp B.ι
  cont := (s.coeff L).comp s.cont
  bounded x := (L.plus c₀ _).mpr ((L.coeff_size (B.ι x)).trans_le (s.w.bound _))
  over := rfl

private theorem division :
    ∃ pt : PuncturedTowerPoint M.action (L.test c₀),
      ∀ n, T.root ((s.over L).point pt) n = L.poly (single (rootIndex D.w.p n) 1) := by
  let t (n) := L.poly (single (rootIndex D.w.p n) 1)
  have hp : (0 : ℚ) < D.w.p := by exact_mod_cast D.w.prime.pos
  have ht (n) : t (n+1) ^ D.w.p = t n := by
    have h : D.w.p • rootIndex D.w.p (n + 1) = rootIndex D.w.p n := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex, pow_succ, mul_inv_rev]
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    dsimp only [t]
    rw [← map_pow, single_pow, h, one_pow]
  have hn (n) : IsTopologicallyNilpotent (t n) := by
    have he : t n ^ (D.w.p ^ n) = t 0 := by
      induction n with
      | zero => rw [pow_zero, pow_one]
      | succ n ih => rw [pow_succ', pow_mul, ht, ih]
    apply (isTopologicallyNilpotent_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp
    rw [he]
    exact L.parameter.isTopologicallyNilpotent
  exact division_of_roots T (s.over L).test (s.over L).ι (s.over L).cont (s.over L).bounded
    (s.over L).over t (L.single_unit _) hn ht

/-- Division coordinates corresponding to the monomials of exponent 1/pⁿ. -/
def point : PuncturedTowerPoint M.action (L.test c₀) := (s.division L T).choose

/-- The universal point on this band. -/
@[expose] def U : X M B where
  test := L.test c₀
  pt := s.point L T
  toV := (L.poly.comp singleZeroRingHom).comp B.ι
  continuous_toV := (s.coeff L).comp s.cont
  map_plus x := (L.plus c₀ _).mpr ((L.coeff_size (B.ι x)).trans_le (s.w.bound _))
  commutes := rfl
  coeff := L.poly.comp singleZeroRingHom
  cont := s.coeff L
  bounded x _ := (L.plus c₀ _).mpr ((L.coeff_size x).trans_le (s.w.bound _))
  comm := rfl

private theorem root (n : ℕ) : T.root (s.U L T).toIntegralLocalTest n =
    L.poly (single (rootIndex D.w.p n) 1) := (s.division L T).choose_spec n

theorem self : Band T N (s.U L T).toIntegralLocalTest := by
  obtain ⟨b, hb⟩ := ((L.single_unit (rootIndex D.w.p 0)).pow N).dvd
    (a := L.poly (single 0 (B.ι D.w.π)))
  refine ⟨s.large, b, (L.plus c₀ b).mpr ?_, ?_⟩
  · have he := (L.coeff_size (B.ι D.w.π)).trans_le s.bound
    rw [hb, norm_mul, norm_pow, L.root_size] at he
    exact (mul_le_mul_iff_right₀ (pow_pos r.pos N)).mp (he.trans_eq (mul_one _).symm)
  · rw [s.root]
    exact hb

section

private theorem compatible_exponents {p : ℕ} (hp : p.Prime) {G : Type*} [CommGroup G]
    (t : ℕ → G) (ht : ∀ i, t (i + 1) ^ p = t i) :
    ∃ u : exponents p → G, (∀ i j, u (i + j) = u i * u j) ∧
      (∀ n, u (rootIndex p n) = t n) ∧ ∀ i, 0 ≤ i.val → ∃ n m : ℕ, u i = t n ^ m := by
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  choose d a ha using fun i : exponents p ↦ (mem_exponents hp _).mp i.property
  let u (i) := t (d i) ^ a i
  have he (i : exponents p) (n : ℕ) (m : ℤ) (hm : i.val * (p : ℚ) ^ n = m) (k : ℕ) :
      i.val * (p : ℚ) ^ (n + k) = ((p : ℤ) ^ k * m : ℤ) ∧
        t (n + k) ^ ((p : ℤ) ^ k * m) = t n ^ m := by
    constructor
    · rw [pow_add, ← mul_assoc, hm, mul_comm, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    · have step : t (n + k) ^ (p ^ k) = t n := by
        induction k with
        | zero => rw [add_zero, pow_zero, pow_one]
        | succ k ih => rw [← add_assoc, pow_succ', pow_mul, ht, ih]
      rw [zpow_mul, ← Nat.cast_pow, zpow_natCast, step]
  have hu (i : exponents p) (n : ℕ) (m : ℤ) (hm : i.val * (p : ℚ) ^ n = m) : u i = t n ^ m := by
    obtain ⟨h, e⟩ := he i (d i) (a i) (ha i) n
    obtain ⟨h', e'⟩ := he i n m hm (d i)
    rw [add_comm n] at h' e'
    have eq : (p : ℤ) ^ n * a i = (p : ℤ) ^ d i * m := by exact_mod_cast h.symm.trans h'
    rw [eq] at e
    exact e.symm.trans e'
  refine ⟨u, fun i j ↦ ?_, fun n ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨h, e⟩ := he i _ _ (ha i) (d j)
    obtain ⟨h', e'⟩ := he j _ _ (ha j) (d i)
    rw [add_comm (d j)] at h' e'
    rw [hu (i + j) (d i + d j) ((p : ℤ) ^ d j * a i + (p : ℤ) ^ d i * a j)
      (by rw [AddSubgroup.coe_add, add_mul, h, h', Int.cast_add]), zpow_add, e, e']
  · rw [hu _ n 1 (by simp only [rootIndex, inv_mul_cancel₀ (pow_ne_zero n hpq.ne'), Int.cast_one]),
      zpow_one]
  · have h : 0 ≤ a i := by
      exact_mod_cast (ha i ▸ mul_nonneg hi (pow_nonneg hpq.le (d i)) : (0 : ℚ) ≤ a i)
    exact ⟨d i, (a i).toNat, by rw [← zpow_natCast, Int.toNat_of_nonneg h]⟩

private theorem powers (W : IntegralLocalTest M D.w.w) :
    ∃ u : Multiplicative I →* W.test.carrier,
      (∀ n, u (Multiplicative.ofAdd (rootIndex D.w.p n)) = T.root W n) ∧
      ∀ i : I, 0 ≤ i.val → u (Multiplicative.ofAdd i) ∈ W.test.plus := by
  have hn (n) : T.root W n ^ (D.w.p ^ n) = T.root W 0 := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ', pow_mul, T.root_pow, ih]
  have hu (n) : IsUnit (T.root W n) :=
    (isUnit_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp (by rw [hn]; exact (T.punctured W).isUnit)
  obtain ⟨u, ha, hr, hp⟩ := compatible_exponents D.w.prime (fun n ↦ (hu n).unit)
    (fun n ↦ Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec,
      IsUnit.unit_spec, T.root_pow]))
  have h0 : u 0 = 1 := mul_left_cancel (a := u 0) (by rw [← ha, add_zero, mul_one])
  let f : Multiplicative I →* W.test.carrier :=
    { toFun := fun i ↦ (u i.toAdd).val
      map_one' := congrArg Units.val h0
      map_mul' := fun i j ↦ congrArg Units.val (ha i.toAdd j.toAdd) }
  refine ⟨f, fun n ↦ congrArg Units.val (hr n), fun i hi ↦ ?_⟩
  obtain ⟨n, m, he⟩ := hp i hi
  change (u i).val ∈ W.test.plus
  rw [he, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  exact W.test.plus.pow_mem (W.test.mem_plus_of_isTopologicallyNilpotent
    ((isTopologicallyNilpotent_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp
      (by rw [hn]; exact (T.punctured W).isTopologicallyNilpotent))) _

end

private theorem negative_index {i : I} (hi : i.val < 0) (hN : 1 < N) :
    ∃ n m : ℕ, 0 < n ∧ n • i + (N*m) • rootIndex D.w.p 0 = 0 := by
  let q := -i.val
  have hq : 0 < q := neg_pos.mpr hi
  have hnum : (q.num.toNat : ℚ) = q * q.den := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)]
    exact (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den
  refine ⟨N * q.den, q.num.toNat, Nat.mul_pos (by omega) q.den_pos, Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, nsmul_eq_mul,
    rootIndex, pow_zero, inv_one, mul_one, Nat.cast_mul, hnum, q]
  ring

private theorem term_pow (i : I) (a : B.R) (n : ℕ) :
    term s.w r (n • i) (a ^ n) = term s.w r i a ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, pow_zero, term, s.w.one, AddSubgroup.coe_zero, Rat.cast_zero,
      Real.rpow_zero, mul_one]
  | succ n ih => rw [succ_nsmul, pow_succ, term_mul, ih, pow_succ]

/-- Clear the denominator of a negative exponent. The Gauss bound
then expresses divisibility of a power of the coefficient by a power of π. -/
private theorem negative_divides {i : I} (hi : i.val < 0) {a : B.R} (ha : term s.w r i a ≤ 1) :
    ∃ n m : ℕ, 0 < n ∧ n • i + (N*m) • rootIndex D.w.p 0 = 0 ∧ B.ι D.w.π ^ m ∣ a ^ n := by
  obtain ⟨n, m, hn, he⟩ := negative_index (D := D) hi s.large
  refine ⟨n, m, hn, he, s.dvd _ _ ?_⟩
  have h := mul_le_mul_of_nonneg_right
    (pow_le_one₀ (show 0 ≤ term s.w r i a from mul_nonneg (s.w.nonneg _)
      (Real.rpow_nonneg r.pos.le _)) ha (n := n)) (pow_nonneg r.pos.le (N*m))
  have h0 : term s.w r (rootIndex D.w.p 0) 1 = r.val := by
    simp only [term, s.w.one, rootIndex, pow_zero, inv_one, Rat.cast_one, Real.rpow_one, one_mul]
  rw [one_mul, ← h0, ← s.term_pow, ← s.term_pow, ← term_mul, he, s.term_pow, one_pow, mul_one,
    term, AddSubgroup.coe_zero, Rat.cast_zero, Real.rpow_zero, mul_one, h0, pow_mul] at h
  exact h

/-- After clearing denominators we can use the band inequality in the
plus ring of the target. Integral closedness removes the power. -/
private theorem poly_bounded (W : IntegralLocalTest M D.w.w)
    (f : B.R →+* W.test.carrier) (hf : ∀ a, f a ∈ W.test.plus) (hc : f.comp B.ι = W.toV)
    (h : Band T N W) (φ : AddMonoidAlgebra B.R I →+* W.test.carrier)
    (hc' : ∀ a, φ (single 0 a) = f a)
    (ht : φ (single (rootIndex D.w.p 0) 1) = T.root W 0)
    (hp : ∀ i : I, 0 ≤ i.val → φ (single i 1) ∈ W.test.plus)
    (i : I) (a : B.R) (ha : term s.w r i a ≤ 1) : φ (single i a) ∈ W.test.plus := by
  rcases le_or_gt 0 i.val with hi | hi
  · have he : single i a = single 0 a * single i 1 := by rw [single_mul_single, zero_add, mul_one]
    rw [he, map_mul, hc']
    exact W.test.plus.mul_mem (hf a) (hp i hi)
  obtain ⟨n, m, hn, he, b, hb⟩ := s.negative_divides hi ha
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ W.test.plus, W.toV D.w.π = T.root W 0 ^ N * y := h.choose_spec
  have eq : φ (single i a) ^ n = y ^ m * f b := by
    apply ((T.punctured W).isUnit.pow (N*m)).mul_left_inj.mp
    calc
      _ = φ (single 0 (a ^ n)) := by
        rw [← ht, ← map_pow, ← map_pow, ← map_mul, single_pow, single_pow, single_mul_single,
          he, one_pow, mul_one]
      _ = _ := by
        rw [hc', hb, map_mul, map_pow, show f (B.ι D.w.π) = _ from RingHom.congr_fun hc _,
          hy', mul_pow, pow_mul, mul_assoc, mul_comm]
  have hz : φ (single i a) ^ n ∈ W.test.plus := eq.symm ▸
    W.test.plus.mul_mem (W.test.plus.pow_mem hy m) (hf b)
  exact W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow hn
    (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨_, hz⟩)))

private theorem eval (W : IntegralLocalTest M D.w.w)
    (f : B.R →+* W.test.carrier) (hf : ∀ a, f a ∈ W.test.plus) (hc : f.comp B.ι = W.toV)
    (h : Band T N W) :
    ∃ φ : (s.U L T).test ⟶ W.test, φ.toRingHom.comp (s.U L T).coeff = f ∧
      ∀ n, φ.toRingHom (T.root (s.U L T).toIntegralLocalTest n) = T.root W n := by
  obtain ⟨u, hu, hp⟩ := powers T W
  let φ := liftNCRingHom f u (fun _ _ ↦ Commute.all _ _)
  have he (i a) : φ (single i a) = f a * u (Multiplicative.ofAdd i) := liftNCRingHom_single ..
  have h0 (a) : φ (single 0 a) = f a := by rw [he, show Multiplicative.ofAdd (0 : I) = 1 from rfl, map_one, mul_one]
  have h1 (n) : φ (single (rootIndex D.w.p n) 1) = T.root W n := by rw [he, map_one, one_mul, hu]
  have hb := s.poly_bounded T W f hf hc h φ h0 (h1 0)
    (fun i hi ↦ by rw [he, map_one, one_mul]; exact hp i hi)
  obtain ⟨ψ, hψ, hplus, hpoly⟩ := L.extend W.test φ hb
    (by rw [h1]; exact (T.punctured W).isTopologicallyNilpotent)
  have hcoeff : ψ.comp (s.U L T).coeff = f :=
    RingHom.ext fun a ↦ (hpoly (single 0 a)).trans (h0 a)
  have hcomm : ψ.comp (s.U L T).test.algebraMapB = W.test.algebraMapB := by
    apply RingHom.ext
    intro a
    exact (RingHom.congr_fun hcoeff (B.ι (algebraMap (𝓞 H) V a))).trans
      ((RingHom.congr_fun hc _).trans (RingHom.congr_fun W.commutes a))
  refine ⟨⟨ψ, hψ, fun a ha ↦ hplus a ((L.plus c₀ a).mp ha), hcomm⟩, hcoeff, fun n ↦ ?_⟩
  rw [s.root]
  exact (hpoly _).trans (h1 n)

/-- Evaluation is a morphism of division points since it preserves the
parameter and all its roots. -/
theorem reach (W : IntegralLocalTest M D.w.w) (f : B.R →+* W.test.carrier)
    (hf : ∀ a, f a ∈ W.test.plus) (hc : f.comp B.ι = W.toV) (h : Band T N W) :
    ∃ φ : IntegralLocalTest.Hom (s.U L T).toIntegralLocalTest W,
      φ.hom.toRingHom.comp (s.U L T).coeff = f := by
  obtain ⟨φ, hφ, ht⟩ := s.eval L T W f hf hc h
  have hv : φ.toRingHom.comp (s.U L T).toV = W.toV := by
    rw [← (s.U L T).comm, ← RingHom.comp_assoc, hφ, hc]
  let Z : OverV D := ⟨W.test, W.toV, W.continuous_toV, W.map_plus, W.commutes⟩
  let x := (s.U L T).pt.map φ
  let a : IntegralLocalTest.Hom (s.U L T).toIntegralLocalTest (Z.point x) := ⟨⟨φ, rfl⟩, hv⟩
  exact ⟨⟨⟨φ, point_of_roots_injective T Z x W.pt
    (fun n ↦ (root_natural (D := D) T a n).symm.trans (ht n))⟩, hv⟩, hφ⟩

private theorem clear_index (j : I) :
    ∃ d m l : ℕ, j + m • rootIndex D.w.p d = l • rootIndex D.w.p d := by
  obtain ⟨d,m,hm⟩ := (mem_exponents D.w.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (D.w.p : ℚ) ≠ 0 := by exact_mod_cast D.w.prime.ne_zero
  refine ⟨d,(-m).toNat,m.toNat,Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((D.w.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

private theorem single_ext {S : Type*} [CommRing S]
    (f g : AddMonoidAlgebra B.R I →+* S)
    (hc : ∀ a, f (single 0 a) = g (single 0 a))
    (ht : ∀ n, f (single (rootIndex D.w.p n) 1) = g (single (rootIndex D.w.p n) 1))
    (i : I) (a : B.R) : f (single i a) = g (single i a) := by
  obtain ⟨d, m, l, he⟩ := clear_index (D := D) i
  let t : AddMonoidAlgebra B.R I := single (rootIndex D.w.p d) 1
  have hu : IsUnit t := IsUnit.of_mul_eq_one (single (-rootIndex D.w.p d) 1)
    (by rw [show t = single _ _ from rfl, single_mul_single, add_neg_cancel, one_mul]; rfl)
  have e : single i a * t ^ m = single 0 a * t ^ l := by
    dsimp only [t]
    rw [single_pow, single_pow, single_mul_single, single_mul_single, he, zero_add, one_pow, one_pow]
  apply ((hu.map f).pow m).mul_left_inj.mp
  have ht' : f t = g t := ht d
  rw [← map_pow, ← map_mul, e, map_mul, hc, map_pow, ht', map_pow, ht',
    ← map_pow, ← map_pow, ← map_mul, ← map_mul, e]

/-- Maps out are determined by coefficients and the division point. -/
theorem unique (W : IntegralLocalTest M D.w.w)
    (f g : IntegralLocalTest.Hom (s.U L T).toIntegralLocalTest W)
    (hc : f.hom.toRingHom.comp (s.U L T).coeff = g.hom.toRingHom.comp (s.U L T).coeff) :
    f.hom = g.hom := by
  apply UniformTateTest.Hom.ext
  apply L.ext f.hom.continuous_toRingHom g.hom.continuous_toRingHom
  refine single_ext (B := B) (f.hom.toRingHom.comp L.poly) (g.hom.toRingHom.comp L.poly)
    (RingHom.congr_fun hc) fun n ↦ ?_
  have h := (root_natural (D := D) T f n).trans (root_natural (D := D) T g n).symm
  rw [s.root] at h
  exact h

/-- Both reduction and restriction change Laurent polynomial coefficients
by the given base homomorphism. -/
theorem map_poly {B' : Base D} {N' : ℕ} (s' : Spec B' r N') (L' : Model s'.w r D.w.p)
    (f : IntegralLocalTest.Hom (s.U L T).toIntegralLocalTest (s'.U L' T).toIntegralLocalTest)
    (ρ : B.R →+* B'.R)
    (hc : f.hom.toRingHom.comp (s.U L T).coeff = (s'.U L' T).coeff.comp ρ)
    (x : AddMonoidAlgebra B.R I) : f.hom.toRingHom (L.poly x) = L'.poly (mapRingHom I ρ x) := by
  let u : AddMonoidAlgebra B.R I →+* L'.A := f.hom.toRingHom.comp L.poly
  let v := L'.poly.comp (mapRingHom I ρ)
  have he : ∀ i a, u (single i a) = v (single i a) := by
    apply single_ext (B := B)
    · intro a
      dsimp only [v, RingHom.comp_apply]
      rw [mapRingHom_single]
      exact RingHom.congr_fun hc a
    · intro n
      dsimp only [v, RingHom.comp_apply]
      rw [mapRingHom_single, map_one]
      have h := root_natural (D := D) T f n
      rw [s.root, s'.root] at h
      exact h
  change u x = v x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ he _ _

end Spec

end Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand
