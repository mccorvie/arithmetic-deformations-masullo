module
public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
public import StacksFrontier.RingTheory.Henselian.Pair
public import StacksFrontier.AlgebraicGeometry.Variety.CompleteLocal.StrictlyHenselian
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.Away.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ValuationAlgebra_Imports

/-!
# Henselian rings close to an absolutely integrally closed valuation domain

Paper: Complete Theorem I.3.5.3.2, p. 103. Pure algebra for the invariance of cohomology with
support under completion. Let `V` be an absolutely integrally closed valuation domain in which
`p` is a nonzero nonunit, and let `H` be henselian along `p` with `V / p ^ n = H / p ^ n` for
all `n`. Then `H` and `H[1/p]` are strictly henselian local rings. The maximal ideal of
`H[1/p]` consists of the elements divisible by all powers of `p`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open Polynomial IsLocalRing
universe u

variable {V H : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [CommRing H]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A ring `H` which agrees with the valuation domain `V`
modulo every power of the nonzero nonunit `p`, and which is henselian along `p`. -/
public structure NearValuation (p : ℕ) (f : V →+* H) : Prop where
  inj : ∀ (n : ℕ) (x : V), (p : H)^n ∣ f x → (p : V)^n ∣ x
  surj : ∀ (n : ℕ) (y : H), ∃ x : V, (p : H)^n ∣ y - f x
  ne : (p : V) ≠ 0
  nonunit : ¬ IsUnit (p : V)
  pair : HenselianPair H (Ideal.span {(p : H)})

namespace NearValuation
variable {p : ℕ} {f : V →+* H}

/-- Elements congruent to one modulo `p` are units. -/
private theorem unit_add (h : NearValuation p f) (y : H) : IsUnit (1 + (p : H) * y) := by
  refine Ideal.isUnit_of_sub_one_mem_jacobson _ ?_
  rw [add_sub_cancel_left, ← Ideal.jacobson_bot]
  exact h.pair.1 (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self (p : H)))

/-- An element not divisible by every power of `p` is a unit times an element of `V`
which divides a power of `p`. -/
private theorem factor (h : NearValuation p f) (x : H) (N : ℕ) (hx : ¬ (p : H)^N ∣ x) :
    ∃ (v : V) (u : H), IsUnit u ∧ x = f v * u ∧ v ∣ (p : V)^N := by
  obtain ⟨v, z, hz⟩ := h.surj (N+1) x
  have hv : ¬ (p : V)^N ∣ v := by
    rintro ⟨w, rfl⟩
    apply hx
    rw [sub_eq_iff_eq_add] at hz
    rw [hz, map_mul, map_pow, map_natCast, pow_succ, mul_assoc, ← mul_add]
    exact dvd_mul_right _ _
  obtain ⟨w, hw⟩ := (ValuationRing.dvd_total v ((p : V)^N)).resolve_right hv
  refine ⟨v, 1 + p * (f w * z), h.unit_add _, ?_, w, hw⟩
  have hw' := congrArg f hw
  rw [map_mul, map_pow, map_natCast] at hw'
  rw [sub_eq_iff_eq_add] at hz
  rw [hz, pow_succ, hw']; ring

/-- Powers of `p` are strictly decreasing. -/
private theorem not_dvd (h : NearValuation p f) (n : ℕ) : ¬ (p : H)^(n+1) ∣ (p : H)^n := by
  intro hd
  have := h.inj (n+1) ((p : V)^n) (by rwa [map_pow, map_natCast])
  obtain ⟨c, hc⟩ := this
  apply h.nonunit
  refine IsUnit.of_mul_eq_one c ?_
  have h0 := pow_ne_zero n h.ne
  apply mul_left_cancel₀ h0
  rw [mul_one, ← mul_assoc, ← pow_succ, ← hc]

/-- The elements divisible by every power of `p`. -/
private def deep (_ : NearValuation p f) : Ideal H := ⨅ n : ℕ, Ideal.span {(p : H)^n}

private theorem mem_deep (h : NearValuation p f) (x : H) : x ∈ h.deep ↔ ∀ n : ℕ, (p : H)^n ∣ x := by
  simp only [deep, Ideal.mem_iInf, Ideal.mem_span_singleton]

/-- Multiplication by a power of `p` does not reach the ideal `deep` from outside. -/
private theorem of_mul (h : NearValuation p f) (n : ℕ) (x : H) (hx : (p : H)^n * x ∈ h.deep) : x ∈ h.deep := by
  by_contra hn
  rw [mem_deep] at hn
  push Not at hn
  obtain ⟨N, hN⟩ := hn
  obtain ⟨v, u, hu, rfl, w, hw⟩ := h.factor x N hN
  rw [mem_deep] at hx
  have h1 := hx (n+N+1)
  rw [← mul_assoc, hu.dvd_mul_right] at h1
  apply h.not_dvd (n+N)
  have hw' := congrArg f hw
  rw [map_mul, map_pow, map_natCast] at hw'
  rw [pow_add _ n N, hw', ← mul_assoc]
  exact Dvd.dvd.mul_right h1 _

/-- The ideal `deep` is divisible. -/
private theorem dvd_deep (h : NearValuation p f) (n : ℕ) (x : H) (hx : x ∈ h.deep) : ∃ y ∈ h.deep, x = (p : H)^n * y := by
  obtain ⟨y, hy⟩ := (h.mem_deep x).mp hx n
  exact ⟨y, h.of_mul n y (hy ▸ hx), hy⟩

/-- Elements outside `deep` divide a power of `p`. -/
private theorem unit_or (h : NearValuation p f) (x : H) (hx : x ∉ h.deep) : ∃ (N : ℕ) (y : H), x * y = (p : H)^N := by
  rw [mem_deep] at hx
  push Not at hx
  obtain ⟨N, hN⟩ := hx
  obtain ⟨v, u, ⟨u, rfl⟩, rfl, w, hw⟩ := h.factor x N hN
  refine ⟨N, ↑u⁻¹ * f w, ?_⟩
  have hw' := congrArg f hw
  rw [map_mul, map_pow, map_natCast] at hw'
  rw [hw', mul_assoc, Units.mul_inv_cancel_left]

private theorem pow_notMem (h : NearValuation p f) (n : ℕ) : (p : H)^n ∉ h.deep := fun hn =>
  h.not_dvd n ((h.mem_deep _).mp hn (n+1))


private theorem isLocal (h : NearValuation p f) : IsLocalRing H := by
  have : Nontrivial H := by
    refine nontrivial_of_ne ((p : H)^0) 0 fun e ↦ h.pow_notMem 0 (e ▸ Ideal.zero_mem _)
  have key (x : H) (v : V) (hv : IsUnit v) (hx : (p : H)^1 ∣ x - f v) : IsUnit x := by
    obtain ⟨z, hz⟩ := hx
    obtain ⟨v, rfl⟩ := hv
    have e : x = f v * (1 + p * (f ↑v⁻¹ * z)) := by
      have : f v * f ↑v⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [sub_eq_iff_eq_add] at hz
      linear_combination hz - (p : H) * z * this
    rw [e]
    exact (v.isUnit.map f).mul (h.unit_add _)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  obtain ⟨v, hv⟩ := h.surj 1 x
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self v).imp (key x v · hv) (key (1-x) (1-v) · ?_)
  rw [map_sub, map_one]
  exact (dvd_neg.mpr hv).trans (dvd_of_eq (by ring))

private theorem p_mem (h : NearValuation p f) [IsLocalRing H] : (p : H) ∈ maximalIdeal H := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := h.not_dvd 0
  rw [zero_add, pow_one, pow_zero] at this
  exact this hu.dvd

end NearValuation

/-- Lifting of factorizations gives the lifting of simple roots. -/
private theorem henselian_of_pair {A : Type u} [CommRing A] [IsLocalRing A]
    (h : HenselianPair A (maximalIdeal A)) : HenselianLocalRing A := by
  refine ⟨fun g hg a ha hd ↦ ?_⟩
  let q := Ideal.Quotient.mk (maximalIdeal A)
  have hroot : (g.map q).eval (q a) = 0 := by
    rw [eval_map_apply]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  obtain ⟨k, hk⟩ := dvd_iff_isRoot.mpr hroot
  have hm : (g.map q).Monic := hg.map q
  have hkm : k.Monic := (monic_X_sub_C (q a)).of_mul_monic_left (hk ▸ hm)
  have he : k.eval (q a) = q (g.derivative.eval a) := by
    rw [← eval_map_apply, ← derivative_map, hk]
    simp
  have hc : IsCoprime (X - C (q a)) k := by
    obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (p := k) (a := q a)
    obtain ⟨w, hw⟩ := (he ▸ hd.map q : IsUnit (k.eval (q a))).exists_left_inv
    refine ⟨-(C w * r), C w, ?_⟩
    have : C w * C (k.eval (q a)) = 1 := by rw [← C_mul, hw, C_1]
    linear_combination C w * hr + this
  obtain ⟨g₁, h₁, hg₁, -, hgh, e₁, -⟩ := h.2 g hg _ _ (monic_X_sub_C (q a)) hkm hk hc
  have : Nontrivial (A ⧸ maximalIdeal A) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  have hn : g₁.natDegree = 1 := by
    rw [← hg₁.natDegree_map q, e₁, natDegree_X_sub_C]
  have hx := hg₁.eq_X_add_C hn
  refine ⟨-g₁.coeff 0, ?_, ?_⟩
  · rw [IsRoot, hgh, eval_mul, hx]; simp
  · refine Ideal.Quotient.eq.mp ?_
    have := congrArg (fun t ↦ t.coeff 0) e₁
    simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at this
    rw [map_neg]; exact neg_eq_iff_eq_neg.mpr this

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An absolutely integrally closed valuation domain is strictly
henselian. -/
public theorem valuation_strict (hV : IsAbsolutelyIntegrallyClosed V) : StrictlyHenselianLocalRing V := by
  have := hV.isIntegrallyClosed
  have := hV.isAlgClosed_fractionRing (FractionRing V)
  exact strictlyHenselianLocalRing_of_isIntegrallyClosed V (FractionRing V)

namespace NearValuation
variable {p : ℕ} {f : V →+* H}

private theorem reflects (h : NearValuation p f) (a : V) (ha : IsUnit (f a)) : IsUnit a := by
  obtain ⟨y, hy⟩ := ha.exists_right_inv
  obtain ⟨b, z, hz⟩ := h.surj 1 y
  obtain ⟨c, hc⟩ := h.inj 1 (1 - a * b) ⟨f a * z, by
    rw [map_sub, map_one, map_mul]; linear_combination f a * hz - hy⟩
  have hm : (p : V) ∈ maximalIdeal V := (mem_maximalIdeal _).mpr h.nonunit
  rw [pow_one] at hc
  refine ((isUnit_or_isUnit_of_isUnit_add (a := a * b) (b := p * c) (by
    rw [← hc]; simp)).resolve_right ?_ |> isUnit_of_mul_isUnit_left)
  exact fun hu ↦ h.nonunit (isUnit_of_mul_isUnit_left hu)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A henselian ring which agrees with an absolutely integrally closed valuation
domain modulo powers of `p` is strictly henselian. -/
public theorem strict (h : NearValuation p f) (hV : IsAbsolutelyIntegrallyClosed V) : StrictlyHenselianLocalRing H := by
  have := h.isLocal
  have := valuation_strict hV
  have hle : Ideal.span {(p : H)} ≤ maximalIdeal H :=
    (Ideal.span_singleton_le_iff_mem _).mpr h.p_mem
  let q := Ideal.Quotient.mk (Ideal.span {(p : H)})
  have hq (y : H) : ∃ x, q y = q (f x) ∧ y - f x ∈ maximalIdeal H := by
    obtain ⟨x, hx⟩ := h.surj 1 y
    rw [pow_one, ← Ideal.mem_span_singleton] at hx
    exact ⟨x, Ideal.Quotient.eq.mpr hx, hle hx⟩
  have hmem (x : V) : f x ∈ maximalIdeal H ↔ x ∈ maximalIdeal V :=
    not_congr ⟨h.reflects x, fun hx ↦ hx.map f⟩
  let : Algebra V (H ⧸ Ideal.span {(p : H)}) := (q.comp f).toAlgebra
  have hi : Algebra.IsIntegral V (H ⧸ Ideal.span {(p : H)}) := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx, -⟩ := hq y
    change IsIntegral V (q y)
    rw [hx]
    exact isIntegral_algebraMap (R := V) (x := x)
  have hP := henselianPair_map_of_isIntegral (B := H ⧸ Ideal.span {(p : H)})
    (maximalIdeal V) (henselianPair_maximalIdeal V)
  have hE : (maximalIdeal V).map (algebraMap V (H ⧸ Ideal.span {(p : H)})) =
      (maximalIdeal H).map q := by
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
      exact Ideal.mem_map_of_mem q ((hmem x).mpr hx)
    · refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ ?_
      obtain ⟨x, hx, hd⟩ := hq y
      change q y ∈ (maximalIdeal V).map (algebraMap V (H ⧸ Ideal.span {(p : H)}))
      rw [hx]
      refine Ideal.mem_map_of_mem (algebraMap V (H ⧸ Ideal.span {(p : H)})) ((hmem x).mp ?_)
      have := Ideal.sub_mem _ hy hd
      rwa [sub_sub_cancel] at this
  rw [hE] at hP
  have := henselian_of_pair ((henselianPair_iff_of_le hle).mp ⟨h.pair, hP⟩)
  have hA : IsAbsolutelyIntegrallyClosed (ResidueField H) := by
    refine isAbsolutelyIntegrallyClosed_of_surjective ((residue H).comp f) ?_ hV
    intro y
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨x, -, hx⟩ := hq y
    exact ⟨x, (Ideal.Quotient.eq.mpr hx).symm⟩
  have : IsAlgClosed (ResidueField H) := IsAlgClosed.of_exists_root _ fun g hg hi ↦
    hA.exists_root g hg hi.natDegree_pos
  exact { }

end NearValuation

section Root
variable {L : Type u} [CommRing L] [Algebra H L] {p : ℕ} {f : V →+* H}
  [IsLocalization.Away (p : H) L]

private theorem loc_surj (z : L) : ∃ (n : ℕ) (x : H), z * algebraMap H L p ^ n = algebraMap H L x := by
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (p : H)) z
  obtain ⟨_, n, rfl⟩ := s
  exact ⟨n, x, by simpa using hx⟩

private theorem loc_mem (h : NearValuation p f) (x : H) : algebraMap H L x ∈ h.deep.map (algebraMap H L) ↔ x ∈ h.deep := by
  refine ⟨fun hx ↦ ?_, Ideal.mem_map_of_mem _⟩
  obtain ⟨⟨a, s⟩, ha⟩ := (IsLocalization.mem_map_algebraMap_iff
    (Submonoid.powers (p : H)) L).mp hx
  obtain ⟨_, n, rfl⟩ := s
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers (p : H))] at ha
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := ha
  refine h.of_mul (k + n) x ?_
  have : (p : H)^(k+n) * x = (p : H)^k * a := by
    rw [pow_add]; dsimp only at hk; linear_combination hk
  rw [this]
  exact Ideal.mul_mem_left _ _ a.2

private theorem loc_lift (h : NearValuation p f) (z : L) (hz : z ∈ h.deep.map (algebraMap H L)) :
    ∃ x ∈ h.deep, z = algebraMap H L x := by
  obtain ⟨⟨a, s⟩, ha⟩ := (IsLocalization.mem_map_algebraMap_iff
    (Submonoid.powers (p : H)) L).mp hz
  obtain ⟨_, n, rfl⟩ := s
  obtain ⟨y, hy, he⟩ := h.dvd_deep n a.1 a.2
  refine ⟨y, hy, ?_⟩
  dsimp only at ha
  rw [he, map_mul, mul_comm] at ha
  exact (IsLocalization.map_units L (⟨(p : H)^n, n, rfl⟩ : Submonoid.powers (p : H))).mul_left_cancel ha

/-- The units after inverting `p` are the elements outside the image of `deep`. -/
private theorem loc_unit (h : NearValuation p f) (z : L) : IsUnit z ↔ z ∉ h.deep.map (algebraMap H L) := by
  have hp : IsUnit (algebraMap H L p) := IsLocalization.Away.algebraMap_isUnit (p : H)
  have hone : (1 : L) ∉ h.deep.map (algebraMap H L) := by
    rw [← map_one (algebraMap H L), loc_mem h]
    simpa using h.pow_notMem 0
  refine ⟨fun hu hz ↦ hone ?_, fun hz ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hu.exists_left_inv
    exact hw ▸ Ideal.mul_mem_left _ w hz
  · obtain ⟨n, x, hx⟩ := loc_surj (H := H) (p := p) z
    have hx' : x ∉ h.deep := fun hn ↦ hz ((Ideal.mul_unit_mem_iff_mem _ (hp.pow n)).mp
      (hx ▸ Ideal.mem_map_of_mem _ hn))
    obtain ⟨N, y, hy⟩ := h.unit_or x hx'
    refine isUnit_of_mul_isUnit_left (y := algebraMap H L p ^ n * algebraMap H L y) ?_
    rw [← mul_assoc, hx, ← map_mul, hy, map_pow]
    exact hp.pow N

private theorem loc_local (h : NearValuation p f) : IsLocalRing L ∧ ∀ [IsLocalRing L], maximalIdeal L = h.deep.map (algebraMap H L) := by
  have hone : (1 : L) ∉ h.deep.map (algebraMap H L) := (loc_unit h 1).mp isUnit_one
  have : Nontrivial L := nontrivial_of_ne 1 0 fun e ↦ hone (e ▸ Ideal.zero_mem _)
  refine ⟨IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_, ?_⟩
  · rw [mem_nonunits_iff, loc_unit h, not_not] at *
    exact Ideal.add_mem _ ha hb
  · intro _
    ext x
    rw [mem_maximalIdeal, mem_nonunits_iff, loc_unit h, not_not]

/-- Henselianity after inverting `p`, by the criterion of Gabber. -/
private theorem loc_henselian (h : NearValuation p f) [IsLocalRing L] : HenselianLocalRing L := by
  apply henselian_of_pair
  have hM := (loc_local (L := L) h).2
  have hT := (henselianPair_tfae_exists.{u, u} L (maximalIdeal L)).out 1 5
  refine hT.mpr
    ⟨le_of_eq (jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm, ?_⟩
  intro g hg n hn a hform
  have hl (i : Fin (n+1)) : ∃ b ∈ h.deep, (a i : L) = algebraMap H L b :=
    loc_lift h _ (hM ▸ (a i).2)
  choose b hb hab using hl
  let j := algebraMap H L
  have hdeep (x : H) (hx : x ∈ h.deep) : x ∈ Ideal.span {(p : H)} :=
    Ideal.mem_span_singleton.mpr (by simpa using (h.mem_deep x).mp hx 1)
  have hdeg : (∑ i : Fin (n+1), C (b i) * X ^ (i : ℕ)).degree < ((n+1 : ℕ) : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
    exact fun i _ ↦ (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.2)
  let F : H[X] := X ^ n * (X - 1) + ∑ i : Fin (n+1), C (b i) * X ^ (i : ℕ)
  have : Nontrivial H := by
    have := h.isLocal
    infer_instance
  have hF : F.Monic := by
    have h2 : (X - 1 : H[X]).Monic := by simpa using monic_X_sub_C (1 : H)
    have h1 : (X ^ n * (X - 1) : H[X]).Monic := (monic_X_pow n).mul h2
    refine h1.add_of_left ?_
    rw [h2.degree_mul, degree_X_pow, ← C_1, degree_X_sub_C]
    exact_mod_cast hdeg
  have hT' := (henselianPair_tfae_exists.{u, u} H (Ideal.span {(p : H)})).out 1 5
  obtain ⟨α, hα, hr⟩ := (hT'.mp h.pair).2 F hF n hn (fun i ↦ ⟨b i, hdeep _ (hb i)⟩) rfl
  have hu : IsUnit α := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hα
    rw [sub_eq_iff_eq_add'] at hz
    exact hz ▸ h.unit_add z
  have hs : α - 1 ∈ h.deep := by
    refine (Ideal.unit_mul_mem_iff_mem _ (hu.pow n)).mp ?_
    have e : α ^ n * (α - 1) = -∑ i : Fin (n+1), b i * α ^ (i : ℕ) := by
      have := hr.eq_zero
      simp only [F, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_finsetSum,
        eval_C] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [e]
    exact neg_mem (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hb i))
  refine ⟨j α, ?_, ?_⟩
  · rw [hM, ← map_one j, ← map_sub]
    exact Ideal.mem_map_of_mem _ hs
  · have hgF : g = F.map j := by
      rw [hform]
      simp only [F, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
        Polynomial.map_sub, Polynomial.map_one, Polynomial.map_sum, map_C]
      simp only [hab, j]
    rw [hgF]
    exact IsRoot.map j hr

end Root

/-- Newton approximation over a henselian local ring. -/
private theorem newton {A : Type u} [CommRing A] [HenselianLocalRing A] (G : A[X]) (y E z : A)
    (hz : z ∈ maximalIdeal A) (hG : G.eval y = z * (G.derivative.eval y) ^ 2 * E) :
    ∃ x, G.eval x = 0 := by
  set D := G.derivative.eval y with hD
  obtain ⟨Q, hQ⟩ := (G.map C).binom_expansion (C y) (C D * X)
  let φ : A[X] := C (z * E) + X + Q * X ^ 2
  have hφ (t : A) : G.eval (y + D * t) = D ^ 2 * φ.eval t := by
    have := congrArg (eval t) hQ
    rw [eval_map_apply, derivative_map, eval_map_apply, ← hD, hG] at this
    have h2 : eval t ((G.map C).eval (C y + C D * X)) = G.eval (y + D * t) := by
      have := hom_eval₂ G C (evalRingHom t) (C y + C D * X)
      rw [eval_map, ← coe_evalRingHom, this]
      have hc : (evalRingHom t).comp C = RingHom.id A := by ext; simp
      rw [hc, eval₂_id]; simp
    rw [h2] at this
    rw [this]
    simp only [φ, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  have hT := (HenselianLocalRing.TFAE_factorization_etale_quasiFinite A).out 1 2
  have hroot := hT.mp inferInstance φ 0 ?_ ?_
  · obtain ⟨t, ht, -⟩ := hroot
    exact ⟨y + D * t, by rw [hφ, ht.eq_zero, mul_zero]⟩
  · have : residue A (z * E) = 0 := (residue_eq_zero_iff _).mpr (Ideal.mul_mem_right _ _ hz)
    simp only [φ, map_add, map_mul, aeval_X, map_pow, aeval_C, ResidueField.algebraMap_eq]
    rw [← map_mul, this]; simp
  · simp only [φ, derivative_C, derivative_X, derivative_mul, derivative_X_pow,
      map_add, map_mul, aeval_X, map_pow, map_zero, map_one]
    simp

/-- Clearing denominators in a polynomial. -/
private theorem clear {A K : Type u} [CommRing A] [Field K] (r : A →+* K) (s : A)
    (hs : ∀ z : K, ∃ (n : ℕ) (x : A), z * r s ^ n = r x) (P : K[X]) :
    ∃ (n : ℕ) (Q : A[X]), Q.map r = C (r s ^ n) * P := by
  induction P using Polynomial.induction_on' with
  | add P P' h h' =>
    obtain ⟨n, Q, hQ⟩ := h
    obtain ⟨n', Q', hQ'⟩ := h'
    refine ⟨n + n', C (s ^ n') * Q + C (s ^ n) * Q', ?_⟩
    have hpw (k : ℕ) : r (s ^ k) = r s ^ k := map_pow r s k
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hQ, hQ', hpw, pow_add, C_mul]
    ring
  | monomial k a =>
    obtain ⟨n, x, hx⟩ := hs a
    exact ⟨n, monomial k x, by rw [map_monomial, ← hx, C_mul_monomial, mul_comm]⟩

/-- Scaling the roots preserves separability. -/
private theorem separable_scale {K : Type u} [Field K] (g : K[X]) (hg : g.Separable) (s : K) (hs : s ≠ 0) :
    (g.scaleRoots s).Separable := by
  have hu : IsUnit s := hs.isUnit
  have hc := isCoprime_scaleRoots g (derivative g) s hu hg
  have e : derivative (g.scaleRoots s) =
      C (s ^ (g.natDegree - 1 - (derivative g).natDegree)) * (derivative g).scaleRoots s := by
    ext i
    rw [coeff_derivative, coeff_scaleRoots, coeff_C_mul, coeff_scaleRoots, coeff_derivative]
    by_cases hi : g.coeff (i+1) * (i+1 : K) = 0
    · rw [hi, zero_mul, mul_zero, mul_right_comm, hi, zero_mul]
    · have h1 : i ≤ (derivative g).natDegree :=
        le_natDegree_of_ne_zero (by rwa [coeff_derivative])
      have h2 := natDegree_derivative_le g
      have h3 : i + 1 ≤ g.natDegree := le_natDegree_of_ne_zero (left_ne_zero_of_mul hi)
      rw [show g.natDegree - (i+1) = (g.natDegree - 1 - (derivative g).natDegree) +
        ((derivative g).natDegree - i) by omega, pow_add]
      ring
  rw [Polynomial.Separable, e]
  exact (isCoprime_mul_unit_left_right ((hu.pow _).map C) _ _).mpr hc

/-- After scaling the roots a monic polynomial has integral coefficients. -/
private theorem lift_common {A K : Type u} [CommRing A] [Field K] (r : A →+* K) (s : A)
    (hs : ∀ z : K, ∃ (n : ℕ) (x : A), z * r s ^ n = r x) (g : K[X]) (hg : g.Monic) :
    ∃ k : ℕ, g.scaleRoots (r s ^ k) ∈ lifts r := by
  have (i : ℕ) : ∃ n : ℕ, ∀ m, n ≤ m → ∃ x, g.coeff i * r s ^ m = r x := by
    obtain ⟨n, x, hx⟩ := hs (g.coeff i)
    refine ⟨n, fun m hm ↦ ⟨x * s ^ (m - n), ?_⟩⟩
    rw [map_mul, ← hx, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
  choose n hn using this
  refine ⟨(Finset.range (g.natDegree+1)).sup n, ?_⟩
  rw [lifts_iff_coeff_lifts]
  intro i
  rw [coeff_scaleRoots]
  rcases lt_trichotomy i g.natDegree with hi | rfl | hi
  · have hr : i ∈ Finset.range (g.natDegree+1) := Finset.mem_range.mpr (by omega)
    obtain ⟨x, hx⟩ := hn i ((Finset.range (g.natDegree+1)).sup n * (g.natDegree - i)) (by
      refine (Finset.le_sup (f := n) hr).trans ?_
      exact Nat.le_mul_of_pos_right _ (by omega))
    exact ⟨x, by rw [← hx, pow_mul]⟩
  · exact ⟨1, by simp [hg.coeff_natDegree]⟩
  · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt hi]⟩

/-- Approximation of a monic polynomial by one over `V`. -/
private theorem approx (p : ℕ) (f : V →+* H) (N : ℕ) (hs : ∀ y : H, ∃ x : V, (p : H)^N ∣ y - f x)
    (G : H[X]) (hG : G.Monic) : ∃ F : V[X], F.Monic ∧ F.natDegree = G.natDegree ∧
      ∀ x : V, (p : H)^N ∣ G.eval (f x) - f (F.eval x) := by
  choose v hv using hs
  let S : V[X] := ∑ i : Fin G.natDegree, C (v (G.coeff i)) * X ^ (i : ℕ)
  have hdeg : S.degree < (G.natDegree : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
    exact fun i _ ↦ (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.2)
  refine ⟨X ^ G.natDegree + S, monic_X_pow_add hdeg, ?_, fun x ↦ ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · have e : G.eval (f x) = f x ^ G.natDegree +
        ∑ i : Fin G.natDegree, G.coeff i * f x ^ (i : ℕ) := by
      conv_lhs => rw [hG.as_sum]
      simp [eval_finsetSum, Finset.sum_range]
    rw [e]
    simp only [S, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, map_add, map_pow,
      map_sum, map_mul, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun i _ ↦ (hv _).mul_right _

section Residue
variable {L : Type u} [CommRing L] [Algebra H L] {p : ℕ} {f : V →+* H}
  [IsLocalization.Away (p : H) L]

/-- The residue field after inverting `p` is separably closed. -/
private theorem loc_sep (h : NearValuation p f) [IsLocalRing L] (hV : IsAbsolutelyIntegrallyClosed V) :
    IsSepClosed (ResidueField L) := by
  have hM := (loc_local (L := L) h).2
  have hsH := h.strict hV
  let r : H →+* ResidueField L := (residue L).comp (algebraMap H L)
  have hker (x : H) : r x = 0 ↔ x ∈ h.deep := by
    rw [RingHom.comp_apply, residue_eq_zero_iff, hM, loc_mem h]
  have h0 : r p ≠ 0 := by
    rw [Ne, hker]; simpa using h.pow_notMem 1
  have hs (z : ResidueField L) : ∃ (n : ℕ) (x : H), z * r p ^ n = r x := by
    obtain ⟨z, rfl⟩ := residue_surjective z
    obtain ⟨n, x, hx⟩ := loc_surj (H := H) (p := p) z
    exact ⟨n, x, by rw [RingHom.comp_apply, RingHom.comp_apply, ← hx, map_mul, map_pow]⟩
  refine IsSepClosed.of_exists_root _ fun g hg hi hsep ↦ ?_
  obtain ⟨k, hk⟩ := lift_common r (p : H) hs g hg
  have hm : (g.scaleRoots (r p ^ k)).Monic := (monic_scaleRoots_iff _).mpr hg
  obtain ⟨G, hG, hGd, hGm⟩ := lifts_and_natDegree_eq_and_monic hk hm
  suffices ∃ x, G.eval x = 0 by
    obtain ⟨x, hx⟩ := this
    refine ⟨(r p ^ k)⁻¹ * r x, ?_⟩
    have h1 : (g.scaleRoots (r p ^ k)).eval (r x) = 0 := by
      rw [← hG, eval_map_apply, hx, map_zero]
    have h2 := scaleRoots_eval_mul g ((r p ^ k)⁻¹ * r x) (r p ^ k)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ h0), h1] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ h0))
  obtain ⟨a, b, hab⟩ := separable_scale g hsep (r p ^ k) (pow_ne_zero _ h0)
  obtain ⟨n, A, hA⟩ := clear r (p : H) hs a
  obtain ⟨n', B, hB⟩ := clear r (p : H) hs b
  have hbez (y : H) : ((p : H)^n' * A.eval y) * G.eval y +
      ((p : H)^n * B.eval y) * G.derivative.eval y - (p : H)^(n+n') ∈ h.deep := by
    have e : C ((p : H)^n') * A * G + C ((p : H)^n) * B * derivative G - C ((p : H)^(n+n')) ∈
        RingHom.ker (mapRingHom r) := by
      have hpw (k : ℕ) : r ((p : H) ^ k) = r p ^ k := map_pow r _ k
      rw [RingHom.mem_ker]
      simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        map_C, hA, hB, ← derivative_map, hG, hpw]
      have : C (r p ^ (n+n')) = C (r p ^ n) * C (r p ^ n') := by rw [pow_add, C_mul]
      rw [this]
      linear_combination C (r p ^ n) * C (r p ^ n') * hab
    have e' := congrArg (eval (r y)) (RingHom.mem_ker.mp e)
    rw [coe_mapRingHom, eval_map_apply, eval_zero, hker] at e'
    simpa using e'
  set c := n + n'
  obtain ⟨F, hF, hFd, hFG⟩ := approx p f (2*c+1) (h.surj _) G hGm
  obtain ⟨v, hv⟩ := hV.exists_root F hF (by
    rw [hFd, hGd, natDegree_scaleRoots]; exact hi.natDegree_pos)
  obtain ⟨z, hz⟩ := hFG v
  rw [hv, map_zero, sub_zero] at hz
  obtain ⟨t, ht⟩ := (h.mem_deep _).mp (hbez (f v)) (c+1)
  have hu := h.unit_add (t - (p : H)^n' * A.eval (f v) * p ^ c * z)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hD : G.derivative.eval (f v) * ((p : H)^n * B.eval (f v) * w) = (p : H)^c := by
    have : (p : H)^n * B.eval (f v) * G.derivative.eval (f v) =
        (p : H)^c * (1 + p * (t - (p : H)^n' * A.eval (f v) * p ^ c * z)) := by
      rw [hz] at ht
      linear_combination ht
    linear_combination w * this + (p : H)^c * hw
  refine newton G (f v) (((p : H)^n * B.eval (f v) * w)^2) (p * z) ?_ ?_
  · exact Ideal.mul_mem_right _ _ h.p_mem
  · rw [hz]
    have : (p : H)^(2*c+1) = p * ((p : H)^c)^2 := by ring
    rw [this, ← hD]; ring

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Inverting `p` in a henselian ring which agrees with an absolutely
integrally closed valuation domain modulo powers of `p` gives a strictly henselian local ring. -/
public theorem loc_strict (h : NearValuation p f) (hV : IsAbsolutelyIntegrallyClosed V) : StrictlyHenselianLocalRing L := by
  have := (loc_local (L := L) h).1
  have := loc_henselian (L := L) h
  have := loc_sep (L := L) h hV
  exact { }

end Residue
end Masullo.Complete.BettiLattices.FormalGluing.Support
