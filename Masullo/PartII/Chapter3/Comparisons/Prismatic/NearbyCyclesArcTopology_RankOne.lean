module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import Mathlib.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Completing rank-one valuation tests

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

The cover condition `IsArcAt p` tests all valuation domains of rank at most one in which `p` is a
nonzero nonunit. The punctured arc topology on formal models tests only the `p`-adically complete
ones. Every test of the first kind extends, along an injective local map, to one of the second kind
(`exists_complete`).
-/

public section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe u

section Coarsening

variable {W O : Type u} [CommRing W] [CommRing O] (j : W →+* O) (t : W)

/-- If `t O` lies in the image of `W`, separatedness passes from `W` to `O`. -/
private theorem hausdorff_of_conductor (hj : Function.Injective j)
    (hc : ∀ x : O, ∃ w, j w = j t * x) [IsHausdorff (Ideal.span {t}) W] :
    IsHausdorff (Ideal.span {j t}) O := by
  refine ⟨fun x hx ↦ ?_⟩
  have h (n : ℕ) : ∃ y, x = j t ^ n * y := by
    have := hx n
    rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at this
  have h' (n : ℕ) : ∃ w, x = j (t ^ n * w) := by
    obtain ⟨y, hy⟩ := h (n + 1)
    obtain ⟨w, hw⟩ := hc y
    exact ⟨w, by rw [map_mul, map_pow, hw, hy]; ring⟩
  obtain ⟨w, hw⟩ := h' 0
  rw [pow_zero, one_mul] at hw
  have hz : w = 0 := by
    refine IsHausdorff.haus (I := Ideal.span {t}) inferInstance w fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    obtain ⟨v, hv⟩ := h' n
    exact ⟨v, hj (hw.symm.trans hv)⟩
  rw [hw, hz, map_zero]

/-- If `t O` lies in the image of `W` and `t` is regular on `O`, completeness passes from `W`
to `O`. -/
private theorem complete_of_conductor (hj : Function.Injective j)
    (hc : ∀ x : O, ∃ w, j w = j t * x) (ht : IsRegular (j t))
    [IsAdicComplete (Ideal.span {t}) W] : IsAdicComplete (Ideal.span {j t}) O := by
  have := hausdorff_of_conductor j t hj hc
  have hp : IsPrecomplete (Ideal.span {j t}) O := by
    refine ⟨fun f hf ↦ ?_⟩
    have hf' {m n : ℕ} (h : m ≤ n) : ∃ y, f m - f n = j t ^ m * y := by
      have := hf h
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at this
    choose w hw using fun n ↦ hc (f n)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {t}) inferInstance (f := w) (by
      intro m n h
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      obtain ⟨y, hy⟩ := hf' h
      obtain ⟨v, hv⟩ := hc y
      refine ⟨v, hj ?_⟩
      rw [map_sub, hw, hw, map_mul, map_pow, hv, ← mul_sub, hy]
      ring)
    have hL' (n : ℕ) : ∃ v, w n - L = t ^ n * v := by
      have := hL n
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := hL' 1
    have hl : j L = j t * (f 1 - j a) := by
      have := congrArg j ha
      rw [map_sub, hw, map_mul, map_pow, pow_one] at this
      rw [mul_sub, ← this]
      ring
    refine ⟨f 1 - j a, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    obtain ⟨v, hv⟩ := hL' (n + 1)
    obtain ⟨y, hy⟩ := hf' n.le_succ
    have hs : f (n + 1) - (f 1 - j a) = j t ^ n * j v := by
      apply ht.left
      have := congrArg j hv
      rw [map_sub, hw, hl, map_mul, map_pow] at this
      change j t * _ = j t * _
      rw [mul_sub, this]
      ring
    exact ⟨y + j v, by rw [mul_add, ← hy, ← hs]; ring⟩
  exact { toIsHausdorff := this, toIsPrecomplete := hp }

end Coarsening

section Valuation

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]

private theorem radical_prime {t : V} (hu : ¬ IsUnit t) : (Ideal.span {t}).radical.IsPrime :=
  Ideal.IsRadical.isPrime_of_ne_top (Ideal.radical_isRadical _) <| by
    rw [Ne, Ideal.radical_eq_top, Ideal.span_singleton_eq_top]
    exact hu

/-- In a valuation ring of rank at most one, every nonunit has a power divisible by a given
nonzero nonunit. -/
private theorem dvd_pow_of_rank [Ring.KrullDimLE 1 V] {t x : V} (ht : t ≠ 0) (hu : ¬ IsUnit t)
    (hx : ¬ IsUnit x) : ∃ n : ℕ, t ∣ x ^ n := by
  have hr := radical_prime hu
  have hm : (Ideal.span {t}).radical.IsMaximal := by
    rcases Ring.krullDimLE_one_iff.mp ‹Ring.KrullDimLE 1 V› _ hr with h | h
    · exfalso
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at h
      have h0 : t ∈ (⊥ : Ideal V) :=
        h ▸ Ideal.le_radical (Ideal.mem_span_singleton_self t)
      exact ht h0
    · exact h
  have hx' : x ∈ (Ideal.span {t}).radical := by
    rw [IsLocalRing.eq_maximalIdeal hm]
    exact (IsLocalRing.mem_maximalIdeal x).mpr hx
  obtain ⟨n, hn⟩ := hx'
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

private theorem rank_localization (t : V) [IsHausdorff (Ideal.span {t}) V]
    (r : Ideal V) [r.IsPrime] (hr : r = (Ideal.span {t}).radical) :
    Ring.KrullDimLE 1 (Localization.AtPrime r) := by
  let W := Localization.AtPrime r
  refine Ring.KrullDimLE.mk₁' fun I hI0 hI ↦ ?_
  let J := I.comap (algebraMap V W)
  have hj : J.IsPrime := Ideal.comap_isPrime _ I
  have hle : J ≤ r := Set.disjoint_compl_left_iff_subset.mp
    ((IsLocalization.isPrime_iff_isPrime_disjoint r.primeCompl W I).mp hI).2
  have hn : J ≠ ⊥ := fun h ↦ hI0 <| by
    dsimp only [J] at h
    rw [← IsLocalization.map_under r.primeCompl W I, Ideal.under, h, Ideal.map_bot]
  obtain ⟨b, hb, hb0⟩ := J.ne_bot_iff.mp hn
  obtain ⟨n, hd⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := t) hb0
  have he : J = r := le_antisymm hle (by
    rw [hr, hj.radical_le_iff, Ideal.span_singleton_le_iff_mem]
    exact hj.mem_of_pow_mem n (J.mem_of_dvd hd hb))
  dsimp only [J] at he
  rw [← IsLocalization.map_under r.primeCompl W I, Ideal.under, he,
    Localization.AtPrime.map_eq_maximalIdeal]
  exact IsLocalRing.maximalIdeal.isMaximal W

/-- A complete valuation ring has a complete coarsening of rank at most one in which the
parameter is still a nonzero nonunit. -/
private theorem coarsen_complete (t : V) [IsAdicComplete (Ideal.span {t}) V] (ht : t ≠ 0)
    (hu : ¬ IsUnit t) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O)
      (_ : Ring.KrullDimLE 1 O) (j : V →+* O), Function.Injective j ∧
      j t ≠ 0 ∧ ¬ IsUnit (j t) ∧ IsAdicComplete (Ideal.span {j t}) O := by
  let r := (Ideal.span {t}).radical
  have hr : r.IsPrime := radical_prime hu
  have htr : t ∈ r := Ideal.le_radical (Ideal.mem_span_singleton_self t)
  let O := Localization.AtPrime r
  let j := algebraMap V O
  have hi : Function.Injective j := IsLocalization.injective O r.primeCompl_le_nonZeroDivisors
  have h0 : j t ≠ 0 := (map_ne_zero_iff _ hi).mpr ht
  refine ⟨O, inferInstance, inferInstance, inferInstance, rank_localization t r rfl, j, hi, h0,
    fun h ↦ (IsLocalization.AtPrime.isUnit_to_map_iff O r t).mp h htr,
    complete_of_conductor j t hi (fun x ↦ ?_) (isRegular_iff_ne_zero.mpr h0)⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj r.primeCompl x
  have hd : (s : V) ∣ t := (ValuationRing.dvd_total (s : V) t).resolve_right fun h ↦
    s.property (r.mem_of_dvd h htr)
  obtain ⟨c, hc⟩ := hd
  refine ⟨a * c, ?_⟩
  have hs' : x * j s = j a := hs
  rw [map_mul, ← hs', hc, map_mul]
  ring

/-- Every rank-one test for covers at `p` extends, along an injective local map, to a
`p`-adically complete one. -/
theorem exists_complete (p : ℕ) [Ring.KrullDimLE 1 V] (hp : (p : V) ≠ 0)
    (hu : ¬ IsUnit (p : V)) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O)
      (_ : Ring.KrullDimLE 1 O) (j : V →+* O), Function.Injective j ∧ IsLocalHom j ∧
      (p : O) ≠ 0 ∧ ¬ IsUnit (p : O) ∧ IsAdicComplete (Ideal.span {(p : O)}) O := by
  obtain ⟨W, _, _, _, _, a, hc, hn, hl⟩ :=
    TauCeti.exists_isAdicComplete_of_isLocalRing (isRegular_iff_ne_zero.mpr hp) hu
  have hw : ¬ IsUnit (a (p : V)) := fun h ↦ hu (isUnit_of_map_unit a _ h)
  obtain ⟨O, _, _, _, _, j, hj, h0, h1, h2⟩ := coarsen_complete (a (p : V)) hn hw
  have hcomp : j (a (p : V)) = (p : O) := by rw [map_natCast, map_natCast]
  rw [hcomp] at h0 h1 h2
  have hloc : ∀ x : V, ¬ IsUnit x → ¬ IsUnit (j (a x)) := by
    intro x hx h
    obtain ⟨n, c, hc⟩ := dvd_pow_of_rank hp hu hx
    apply h1
    have he : j (a x) ^ n = (p : O) * j (a c) := by
      rw [← map_pow, ← map_pow, hc, map_mul, map_mul, hcomp]
    exact isUnit_of_mul_isUnit_left (he ▸ h.pow n)
  refine ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, j.comp a, ?_,
    ⟨fun x hx ↦ by_contra fun h ↦ hloc x h hx⟩, h0, h1, h2⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  by_cases hux : IsUnit x
  · exact (hux.map (j.comp a)).ne_zero hx
  · obtain ⟨n, c, hc⟩ := dvd_pow_of_rank hx0 hux hu
    have h : j (a (p : V)) ^ n = j (a x) * j (a c) := by
      rw [← map_pow, ← map_pow, hc, map_mul, map_mul]
    rw [hcomp, show j (a x) = 0 from hx, zero_mul] at h
    exact pow_ne_zero n h0 h

end Valuation

end Masullo.Foundations.PrismaticSite.ArcTopology
