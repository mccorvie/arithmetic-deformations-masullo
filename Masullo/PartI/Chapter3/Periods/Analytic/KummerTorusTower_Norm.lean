module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Basis
public import TauCeti.Algebra.MonoidAlgebra.GaussNorm
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.ValuedField
import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Norm_Imports

/-!
# The Gauss absolute value on the completed integral torus

A nonzero element has a nonzero reduction at some precision. From this
precision onwards the norms of all polynomial representatives coincide.
This permits passage to the completion without a model of restricted series.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open Filter Topology AddMonoidAlgebra Ideal
open scoped NormedField Valued

section Extension

variable {S : Type} [CommRing S] (p : ℕ) {c : ℝ} (v : AbsoluteValue S ℝ)

local notation "A" => PComp(p, S)
local notation "ι" => algebraMap S A

private theorem stable (hna : IsNonarchimedean v)
    (hv : ∀ k : ℕ, ∀ a, v a ≤ c ^ k ↔ (p : S) ^ k ∣ a)
    {x : A} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k : ℕ in atTop, ∀ a, (p : A) ^ k ∣ x - ι a → v a = r := by
  have := complete p S
  have h : ∃ n : ℕ, ¬ (p : A) ^ n ∣ x := by
    by_contra! h
    exact hx (eq_of_dvd p (fun n => by rw [sub_zero]; exact h n))
  obtain ⟨n, hn⟩ := h
  obtain ⟨b, hb⟩ := approx p n x
  have hlt : c ^ n < v b := by
    by_contra! h
    exact hn (by simpa only [sub_add_cancel] using dvd_add hb ((dvd_iff p n b).mpr ((hv n b).mp h)))
  have hb0 : b ≠ 0 := by
    intro e
    rw [e, map_zero, sub_zero] at hb
    exact hn hb
  refine ⟨v b, v.pos hb0, ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  intro a ha
  have hd : (p : A) ^ n ∣ ι (a - b) := by
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hb ((pow_dvd_pow _ hk).trans ha)
  have he := hna.add_eq_right_of_lt v.map_neg
    (((hv n _).mpr ((dvd_iff p n _).mp hd)).trans_lt hlt)
  rwa [sub_add_cancel] at he

private theorem normLimit (hc : 0 < c) (hc' : c < 1) (hna : IsNonarchimedean v)
    (hv : ∀ k : ℕ, ∀ a, v a ≤ c ^ k ↔ (p : S) ^ k ∣ a) (x : A) :
    ∃ r : ℝ, (r = 0 ↔ x = 0) ∧ ∀ a : ℕ → S, (∀ k, (p : A) ^ k ∣ x - ι (a k)) →
      Tendsto (fun k => v (a k)) atTop (𝓝 r) := by
  by_cases hx : x = 0
  · subst x
    refine ⟨0, iff_of_true rfl rfl, fun a ha =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc') (fun k => v.nonneg (a k)) ?_⟩
    intro k
    exact (hv k _).mpr ((dvd_iff p k _).mp (by simpa only [zero_sub, dvd_neg] using ha k))
  obtain ⟨r, hr, he⟩ := stable p v hna hv hx
  refine ⟨r, iff_of_false hr.ne' hx, fun a ha => tendsto_const_nhds.congr' ?_⟩
  exact he.mono fun k hk => (hk _ (ha k)).symm

/-- Extension of a nonarchimedean absolute value with p-adic closed balls.
The radius of the k-th lattice is unchanged. -/
theorem extendNorm (hc : 0 < c) (hc' : c < 1) (hna : IsNonarchimedean v)
    (hv : ∀ k : ℕ, ∀ a, v a ≤ c ^ k ↔ (p : S) ^ k ∣ a) :
    ∃ w : AbsoluteValue A ℝ, IsNonarchimedean w ∧ (∀ a, w (ι a) = v a) ∧
      ∀ k : ℕ, ∀ x, w x ≤ c ^ k ↔ (p : A) ^ k ∣ x := by
  choose w hw ht using normLimit p v hc hc' hna hv
  choose a ha using fun (x : A) (k : ℕ) => approx p k x
  have t (x : A) := ht x (a x) (ha x)
  have hn (x : A) : 0 ≤ w x := ge_of_tendsto' (t x) fun _ => v.nonneg _
  have hu : IsNonarchimedean w := by
    intro x y
    apply le_of_tendsto_of_tendsto' (ht _ (fun k => a x k + a y k) ?_) ((t x).max (t y))
      (fun k => hna _ _)
    intro k
    rw [map_add, add_sub_add_comm]
    exact dvd_add (ha _ _) (ha _ _)
  have hm (x y : A) : w (x*y) = w x * w y := by
    refine tendsto_nhds_unique (ht _ (fun k => a x k * a y k) ?_)
      (((t x).mul (t y)).congr' (Eventually.of_forall fun k => (map_mul v _ _).symm))
    intro k
    rw [map_mul, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, map_mul]
    congr 1
    · exact Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (ha x k))
    · exact Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (ha y k))
  let W : AbsoluteValue A ℝ := ⟨⟨w, hm⟩, hn, fun {x} => hw x,
    fun x y => (hu x y).trans (max_le_add_of_nonneg (hn x) (hn y))⟩
  refine ⟨W, hu, fun b => tendsto_nhds_unique
    (ht (ι b) (fun _ => b) (fun k => by rw [sub_self]; exact dvd_zero _)) tendsto_const_nhds, ?_⟩
  intro k x
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact iff_of_true (pow_nonneg hc.le _) (dvd_zero _)
  obtain ⟨r, _, hr⟩ := stable p v hna hv hx
  have he : w x = r := tendsto_nhds_unique (t x)
    (tendsto_const_nhds.congr' (hr.mono fun n h => (h _ (ha x n)).symm))
  obtain ⟨n, h, hkn⟩ := (hr.and (eventually_ge_atTop k)).exists
  change w x ≤ _ ↔ _
  rw [he, ← h _ (ha x n), hv, ← dvd_iff p]
  have hd := (pow_dvd_pow (p : A) hkn).trans (ha x n)
  exact ⟨fun h => by simpa only [sub_add_cancel] using dvd_add hd h,
    fun h => by simpa only [sub_sub_cancel] using dvd_sub h hd⟩

end Extension

section Gauss

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  (M : Type) [AddCommGroup M] [UniqueSums M]

/-- The absolute value on the ring of integers, with values in ℝ. -/
@[expose] def coeffNorm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :
    AbsoluteValue 𝒪[K] ℝ where
  toFun a := ‖(a : K)‖
  map_mul' _ _ := norm_mul _ _
  nonneg' _ := norm_nonneg _
  eq_zero' a := norm_eq_zero.trans ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  add_le' _ _ := norm_add_le _ _

theorem gauss_dvd (p k : ℕ) (a : AddMonoidAlgebra 𝒪[K] M) :
    gaussNorm (coeffNorm K) a ≤ ‖(p : K)‖ ^ k ↔ (p : AddMonoidAlgebra 𝒪[K] M) ^ k ∣ a := by
  have h := AddMonoidAlgebra.mem_ideal_smul_top_iff (I := span {(p : 𝒪[K]) ^ k}) (x := a)
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_span,
    Set.image_singleton, map_pow, map_natCast, mem_span_singleton] at h
  rw [h, gaussNorm_le_iff _ (pow_nonneg (norm_nonneg _) _)]
  apply forall_congr'
  intro i
  rw [mem_span_singleton, (Valuation.integer.integers (NormedField.valuation (K := K))).dvd_iff_le,
    ← norm_pow]
  rw [map_pow (algebraMap (NormedField.valuation (K := K)).integer K), map_natCast]
  rfl

/-- Multiplicativity and the exact closed balls of the completed Gauss norm. -/
theorem gauss (p : ℕ) (h0 : 0 < ‖(p : K)‖) (h1 : ‖(p : K)‖ < 1) :
    ∃ w : AbsoluteValue Torus(p, 𝒪[K], M) ℝ, IsNonarchimedean w ∧
      (∀ a : AddMonoidAlgebra 𝒪[K] M, w (algebraMap _ _ a) = gaussNorm (coeffNorm K) a) ∧
      ∀ k : ℕ, ∀ x, w x ≤ ‖(p : K)‖ ^ k ↔ (p : Torus(p, 𝒪[K], M)) ^ k ∣ x := by
  have hu : IsNonarchimedean (coeffNorm K) :=
    fun a b => IsUltrametricDist.norm_add_le_max (a : K) (b : K)
  have : IsAbsoluteValue (gaussNorm (coeffNorm K) : AddMonoidAlgebra 𝒪[K] M → ℝ) :=
    gaussNorm_isAbsoluteValue hu
  exact extendNorm p (IsAbsoluteValue.toAbsoluteValue _) h0 h1
    (isNonarchimedean_gaussNorm _ hu) (gauss_dvd M p)

end Gauss

end Masullo.Foundations.PrismaticSite.KummerTorus
