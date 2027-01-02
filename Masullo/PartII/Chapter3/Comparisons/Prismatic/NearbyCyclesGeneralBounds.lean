module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLimit

/-!
# Divisibility at a separated ultraproduct
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open TensorProduct

universe u

open Filter

variable {p : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, CommRing (T i)]
    {U : Ultrafilter ι} {W R : Type u} [CommRing W] [CommRing R]

theorem Raw.dvd {q : (∀ i, T i) →+* R} (h : Raw U q) (x y : ∀ i, T i)
    (he : q x ∣ q y) : ∀ᶠ i in U, x i ∣ y i := by
  obtain ⟨b, hb⟩ := he
  obtain ⟨z, rfl⟩ := h.1 b
  have hu := (h.2 (y - x * z)).mp (by rw [map_sub, map_mul, hb, sub_self])
  exact hu.mono fun i hi => ⟨z i, sub_eq_zero.mp hi⟩

theorem Raw.nonzero {q : (∀ i, T i) →+* R} (h : Raw U q)
    [Fact p.Prime] [∀ i, TauCeti.IsCell p (T i)] : (p : R) ≠ 0 := by
  intro he
  rw [← map_natCast q, h.2] at he
  obtain ⟨i, hi⟩ := he.exists
  exact TauCeti.IsCell.p_ne_zero (p := p) (V := T i) hi

theorem Raw.nonunit {q : (∀ i, T i) →+* R} (h : Raw U q)
    [Fact p.Prime] [∀ i, TauCeti.IsCell p (T i)] : ¬IsUnit (p : R) := by
  intro he
  obtain ⟨i, hi⟩ := (h.dvd (p : ∀ i, T i) 1 (by rw [map_natCast]; exact he.dvd)).exists
  exact TauCeti.IsCell.not_isUnit_p (p := p) (V := T i) (isUnit_of_dvd_one hi)

theorem Specializes.dvd [IsDomain R] [ValuationRing R] {v : R →+* W}
    (h : Specializes p v) {x y : R} (hx : v x ≠ 0)
    (he : v x ∣ v y) : x ∣ y := by
  obtain ⟨b, hb⟩ := he
  obtain ⟨c, rfl⟩ := h.1 b
  have hz := (h.2 (y - x * c)).mp (by rw [map_sub, map_mul, hb, sub_self])
  have hm : ¬∀ n : ℕ, (p : R) ^ n ∣ x := mt (h.2 x).mpr hx
  push Not at hm
  obtain ⟨n, hne⟩ := hm
  have hd := (ValuationRing.dvd_total _ _).resolve_left hne
  exact (dvd_sub_left (dvd_mul_right _ c)).mp (hd.trans (hz n))

theorem AtLimit.dvd {a : (∀ i, T i) →+* W} (h : AtLimit p U a)
    [Fact p.Prime] [∀ i, TauCeti.IsCell p (T i)]
    {x y : ∀ i, T i} (hx : a x ≠ 0) (he : a x ∣ a y) : ∀ᶠ i in U, x i ∣ y i := by
  obtain ⟨R, _, _, _, _, q, v, hq, hv, rfl⟩ := h
  exact hq.dvd x y (hv.dvd hx he)

theorem AtLimit.unit {a : (∀ i, T i) →+* W} (h : AtLimit p U a)
    [Fact p.Prime] [∀ i, TauCeti.IsCell p (T i)] [Nontrivial W]
    {x : ∀ i, T i} (hx : IsUnit (a x)) : ∀ᶠ i in U, IsUnit (x i) :=
  (h.dvd (y := 1) hx.ne_zero hx.dvd).mono fun _ hi => isUnit_of_dvd_one hi

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
