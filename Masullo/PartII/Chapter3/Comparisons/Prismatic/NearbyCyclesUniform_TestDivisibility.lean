module

public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# What a local injection of valuation rings preserves
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
variable {V W : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing W] [IsDomain W]

/-- A local injection of a valuation ring into a domain preserves
and reflects the entire divisibility relation. -/
theorem test_divisibility (e : V →+* W) (hi : Function.Injective e) (hl : IsLocalHom e)
    (a b : V) : e a ∣ e b ↔ a ∣ b := by
  refine ⟨?_, map_dvd e⟩
  intro h
  rcases ValuationRing.dvd_total a b with h' | ⟨c, rfl⟩
  · exact h'
  by_cases hz : b = 0
  · rw [hz, zero_mul]
  have hn : e b ≠ 0 := fun hb => hz (hi (hb.trans (map_zero e).symm))
  obtain ⟨d, hd⟩ := h
  rw [map_mul, mul_assoc] at hd
  have hc : IsUnit (e c) := isUnit_of_dvd_one
    ⟨d, mul_left_cancel₀ hn ((mul_one _).trans hd)⟩
  exact dvd_trans (mul_dvd_mul_left b ((hl.map_nonunit _ hc).dvd : c ∣ 1)) (by rw [mul_one])

/-- Reflection of divisibility detects both the kernel and the units. -/
theorem local_injection (e : V →+* W) (h : ∀ a b : V, e a ∣ e b ↔ a ∣ b) :
    Function.Injective e ∧ IsLocalHom e := by
  constructor
  · intro a b he
    apply sub_eq_zero.mp
    have ht := h 0 (a - b)
    rw [map_zero, map_sub, he, sub_self] at ht
    exact zero_dvd_iff.mp (ht.mp (dvd_refl _))
  · refine ⟨fun a ha => isUnit_of_dvd_one ((h a 1).mp ?_)⟩
    rw [map_one]
    exact ha.dvd

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
