module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.Ring

/-!
# Finite precision in a Tate algebra
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

variable (p : ℕ) (V : Type*) [CommRing V] {U : Type*} [CommRing U] [Algebra V U]

/-- An error in the pⁿ multiple of the indicated plus ring. -/
@[expose] def Within (n : ℕ) (x : U) : Prop :=
  ∃ a : V, x = p ^ n * algebraMap V U a

namespace Within

variable {p V} {m n : ℕ} {x y : U}

theorem zero (p : ℕ) (V : Type*) [CommRing V] [Algebra V U] (m : ℕ) :
    Within p V m (0 : U) := ⟨0, by rw [map_zero, mul_zero]⟩

theorem lower (h : Within p V n x) (k : m ≤ n) : Within p V m x := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le k
  exact ⟨p ^ d * a, by rw [map_mul, map_pow, map_natCast, pow_add, mul_assoc]⟩

theorem add (h : Within p V n x) (k : Within p V n y) : Within p V n (x + y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨a + b, by rw [map_add, mul_add]⟩

theorem sub (h : Within p V n x) (k : Within p V n y) : Within p V n (x - y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨a - b, by rw [map_sub, mul_sub]⟩

theorem mul (h : Within p V n x) (k : Within p V n y) : Within p V n (x * y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨a * (p ^ n * b), by simp only [map_mul, map_pow, map_natCast, mul_assoc]⟩

theorem scale (p : ℕ) (V : Type*) [CommRing V] [Algebra V U]
    [IsLocalization.Away (p : V) U] (x : U) (n : ℕ) :
    ∃ m : ℕ, ∀ y : U, Within p V m y → Within p V n (y * x) := by
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (p : V) x
  rw [map_natCast] at hb
  refine ⟨n + k, ?_⟩
  rintro _ ⟨a, rfl⟩
  refine ⟨a * b, ?_⟩
  rw [map_mul, ← hb, pow_add]
  ring

end Within

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
