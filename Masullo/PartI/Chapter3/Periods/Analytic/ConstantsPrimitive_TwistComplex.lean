module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundaryShift

/-!
# The integral twists of Artin–Schreier

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The power p on scalars makes the third transition the p-th
power of the second. The inclusion of constants is held fixed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C]
    {L N : C} (v : L ⟶ N) (u : N ⟶ N) (r : ℕ → (N ⟶ N))
    (p : ℕ) [Fact p.Prime]


theorem twist_add (hr : ∀ a b, r a ≫ r b = r (a + b)) (n m : ℕ) :
    (v ≫ r n) ≫ r m = v ≫ r (n + m) := by rw [Category.assoc, hr]

theorem twist_power (n : ℕ) : n + n * (p - 1) = n * p := by
  have hp := (Fact.out : p.Prime).pos
  have h : 1 + (p - 1) = p := by omega
  have := congrArg (n * ·) h
  rwa [Nat.mul_add, Nat.mul_one] at this

theorem twist_zero (hr : ∀ a b, r a ≫ r b = r (a + b))
    (hv : v ≫ u = v) (hu : ∀ n, r n ≫ u = u ≫ r (n * p)) (n : ℕ) :
    (v ≫ r n) ≫ (u - r (n * (p-1))) = 0 := by
  rw [Category.assoc, Preadditive.comp_sub, hu, hr, twist_power p,
    Preadditive.comp_sub, ← Category.assoc, hv, sub_self]

theorem twist_change (hr : ∀ a b, r a ≫ r b = r (a + b))
    (hu : ∀ n, r n ≫ u = u ≫ r (n * p)) (n m : ℕ) :
    (u - r (n * (p-1))) ≫ r (m*p) = r m ≫ (u - r ((n+m) * (p-1))) := by
  have he : n * (p-1) + m * p = m + (n + m) * (p-1) := by
    rw [← twist_power p m, Nat.add_mul]
    omega
  rw [Preadditive.sub_comp, Preadditive.comp_sub, hu, hr, hr, he]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
