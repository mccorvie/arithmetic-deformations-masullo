module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantPair

/-!
# The short exact sequence of constant sheaves modulo p²

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Work with the transition and inclusion of constants from the original
inverse system and its shift by one place.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow TiltedCech

variable (p : ℕ) [Fact p.Prime]

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "M(" k ")" => ZMod (p ^ (k : ℕ))
local notation "T(" k ")" => via (modPower p k)

open Primitive.Finite
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
local notation "K" => constantSheaf (EtaleSite S) (ModuleCat R : Type 2)

private theorem reduce_eq :
    reduce p 1 = Finite.project p (Nat.le_add_left 1 1) := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨z,rfl⟩ := repr_int p 2 x
  exact (reduce_int p 1 z).trans (project_int p _ z).symm

/-- The coefficient sequence on the small étale site. -/
theorem constant_modSquare :
    ∃ w, (ShortComplex.mk ((K).map (raise p 1)) ((K).map (reduce p 1)) w).ShortExact := by
  have : PreservesFiniteLimits K := by
    unfold constantSheaf
    infer_instance
  rw [reduce_eq]
  obtain ⟨w,hw⟩ := short_one p 1
  exact ⟨_,hw.map_of_exact K⟩

theorem reduce_raise_constant :
    (K).map (reduce p 1) ≫ (K).map (raise p 1) = p • 𝟙 ((K).obj T(2)) := by
  rw [← Functor.map_comp, reduce_raise, Functor.map_nsmul, CategoryTheory.Functor.map_id]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
