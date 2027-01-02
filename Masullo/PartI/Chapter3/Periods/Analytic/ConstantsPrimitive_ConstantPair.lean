module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantStep

/-!
# The two short exact sequences of the actual constant tower

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply the exact constant sheaf functor to the coefficient sequences.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow TiltedCech

variable (p : ℕ) [Fact p.Prime]

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "M(" k ")" => ZMod (p ^ (k : ℕ))
local notation "T(" k ")" => via (modPower p k)

variable {B : Type 1} [Category.{0} B] [HasFiniteLimits B] (V : Data B)
local notation "K" => constantSheaf (EtaleSite V) (ModuleCat R : Type 2)
local notation "X" => constantTower V p
local notation "σ" => successor

private theorem constant_short {A B' E : ModuleCat.{1} R} {f : A ⟶ B'} {g : B' ⟶ E}
    (h : ∃ w, (ShortComplex.mk f g w).ShortExact) :
    ∃ w, (ShortComplex.mk ((K).map f) ((K).map g) w).ShortExact := by
  have : PreservesFiniteLimits K := by
    unfold constantSheaf
    infer_instance
  obtain ⟨w,hw⟩ := h
  exact ⟨_,hw.map_of_exact (K)⟩

/-- The successive quotients of the tower of constant sheaves by p
and by p² are the two named finite levels. -/
theorem constantTower_pair : exactPair p (constantTower V p) := by
  let a := raiseTower p V
  have h₁ : ∃ w, (ShortComplex.mk a (start (σ ⋙ X)) w).ShortExact := by
    apply short_of_levels
    intro k
    change ∃ w, (ShortComplex.mk ((K).map (raise p k))
      ((X).map (homOfLE (Nat.le_add_left 1 k)).op) w).ShortExact
    erw [constantTower_map]
    exact constant_short p V (short_one p k)
  have h₂ : ∃ w, (ShortComplex.mk (a ≫ Functor.whiskerLeft σ a)
      (start (σ ⋙ σ ⋙ X)) w).ShortExact := by
    apply short_of_levels
    intro k
    change ∃ w, (ShortComplex.mk ((K).map (raise p k) ≫ (K).map (raise p (k+1)))
      ((X).map (homOfLE (Nat.le_add_left 2 k)).op) w).ShortExact
    erw [constantTower_map, ← Functor.map_comp]
    exact constant_short p V (short_two p k)
  exact ⟨a, h₁.choose, h₂.choose, h₁.choose_spec, raiseTower_transition p V, h₂.choose_spec⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite
