module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ShortExact
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Pointwise

/-!
# The inclusion of the constant tower in its tail

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compute the actual maps of the constant tower on the étale site.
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

private theorem constantTower_succ (k : ℕ) :
    (X).map (homOfLE (Nat.le_succ k)).op = (K).map (reduce p k) :=
  Functor.ofOpSequence_map_homOfLE_succ («X» := fun n => (K).obj T(n))
    (fun n => (K).map (reduce p n)) k

theorem constantTower_map {j k : ℕ} (h : j ≤ k) :
    (X).map (homOfLE h).op = (K).map (project p h) := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [project_id, CategoryTheory.Functor.map_id]
    exact (congrArg (X).map (Subsingleton.elim _ (𝟙 (op j)))).trans ((X).map_id _)
  | succ k h ih =>
    have he : (homOfLE (h.trans (Nat.le_succ k))).op =
        (homOfLE (Nat.le_succ k)).op ≫ (homOfLE h).op := Subsingleton.elim _ _
    erw [he, Functor.map_comp, constantTower_succ, ih, ← Functor.map_comp, reduce_project]

/-- The inclusion is the map of towers induced by multiplication by p. -/
@[expose] def raiseTower : X ⟶ σ ⋙ X :=
  NatTrans.ofOpSequence (fun k => (K).map (raise p k)) (by
    intro k
    change (X).map (homOfLE (Nat.le_succ k)).op ≫ (K).map (raise p k) =
      (K).map (raise p (k+1)) ≫ (X).map (homOfLE (Nat.le_succ (k+1))).op
    erw [constantTower_succ, constantTower_succ, ← Functor.map_comp,
      ← Functor.map_comp, reduce_raise, raise_reduce])

theorem raiseTower_transition : raiseTower p V ≫ transition X = p • 𝟙 X := by
  apply nsmul_tower
  intro k
  change (K).map (raise p k) ≫ (X).map (homOfLE (Nat.le_succ k)).op = p • 𝟙 ((K).obj T(k))
  erw [constantTower_succ, ← Functor.map_comp, raise_reduce, Functor.map_nsmul,
    CategoryTheory.Functor.map_id]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite
