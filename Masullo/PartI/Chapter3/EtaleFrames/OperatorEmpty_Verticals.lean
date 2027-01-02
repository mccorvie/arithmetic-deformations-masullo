module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Input
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# The terminal input for an empty chart

Paper: Complete I.3.5.3.1, pp. 102–103. Every diagram of compatible evaluations extends canonically by the
identity of the terminal commutative chain algebra.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty

open CategoryTheory CategoryTheory.Limits Masullo.ADII.Higher HomologicalComplex

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

open Levels AlgebraRoof.Family
variable (μ : R)
local notation "nilA" => OperatorEmpty.terminal R
local notation "ev" => ChainAlgebra.evaluation R

local notation "In" => ObjectProperty.FullSubcategory (allowed μ)

/-- The unique square to the zero evaluation. -/
@[expose] def killInput (X : In) : X ⟶ emptyInput R μ :=
  ObjectProperty.homMk (Arrow.homMk (kill R _) (kill R _) (kill_unique R _ _))

/-- Universal property of the empty input in the full category of allowable evaluations. -/
def emptyTerminal : IsTerminal (emptyInput R μ) := by
  refine IsTerminal.ofUniqueHom (killInput R μ) ?_
  intro X f
  apply ObjectProperty.hom_ext
  exact Arrow.hom_ext _ _ (kill_unique R _ _) (kill_unique R _ _)

variable {C : Type 1} [SmallCategory C] (F : C ⥤ (allowed μ).FullSubcategory)

/-- Adjoin the empty chart to any diagram of allowable inputs. -/
@[expose] def extend : WithTerminal C ⥤ (allowed μ).FullSubcategory :=
  WithTerminal.liftToTerminal F (emptyTerminal R μ)

theorem extend_incl : WithTerminal.incl ⋙ extend R μ F = F := rfl

theorem extend_star : (extend R μ F).obj WithTerminal.star = emptyInput R μ := rfl

end Masullo.Complete.EInfinity.OperatorEmpty
