module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Currying

/-!
# Evaluation of the curried diagram

Paper: Complete I.3.5.3.1, pp. 102–103. At any fixed parameter the diagram is precisely the derived realization of the original chain algebras at that parameter.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R

variable (A : S × J ⥤ ChainAlgebra R)

/-- The family member at a parameter. -/
@[expose] def row (s : S) : J ⥤ ChainAlgebra R :=
  CategoryTheory.Prod.sectR s J ⋙ A

theorem family_at (s : S) :
    family A ≫ evalAt (nerveEquiv.symm s) (D₀).obj = realize (row A s) := by
  refine (curry_evalAt (nerveEquiv.symm s) (pair S J ≫ nerveMap A ≫ (Al))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap A ≫ (Al)) (pair_at s))

theorem at_limit (s : S) :
    Admits (family A ≫ evalAt (nerveEquiv.symm s) (D₀).obj) := by
  rw [family_at]
  exact algebras_limit _

end Masullo.Complete.EInfinity.CechLimit
