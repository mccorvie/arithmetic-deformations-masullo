module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Cones

/-!
# Transporting the cone of complexes of strings

Paper: Complete I.3.5.3.1, pp. 102–103. An equivalence between the DG
nerve model and the arity-one fibre takes the strict cone of strings to a
pointwise limit of the underlying family.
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


open AlgebraTotalization DiscreteResolution
variable {C : Type 1} [Category.{0} C] (W : C ⥤ S)
variable (A : S × J ⥤ ChainAlgebra R)

local notation "E" => ChainAlgebra.evaluation R

variable {A} (T : Total A)
theorem Total.forgetOver_point :
    apexFunctor (T.forgetOver W) = raiseNerve W ≫ T.functor ≫ TotalLoc.underlying R := by
  rw [forgetOver, ← Category.assoc, apexFunctor_map, ← Category.assoc]
  congr 1
  refine (Equiv.eq_symm_apply _).1 ((apex_comp T.cone _).trans ?_)
  exact (congrArg _ T.at_apex.symm).trans (pre_app_app_ihomObj₀Equiv_symm _ _)

end Masullo.Complete.EInfinity.CechLimit
