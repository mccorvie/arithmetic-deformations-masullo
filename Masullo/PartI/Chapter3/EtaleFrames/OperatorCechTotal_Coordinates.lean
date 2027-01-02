module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Projection
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Curry

/-!
# Recovery of the original comparison at each parameter and index

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison used in the leg
equations has exactly the prescribed components on the original product category.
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

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ky" => nerve (ULift J : Type 1)
variable {A B : S × J ⥤ ChainAlgebra R}

open AlgebraRoof.Family

local notation "whole(" F ")" => (nerveMap F ≫ OperatorRealization.algebras R)
local notation "paired(" F ")" => pt(pair S J ≫ whole(F))
variable (z : Edge (point A) (point B))

theorem double_evaluation (s : (nerve S) _⦋0⦌) (x : (Ky) _⦋0⦌) :
    ((evaluate (compareFamilies z) x).map (evalAt s (D₀).obj)).edge =
      (z.map (evalAt ((pair S J).app _ (s, x)) (D₀).obj)).edge := by
  have h : (pre (pair S J)).app (D₀).obj ≫ ihomCurry (nerve S) (Ky) (D₀).obj ≫
      evalAt x _ ≫ evalAt s (D₀).obj = evalAt ((pair S J).app _ (s, x)) (D₀).obj := by
    rw [curry_evaluate, pre_eval]
  exact congrArg (fun f => f.app (op ⦋1⦌) z.edge) h

theorem pair_obj (s : S) (j : J) :
    (pair S J).app (op ⦋0⦌) (nerveEquiv.symm s, nerveEquiv.symm (ULift.up j)) =
      nerveEquiv.symm (s, j) := by
  apply nerveEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem double_object (s : S) (j : J) :
    ((evaluate (compareFamilies z) (nerveEquiv.symm (ULift.up j))).map
      (evalAt (nerveEquiv.symm s) (D₀).obj)).edge =
      (z.map (evalAt (K := nerve (S × J)) (nerveEquiv.symm (s, j)) (D₀).obj)).edge := by
  refine (double_evaluation z (nerveEquiv.symm s) (nerveEquiv.symm (ULift.up j))).trans ?_
  exact congrArg (fun v => (z.map (evalAt v (D₀).obj)).edge) (pair_obj s j)

end Masullo.Complete.EInfinity.CechLimit
