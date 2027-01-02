module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Restrict

/-!
# Evaluation after currying

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluating a map of two-variable diagrams
at both a parameter and an index recovers its original component. This identity
holds already at the level of maps of simplicial sets.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory


open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

theorem curry_evaluate {X Y Z : SSet.{1}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    ihomCurry X Y Z ≫ evalAt y ((ihom X).obj Z) ≫ evalAt x Z =
      evalAt (show (X ⊗ Y) _⦋0⦌ from (x, y)) Z := by
  rw [ihomCurry, ← Category.assoc, SSet.curry_evalAt, ← curry_natural_left,
    SSet.curry_evalAt, evalAt_eq, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ (ihom.ev (X ⊗ Y)).app Z)
  apply NatTrans.ext
  funext n
  rfl

end Masullo.Complete.EInfinity.CechLimit
