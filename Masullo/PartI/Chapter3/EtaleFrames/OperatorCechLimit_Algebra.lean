module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Modules
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Total

/-!
# Forgetting a diagram of positive algebras

Paper: Complete I.3.5.3.1, pp. 102–103. The underlying diagram of the realized algebras is equivalent to the localization of the actual singleton evaluation, simultaneously for all objects of the indexing category.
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

variable (A : J ⥤ ChainAlgebra R)

/-- The ordinary diagram, with the level of the indexing objects raised. -/
@[expose] def onAlgebras : nerve (ULift.{1} J) ⟶ nerve (ChainAlgebra R) where
  app _ := ↾fun x => x ⋙ (D ⋙ A)
  naturality _ _ _ := rfl

/-- The whole diagram in derived commutative algebras. -/
@[expose] def realize : nerve (ULift.{1} J) ⟶ (TotalLoc.derivedAlgebras R).obj :=
  onAlgebras A ≫ OperatorRealization.algebras R

theorem singleton :
    Alike (nerveMap (D ⋙ A ⋙ ChainAlgebra.evaluation R) ≫ toSingleton R)
      (realize A ≫ TotalLoc.underlying R) := by
  have := TotalLoc.quasicategory_singleton R
  have h := (alike_iff_exists.mpr (OperatorSingleton.singleton R)).pre (onAlgebras A)
  rw [← Category.assoc] at h
  exact h

theorem modules_limit : Admits (realize A ≫ TotalLoc.underlying R) :=
  (modules (R := R) (A ⋙ ChainAlgebra.evaluation R)).transport (singleton A)

end Masullo.Complete.EInfinity.CechLimit
