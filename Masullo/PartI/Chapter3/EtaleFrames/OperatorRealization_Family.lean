module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Singleton

/-!
# Positive operators with parameters

The positive diagram is functorial simultaneously in the chain algebra and the operator.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorRealization

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

/-- Forget just the finite labels. -/
@[expose] def forget (R : CommRingCat.{0}) :
    ChainAlgebra R × positive.FullSubcategory ⥤ ChainAlgebra R × FinPointed.{1} :=
  Union.withParam OperatorLabels.arity (ChainAlgebra R)

/-- The labelled diagram of positive algebras, with operators in all arities. -/
@[expose] def family (R : CommRingCat.{0}) : ChainAlgebra R × positive.FullSubcategory ⥤
    CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ) :=
  (𝟭 (ChainAlgebra R)).prod positive.ι ⋙ diagram R

/-- Arity of an operator in a family. -/
@[expose] def base (R : CommRingCat.{0}) : ChainAlgebra R × FinPointed.{1} ⥤ FinPointed.{1} :=
  CategoryTheory.Prod.snd _ _

theorem family_over (R : CommRingCat.{0}) :
    family R ⋙ project R = forget R ⋙ base R := by
  change ((𝟭 (ChainAlgebra R)).prod positive.ι ⋙ diagram R) ⋙ toFinPointed _ = _
  rw [Functor.assoc, diagram_over]
  rfl

theorem family_fixed (A : ChainAlgebra R) {X Y : positive.FullSubcategory} (f : X ⟶ Y) :
    (family R).map (𝟙 A ×ₘ f) = OperatorLax.send (levels A) f.hom :=
  OperatorLax.family_fixed (algebras R) A f.hom

theorem family_parameter {A B : ChainAlgebra R} (g : A ⟶ B) (X : positive.FullSubcategory) :
    (family R).map (g ×ₘ 𝟙 X) =
      OperatorLax.entry (OperatorLax.component ((algebras R).map g)) X.obj :=
  OperatorLax.family_parameter (algebras R) g X.obj

end Masullo.Complete.EInfinity.OperatorRealization
