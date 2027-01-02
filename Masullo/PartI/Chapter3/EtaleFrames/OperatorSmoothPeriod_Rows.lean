module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Local

/-!
# Totalizing every row of a strict diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Retain the arrows between rows, as well as their dependence on a large parameter.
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

open OperatorSingleton
attribute [local instance] HasDerivedCategory.standard

namespace Rows

open CategoryTheory.Functor
variable {W : Type} [Category.{0} W]

theorem curry_post {A B C E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* E] (V : A × B ⥤ C) (G : C ⥤ E) :
    curry.obj (V ⋙ G) = curry.obj V ⋙ (whiskeringRight B C E).obj G := rfl

/-- Regard a diagram of families as a single family. -/
@[expose] def together (V : W ⥤ S × J ⥤ ChainAlgebra R) :
    (W × S) × J ⥤ ChainAlgebra R :=
  uncurry.obj (uncurry.obj (V ⋙ curry))

/-- Apply singleton evaluation, then totalize by the complex of strings. -/
@[expose] def complex (R : CommRingCat.{0}) (J : Type) [Category.{0} J] :
    (J ⥤ ChainAlgebra R) ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  (whiskeringRight J _ _).obj (ChainAlgebra.evaluation R) ⋙ totalFunctor R J

/-- Totalize in the last parameter, retaining the other variables. -/
@[expose] def collect (R : CommRingCat.{0}) (S : Type 1) [SmallCategory S]
    (J : Type) [Category.{0} J] :
    (S × J ⥤ ChainAlgebra R) ⥤ S ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  curry ⋙ (whiskeringRight S _ _).obj (complex R J)

theorem collect_obj (A : S × J ⥤ ChainAlgebra R) :
    (collect R S J).obj A = totals A := rfl

theorem together_totals (V : W ⥤ S × J ⥤ ChainAlgebra R) :
    curry.obj (totals (together V)) = V ⋙ collect R S J := by
  change curry.obj (curry.obj (uncurry.obj (uncurry.obj (V ⋙ curry))) ⋙ complex R J) = _
  rw [curry_obj_uncurry_obj, curry_post, curry_obj_uncurry_obj]
  rfl

end Rows

end Masullo.Complete.EInfinity.CechLimit
