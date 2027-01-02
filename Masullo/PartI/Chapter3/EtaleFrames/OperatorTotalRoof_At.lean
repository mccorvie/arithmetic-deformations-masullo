module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Strict

/-!
# The coherent row changes

Paper: Complete I.3.5.3.1, pp. 102–103. Read a row by fixing one parameter. A termwise equivalence gives an equivalence of the rows of algebra limits.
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

open OperatorDescent OperatorDescent.Strings AlgebraRoof.Family
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {W : Type} [Category.{0} W]

/-- Insert a chosen row, naturally in its index. -/
@[expose] def insertRow (W : Type) [Category.{0} W] (S : Type 1) [SmallCategory S] :
    W ⥤ S ⥤ W × S :=
  CategoryTheory.Functor.curry.obj (𝟭 (W × S))

variable {V : W ⥤ S × J ⥤ ChainAlgebra R} (T : Total (together V))

/-- A row of the totalized diagram of algebras. -/
@[expose] def row (x : W) : nerve S ⟶ (TotalLoc.derivedAlgebras R).obj :=
  nerveMap ((insertRow W S).obj x) ≫ T.functor

/-- The entire coherent transformation between two rows. -/
@[expose] def move {x y : W} (f : x ⟶ y) : Edge pt(row T x) pt(row T y) :=
  AlgebraRoof.Family.mapTransformation T.functor ((insertRow W S).map f)

theorem move_equiv {x y : W} (f : x ⟶ y) (h : Good (V.map f)) :
    (move T f).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras R).property
  exact AlgebraRoof.Family.mapTransformation_equivalence T.functor ((insertRow W S).map f)
    (fun s => T.invert _ (quasi_of_row V f h s))

theorem row_invert (x : W) {s t : S} (g : s ⟶ t)
    (h : QuasiIso ((totals (V.obj x)).map g)) :
    ((nerve.edgeMk g).map (row T x)).IsEquivalence := by
  have hi := T.invert _ (quasi_of_parameter V g x h)
  refine (Edge.isEquivalence_iff_of_edge_eq (e' :=
    (nerve.edgeMk (((insertRow W S).obj x).map g)).map T.functor) ?_).mpr hi
  change (nerveMap ((insertRow W S).obj x) ≫ T.functor).app _ (nerve.edgeMk g).edge =
    T.functor.app _ (nerve.edgeMk _).edge
  rw [NatTrans.comp_app_apply, nerve.edgeMk_edge, nerveMap_app_mk₁, nerve.edgeMk_edge]

end Rows

end Masullo.Complete.EInfinity.CechLimit
