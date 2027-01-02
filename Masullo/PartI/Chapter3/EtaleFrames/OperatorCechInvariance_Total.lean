module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Strict

/-!
# Detection by the strict Čech total

Paper: Complete I.3.5.3.1, pp. 102–103. The single-arrow test suffices for
all morphisms in the original universe of parameters. No enlargement of the
coefficients of the cochain complexes is needed.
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

variable {A} (T : Total A)

theorem Total.invert {x y : S} (f : x ⟶ y) (h : QuasiIso ((totals A).map f)) :
    ((nerve.edgeMk f).map T.functor).IsEquivalence := by
  let W : ULift.{1} (Fin 2) ⥤ S := ULift.downFunctor ⋙ ComposableArrows.mk₁ f
  let g := (ULift.upFunctor : Fin 2 ⥤ ULift.{1} (Fin 2)).map
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  have he : W.map g = f := rfl
  have hq : QuasiIso ((W ⋙ totals A).map g) := by
    change QuasiIso ((totals A).map (W.map g))
    rw [he]
    exact h
  have hi := T.invert_over W g hq
  rw [he] at hi
  exact hi

end Masullo.Complete.EInfinity.CechLimit
