module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Independence

/-!
# Reading the raised diagram on an ordinary category

Paper: Complete I.3.5.3.1, pp. 102–103. Identify objects and arrows of the restricted cone after changing the universe of morphisms.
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
variable {C : Type 1} [Category.{0} C] (W : C ⥤ S)

theorem raise_vertex (x : C) :
    (raiseNerve W).app (op ⦋0⦌) (nerveEquiv.symm x) = nerveEquiv.symm (W.obj x) :=
  ComposableArrows.ext₀ rfl

theorem diagram_raise {X : SSet.{1}} (p : nerve S ⟶ X) :
    diagram (raiseNerve W ≫ p) = W ⋙ read p := by
  refine CategoryTheory.Functor.ext
    (fun A => congrArg (fun x => SSet.HomotopyCategory.mk (p.app _ x))
      (raise_vertex W A)) fun A B f => ?_
  have h : Arrow.mk ((diagram (raiseNerve W ≫ p)).map f) = Arrow.mk ((W ⋙ read p).map f) :=
    SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((nerve.edgeMk f).map (raiseNerve W ≫ p)).toTruncated
      ((nerve.edgeMk (W.map f)).map p).toTruncated (by
        change (raiseNerve W ≫ p).app _ (nerve.edgeMk f).edge = p.app _ (nerve.edgeMk _).edge
        rw [NatTrans.comp_app_apply, nerve.edgeMk_edge, raise_edge, nerve.edgeMk_edge])
  obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  exact h'

end Masullo.Complete.EInfinity.CechLimit
