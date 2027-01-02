module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Legs

/-!
# Comparison on the totalization and its projections

Paper: Complete I.3.5.3.1, pp. 102–103. After evaluation at an index, the
comparison square commutes in the category of coherent parameterized functors.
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
local notation "K" => nerve (ULift J : Type 1)
variable {A B : S × J ⥤ ChainAlgebra R}

namespace Extension

variable {T : Total A} {e : Edge pt(family A) pt(family B)} (L : Extension e T)

theorem projection (x : (K) _⦋0⦌) :
    homMk (T.projection x) ≫ homMk (evaluate e x) =
      homMk L.result ≫ homMk (L.target.projection x) := by
  have h : (L.component ((join.inr Δ[0] (K)).app _ x)).ofEq
      (T.on_index x) (L.target.on_index x) = evaluate e x :=
    Edge.ext (L.on_base x)
  rw [← h]
  exact square (L.natural x) (vertex T) (T.on_index x) (L.target.on_index x)
    (vertex L.target)

end Extension

end Masullo.Complete.EInfinity.CechLimit
