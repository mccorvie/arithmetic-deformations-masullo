module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Apex

/-!
# Components of the comparison on a diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The restriction to the base of the cone
is the given equivalence on diagrams. Naturality at every generating leg takes
place in the homotopy category of the functor quasicategory.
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

theorem on_base (x : (K) _⦋0⦌) :
    (L.component ((join.inr Δ[0] (K)).app _ x)).edge =
      (e.map (evalAt x _)).edge := by
  rw [cylinder_track, ← L.exact_path, track_whisker]
  rfl

theorem natural (x : (K) _⦋0⦌) :
    homMk ((joinLeg x).map T.cone) ≫ homMk (L.component ((join.inr Δ[0] (K)).app _ x)) =
      homMk (L.component (joinApex (K))) ≫ homMk ((joinLeg x).map L.target.cone) := by
  have := (D₀).property
  have h : Comparison T.cone L.target.cone (fun t => homMk (L.component t)) :=
    ⟨L.path, L.start, L.finish, L.invertible, fun _ => rfl⟩
  exact h.natural (joinLeg x)

end Extension

end Masullo.Complete.EInfinity.CechLimit
