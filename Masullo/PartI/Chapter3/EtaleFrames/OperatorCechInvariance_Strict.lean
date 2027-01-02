module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Apex

/-!
# Testing a morphism of parameters

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison of functors sends
quasi-isomorphisms after totalization to equivalences of derived algebras.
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

theorem raise_edge {x y : C} (g : x ⟶ y) :
    (raiseNerve W).app (op ⦋1⦌) (ComposableArrows.mk₁ g) = ComposableArrows.mk₁ (W.map g) :=
  (ComposableArrows.mk₁_hom (ComposableArrows.mk₁ g ⋙ W)).symm

variable {A} (T : Total A)

theorem Total.invert_over {x y : C} (g : x ⟶ y) (h : QuasiIso ((W ⋙ totals A).map g)) :
    ((nerve.edgeMk (W.map g)).map T.functor).IsEquivalence := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨e, he⟩ := alike_iff_exists.mp (T.alike_strings W)
  have h₁ := (toSingleton_localizes R (TotalLoc.endpoint R).2).isEquivalence_map _
    ⟨_, _, _, h, rfl⟩
  have h₂ : ((nerve.edgeMk g).map (nerveMap (W ⋙ totals A) ≫ toSingleton R)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := _) ?_).mpr h₁
    exact congrArg (fun x => (toSingleton R).app (op ⦋1⦌) x)
      (nerveMap_app_mk₁ (W ⋙ totals A) g)
  have h₃ := OperatorDescent.invert_transfer (d := e) he (nerve.edgeMk g) h₂
  apply (forget_detects R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2 _).mp
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := _) ?_).mpr h₃
  exact congrArg (fun t => (T.functor ≫ TotalLoc.underlying R).app (op ⦋1⦌) t)
    (raise_edge W g).symm

end Masullo.Complete.EInfinity.CechLimit
