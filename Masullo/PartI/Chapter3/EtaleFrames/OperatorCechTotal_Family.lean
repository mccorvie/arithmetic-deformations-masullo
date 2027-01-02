module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Coordinates

/-!
# Specialization of projection squares

Paper: Complete I.3.5.3.1, pp. 102–103. Specialize the diagram comparison to
an actual object of the parameter category. The edge on each term of the diagram
is the original map on that object.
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
variable {A B : S × J ⥤ ChainAlgebra R}

open AlgebraRoof.Family


private theorem source_eq {X : SSet.{1}} {x y x' y' : X _⦋0⦌}
    {a : Edge x y} {b : Edge x' y'} (h : a.edge = b.edge) : x = x' :=
  a.src_eq.symm.trans ((congrArg (X.δ 1) h).trans b.src_eq)

theorem at_pair (A : S × J ⥤ ChainAlgebra R) (s : S) (j : J) :
    (evalAt (K := nerve S) (nerveEquiv.symm s) (D₀).obj).app _
        ((family A).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up j : ULift.{1} J))) =
      (evalAt (K := nerve (S × J)) (nerveEquiv.symm (s, j)) (D₀).obj).app _ (point A) :=
  source_eq (double_object (Edge.id (point A)) s j)

/-- Projection to the original term at a pair of objects. -/
@[expose] def Total.term (T : Total A) (s : S) (j : J) :
    Edge ((evalAt (K := nerve S) (nerveEquiv.symm s) (D₀).obj).app _ pt(T.functor))
      ((evalAt (K := nerve (S × J)) (nerveEquiv.symm (s, j)) (D₀).obj).app _ (point A)) :=
  ((T.projection (nerveEquiv.symm (ULift.up j : ULift.{1} J))).map
    (evalAt (K := nerve S) (nerveEquiv.symm s) (D₀).obj)).ofEq rfl (at_pair A s j)

theorem map_square {X Y : SSet.{1}} {a b c d : X _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a d} {i : Edge d c}
    (eq : homMk f ≫ homMk g = homMk h ≫ homMk i) (p : X ⟶ Y) :
    homMk (f.map p) ≫ homMk (g.map p) = homMk (h.map p) ≫ homMk (i.map p) := by
  have q := congrArg (fun t => (mapHomotopyCategory p).map t) eq
  simp only [CategoryTheory.Functor.map_comp, mapHomotopyCategory_map_homMk] at q
  exact q

end Masullo.Complete.EInfinity.CechLimit
