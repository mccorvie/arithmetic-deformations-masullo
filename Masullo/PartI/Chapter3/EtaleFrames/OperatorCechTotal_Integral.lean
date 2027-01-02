module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Family

/-!
# Projection equation in terms of the original comparison

Paper: Complete I.3.5.3.1, pp. 102–103. For every parameter and every
index the projection square recovers the prescribed comparison. The equality
is in the homotopy category of derived algebras.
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


theorem term_equation {T : Total A} (z : Edge (point A) (point B))
    (L : Extension (compareFamilies z) T) (s : S) (j : J) :
    homMk (T.term s j) ≫ homMk (z.map
        (evalAt (K := nerve (S × J)) (nerveEquiv.symm (s, j)) (D₀).obj)) =
      homMk (L.result.map (evalAt (K := nerve S) (nerveEquiv.symm s) (D₀).obj)) ≫ homMk (L.target.term s j) := by
  have h : (((evaluate (compareFamilies z) (nerveEquiv.symm (ULift.up j : ULift.{1} J))).map
      (evalAt (K := nerve S) (nerveEquiv.symm s) (D₀).obj)).ofEq (at_pair A s j) (at_pair B s j)) =
        z.map (evalAt (K := nerve (S × J)) (nerveEquiv.symm (s, j)) (D₀).obj) :=
    Edge.ext (double_object z s j)
  rw [← h]
  exact square (map_square (L.projection (nerveEquiv.symm (ULift.up j : ULift.{1} J)))
    (evalAt (K := nerve S) (nerveEquiv.symm s) (D₀).obj)) rfl (at_pair A s j) (at_pair B s j) rfl

/-- A comparison on totalizations, retaining the specified comparison on all terms. -/
theorem exists_comparison (z : Edge (point A) (point B)) (hz : z.IsEquivalence) :
    ∃ T : Total A, Nonempty (Extension (compareFamilies z) T) := by
  obtain ⟨T⟩ := exists_total A
  exact ⟨T, exists_extension _ (compareFamilies_equiv z hz) T⟩

end Masullo.Complete.EInfinity.CechLimit
