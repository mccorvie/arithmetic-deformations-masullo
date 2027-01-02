module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Descent

/-!
# The fraction of total complexes below the algebra map

Paper: Complete I.3.5.3.1, pp. 102–103. These formulas use the totalization of each strict map. The same identification of the full diagram marks both endpoints.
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

variable {A B C : S × J ⥤ ChainAlgebra R}
local notation "δ" => derived R S J

/-- The fraction on the original complex of strings followed by localization. -/
@[expose] def ratio (a : C ⟶ A) (b : C ⟶ B) (ha : Good a) : (δ).obj A ⟶ (δ).obj B := by
  have := ha.isIso
  exact inv ((δ).map a) ≫ (δ).map b

theorem ratio_eq (a : C ⟶ A) (b : C ⟶ B) (ha : Good a) {f : (δ).obj A ⟶ (δ).obj B}
    (h : (δ).map a ≫ f = (δ).map b) : ratio a b ha = f := by
  have := ha.isIso
  rw [ratio, ← h, IsIso.inv_hom_id_assoc]

variable {K : Type 1} [SmallCategory K] (P : S ⥤ K)
variable {V : W ⥤ S × J ⥤ ChainAlgebra R} (T : Total (together V))
variable {x y z : W} (l : x ⟶ y) (r : x ⟶ z)

variable (d : Descent P T l r)

theorem ratio_read (e : CategoryTheory.Functor.curry.obj T.values ≅ V ⋙ derived R S J)
    (hl : Good (V.map l)) :
    (label T e y).inv ≫ readOver d.comparison ≫ (label T e z).hom =
      ratio (V.map l) (V.map r) hl :=
  (ratio_eq _ _ hl (fraction_mark T e l r d.comparison d.triangle)).symm

theorem Descent.square {P T l r} (d : Descent (V := V) (K := K) (x := x)
    (y := y) (z := z) P T l r) :
    Nonempty (Arrow.mk (readOver d.comparison) ≅ Arrow.mk
      (CategoryTheory.Functor.whiskerLeft P (readOver d.arrow))) := by
  obtain ⟨i⟩ := arrow_square P d.comparison d.arrow d.along
  exact ⟨Union.under_functor P (AlgebraRoof.forget R) _ _ i⟩

end Rows

end Masullo.Complete.EInfinity.CechLimit
