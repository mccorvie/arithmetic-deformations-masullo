module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Mark

/-!
# A coherent arrow from a diagram of fractions

Paper: Complete I.3.5.3.1, pp. 102–103. Only the left map needs to be invertible to define the comparison. The right map determines whether the comparison is an equivalence.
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

variable {V : W ⥤ S × J ⥤ ChainAlgebra R} (T : Total (together V))
local notation "forgetR" => AlgebraRoof.forget R
local notation "cv" => CategoryTheory.Functor.obj CategoryTheory.Functor.curry (Total.values T)

theorem fraction {x y z : W} (l : x ⟶ y) (r : x ⟶ z) (h : Good (V.map l)) :
    ∃ t : Edge pt(row T y) pt(row T z),
      homMk (move T l) ≫ homMk t = homMk (move T r) ∧
      (Good (V.map r) → t.IsEquivalence) := by
  have := (TotalLoc.derivedAlgebras R).property
  have := (move_equiv T l h).isIso_homotopyCategoryHomMk
  obtain ⟨t,ht⟩ := homMk_surjective
    (X := (ihom (nerve S)).obj (TotalLoc.derivedAlgebras R).obj)
    (x := pt(row T y)) (y := pt(row T z)) (inv (homMk (move T l)) ≫ homMk (move T r))
  refine ⟨t, by rw [ht, IsIso.hom_inv_id_assoc], fun k => ?_⟩
  have := (move_equiv T r k).isIso_homotopyCategoryHomMk
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ht]
  infer_instance

theorem over_triangle {x y z : W} (l : x ⟶ y) (r : x ⟶ z)
    (t : Edge pt(row T y) pt(row T z)) (h : homMk (move T l) ≫ homMk t = homMk (move T r)) :
    readOver (move T l) ≫ readOver t = readOver (move T r) := by
  have := (TotalLoc.derivedAlgebras R).property
  let H := (CategoryTheory.Functor.whiskeringRight S _ _).obj (forgetR)
  exact (H.map_comp _ _).symm.trans (congrArg H.map (read_triangle _ _ _ h))

end Rows

end Masullo.Complete.EInfinity.CechLimit
