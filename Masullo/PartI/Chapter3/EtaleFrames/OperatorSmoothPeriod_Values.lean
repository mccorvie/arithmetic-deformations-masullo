module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Reading

/-!
# The underlying family for a locally small parameter

Paper: Complete I.3.5.3.1, pp. 102–103. Use a single small-hom presentation of the entire parameter category, including all changes of covers.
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

theorem cancel_parameter {E : Type*} [Category* E] (e : S ≌ C) (F G : S ⥤ E)
    (h : Nonempty (e.inverse ⋙ F ≅ e.inverse ⋙ G)) : Nonempty (F ≅ G) :=
  ⟨F.leftUnitor.symm ≪≫ CategoryTheory.Functor.isoWhiskerRight e.unitIso F ≪≫
    CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft e.functor h.some ≪≫
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight e.unitIso.symm G ≪≫ G.leftUnitor⟩

variable {A : S × J ⥤ ChainAlgebra R} (T : Total A)

theorem Total.reading [LocallySmall.{0} S] :
    Nonempty (T.values ≅ totals A ⋙ DerivedCategory.Q) := by
  let e : S ≌ ShrinkHoms S := ShrinkHoms.equivalence S
  exact cancel_parameter e T.values (totals A ⋙ DerivedCategory.Q) (T.reading_over e.inverse)

end Masullo.Complete.EInfinity.CechLimit
