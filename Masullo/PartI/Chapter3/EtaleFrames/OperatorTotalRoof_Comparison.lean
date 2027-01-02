module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Underlying

/-!
# From a complex comparison to the descended algebra arrow

Paper: Complete I.3.5.3.1, pp. 102–103. An equation on the total complexes over covers suffices. The underlying identifications on smooth rings descend from the specified markings at the covers.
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

variable {K : Type 1} [SmallCategory K] (P : S ⥤ K)
variable {V : W ⥤ S × J ⥤ ChainAlgebra R} (T : Total (together V))
variable {x y z : W} (l : x ⟶ y) (r : x ⟶ z)

open CategoryTheory.Functor OperatorDescent.Union
local notation "Ab" => DerivedCategory (ModuleCat R : Type 1)
local notation "δ" => derived R S J

theorem identify (d : Descent P T l r) (e : CategoryTheory.Functor.curry.obj T.values ≅ V ⋙ (δ))
    (hl : Good (V.map l)) (reach : Reach P) (sum : Addition P) {F G : K ⥤ Ab}
    (f : F ⟶ G)
    (a : P ⋙ F ≅ (δ).obj (V.obj y)) (b : (δ).obj (V.obj z) ≅ P ⋙ G)
    (hf : a.hom ≫ ratio (V.map l) (V.map r) hl ≫ b.hom = whiskerLeft P f) :
    ∃ (i : Arrow.mk (readOver d.comparison) ≅ Arrow.mk (whiskerLeft P (readOver d.arrow)))
      (u : F ≅ read d.source ⋙ AlgebraRoof.forget R)
      (v : read d.target ⋙ AlgebraRoof.forget R ≅ G),
      u.hom ≫ readOver d.arrow ≫ v.hom = f ∧
      whiskerLeft P u.hom = (a.hom ≫ (label T e y).inv) ≫ i.hom.left ∧
      whiskerLeft P v.hom = i.inv.right ≫ (label T e z).hom ≫ b.hom := by
  obtain ⟨i⟩ := d.square
  refine ⟨i, Union.transfer P reach sum f (readOver d.arrow) (readOver d.comparison)
    (a ≪≫ (label T e y).symm) (label T e z ≪≫ b) ?_ i⟩
  rw [← hf, ← ratio_read P T l r d e hl]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]

end Rows

end Masullo.Complete.EInfinity.CechLimit
