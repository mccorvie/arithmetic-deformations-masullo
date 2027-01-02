module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Criterion

/-!
# Pairing parameters of small hom type with the Čech index

Paper: Complete I.3.5.3.1, pp. 102–103. Restrict the parameter along any
functor with small hom types, so that the coherent complex of strings applies
even if the category of covers itself has hom types in the larger universe.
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

variable {V : Type 1} [Category.{0} V]

/-- Restrict the parameter and regard a product diagram as a family. -/
@[expose] def pull (G : S × J ⥤ V) : C ⥤ J ⥤ V :=
  W ⋙ CategoryTheory.Functor.curry.obj G

/-- Lift the index to the parameter universe. -/
@[expose] def lifted (G : S × J ⥤ V) : C ⥤ ULift.{1} J ⥤ V :=
  pull W G ⋙ (CategoryTheory.Functor.whiskeringLeft _ _ _).obj (D)

/-- Map from a nerve with small homs to one with larger homs. -/
@[expose] def raiseNerve : nerve C ⟶ nerve S where
  app _ := ↾fun x => x ⋙ W
  naturality _ _ _ := rfl

open scoped CategoryTheory.Prod

theorem paired (G : S × J ⥤ V) :
    pairing (lifted W G) = raiseNerve W ▷ nerve (ULift.{1} J) ≫ pair S J ≫ OperatorSingleton.lower G := by
  ext n x
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (G.map_comp (W.map (x.1.map f) ×ₘ 𝟙 ((D).obj (x.2.obj i)))
    (𝟙 (W.obj (x.1.obj j)) ×ₘ (D).map (x.2.map f))).symm.trans ?_
  exact congrArg (fun t => G.map t) (CategoryTheory.Prod.hom_ext
    (Category.comp_id _) (Category.id_comp _))

end Masullo.Complete.EInfinity.CechLimit
