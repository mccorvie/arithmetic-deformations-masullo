module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Cone

/-!
# The family of diagrams underlying simultaneous totalization

Paper: Complete I.3.5.3.1, pp. 102–103. Pair the large nerve of the parameter category with the lifted small nerve of the diagram index.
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

/-- Pair a parameter and an ordinal without lifting the universe of the diagrams. -/
@[expose] def pair (S : Type 1) [SmallCategory S] (J : Type) [Category.{0} J] :
    nerve S ⊗ nerve (ULift.{1} J) ⟶ nerve (S × J) where
  app _ := ↾fun x => CategoryTheory.Functor.prod' x.1 (x.2 ⋙ ULift.downFunctor)
  naturality _ _ _ := rfl

/-- The original index diagram at a fixed parameter. -/
@[expose] def index (s : S) : nerve (ULift.{1} J) ⟶ nerve (S × J) where
  app _ := ↾fun x => x ⋙ (D ⋙ CategoryTheory.Prod.sectR s J)
  naturality _ _ _ := rfl

theorem pair_at (s : S) :
    lift (SSet.const (nerveEquiv.symm s)) (𝟙 _) ≫ pair S J = index (J := J) s :=
  rfl

/-- The diagram of functors of the parameter, with values in derived algebras. -/
@[expose] def family (A : S × J ⥤ ChainAlgebra R) :
    nerve (ULift.{1} J) ⟶ (ihom (nerve S)).obj (D₀).obj :=
  curry (pair S J ≫ nerveMap A ≫ (Al))

end Masullo.Complete.EInfinity.CechLimit
