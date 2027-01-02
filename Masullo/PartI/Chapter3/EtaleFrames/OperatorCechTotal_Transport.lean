module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Integral
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_NaturalIso
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Contraction

/-!
# Changing the choice of cover on the target

Paper: Complete I.3.5.3.1, pp. 102–103. Given the comparison at all
parameters, it suffices to prove independence of the cover for its source.
The comparison itself transfers this property to its target.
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

open OperatorDescent

theorem target_inverts {C : Type 1} [SmallCategory C] (P : S ⥤ C)
    (h : Strings.Inverts P T.functor) : Strings.Inverts P L.target.functor := by
  have := (D₀).property
  intro X Y f hf
  exact invert_transfer (F := T.functor) (H := L.target.functor)
    (d := L.result) L.result_equiv (nerve.edgeMk f) (h f hf)

end Extension

end Masullo.Complete.EInfinity.CechLimit
