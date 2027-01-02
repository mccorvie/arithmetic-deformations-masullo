module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Initial

/-!
# A constant family indexed by a category with a last object

Paper: Complete I.3.5.3.1, pp. 102–103. Restriction to the initial value as a constant family
detects the derived limit of the original diagram.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction

variable (R : Type) [CommRing R]
  {I J L : Type} [SmallCategory I] [SmallCategory J] [SmallCategory L]

local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "q(" I ")" => HomotopyCategory.quotient (I ⥤ (ModuleCat R : Type 2)) (ComplexShape.up ℤ)
local notation "T(" I ")" => coverDerivedLimit I R

theorem pull_constant {i : I} {j : J} (hi : IsInitial i) (hj : IsTerminal j)
    (K : CochainComplex (I ⥤ N) ℤ) :
    IsIso (pull R ((Functor.const J).obj i) K) := by
  let w := (Functor.const J).obj i
  let v := (Functor.const I).obj j
  apply pull_of_section R w v K
  · exact preserves_initial R (v ⋙ w) hi hi K
  · let e : 𝟭 J ⟶ w ⋙ v := {
      app := hj.from
      naturality := fun _ _ _ => hj.hom_ext _ _ }
    apply pull_from_id R ((along R w).obj K) e
    intro n k
    exact inferInstanceAs (IsIso ((K.X n).map (𝟙 i)))

end Restriction

end Masullo.Complete.EInfinity.CechLimit
