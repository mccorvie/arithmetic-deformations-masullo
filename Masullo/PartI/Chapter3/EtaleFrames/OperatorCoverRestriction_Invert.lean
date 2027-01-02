module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Square

/-!
# The finite-cover test for a family of labels

Paper: Complete I.3.5.3.1, pp. 102–103. A contraction on each index side transfers an isomorphism to the map on all tuples.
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


variable {C : Type} [SmallCategory C] (u : C ⥤ L) (π : I ⥤ C)
  (v : I ⥤ J) (w : J ⥤ L)

theorem across_inv (a : π ⋙ u ⟶ v ⋙ w) {K : CochainComplex (L ⥤ N) ℤ}
    {D : CochainComplex (J ⥤ N) ℤ} (t : (along R w).obj K ⟶ D)
    (hu : IsIso (pull R u K)) (hv : IsIso (pull R v D))
    (ht : IsIso (pull R w K ≫ (total R J).map t)) :
    IsIso (pull R π ((along R u).obj K) ≫ (total R I).map (across R u π v w a t)) := by
  rw [← isIso_comp_left_iff (pull R u K), across_square]
  infer_instance

end Restriction

end Masullo.Complete.EInfinity.CechLimit
