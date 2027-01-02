module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Change

/-!
# Invariance under transformations inverted by the diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the restriction formula to transformations
which induce degreewise isomorphisms.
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

variable {w v : J ⥤ I} (t : w ⟶ v) (K : CochainComplex (I ⥤ ModuleCat.{1} R) ℤ)

theorem change_inv (h : ∀ (n : ℤ) (j : J), IsIso ((K.X n).map (t.app j))) :
    IsIso ((change R t).app K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  have : ∀ j, IsIso ((((change R t).app K).f n).app j) := h n
  exact NatIso.isIso_of_isIso_app _

theorem change_iff (h : ∀ (n : ℤ) (j : J), IsIso ((K.X n).map (t.app j))) :
    IsIso (pull R w K) ↔ IsIso (pull R v K) := by
  have := change_inv R t K h
  exact (isIso_comp_right_iff (pull R w K) ((total R J).map ((change R t).app K))).symm.trans
    (iff_of_eq (congrArg IsIso (pull_change R t K)))

theorem pull_to_id {F : I ⥤ I} (e : F ⟶ 𝟭 I)
    (h : ∀ (n : ℤ) (i : I), IsIso ((K.X n).map (e.app i))) : IsIso (pull R F K) := by
  apply (change_iff R e K h).mpr
  rw [pull_id]
  exact IsIso.id _

theorem pull_from_id {F : I ⥤ I} (e : 𝟭 I ⟶ F)
    (h : ∀ (n : ℤ) (i : I), IsIso ((K.X n).map (e.app i))) : IsIso (pull R F K) := by
  apply (change_iff R e K h).mp
  rw [pull_id]
  exact IsIso.id _

end Restriction

end Masullo.Complete.EInfinity.CechLimit
