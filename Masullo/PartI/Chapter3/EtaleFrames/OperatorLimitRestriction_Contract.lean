module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Retract

/-!
# Changing indices by a fibrewise contraction

Paper: Complete I.3.5.3.1, pp. 102–103. The functor mapping each string to its support
will admit such a contraction.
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

/-- A section of the indexing functor up to isomorphism, with a contraction
to that section whose maps become invertible on the base. -/
structure Retraction (w : J ⥤ I) where
  sectionFunctor : I ⥤ J
  sectionIso : sectionFunctor ⋙ w ≅ 𝟭 I
  middle : J ⥤ J
  left : 𝟭 J ⟶ middle
  right : w ⋙ sectionFunctor ⟶ middle
  overLeft : ∀ j, IsIso (w.map (left.app j))
  overRight : ∀ j, IsIso (w.map (right.app j))

variable {w : J ⥤ I}

theorem pull_inv (a : Retraction w) (K : CochainComplex (I ⥤ N) ℤ) :
    IsIso (pull R w K) := by
  apply pull_of_section R w a.sectionFunctor
  · apply pull_to_id R K a.sectionIso.hom
    intro n i
    infer_instance
  · let E := (along R w).obj K
    have hl (n : ℤ) (j : J) : IsIso ((E.X n).map (a.left.app j)) := by
      have := a.overLeft j
      exact inferInstanceAs (IsIso ((K.X n).map (w.map (a.left.app j))))
    have hr (n : ℤ) (j : J) : IsIso ((E.X n).map (a.right.app j)) := by
      have := a.overRight j
      exact inferInstanceAs (IsIso ((K.X n).map (w.map (a.right.app j))))
    exact (change_iff R a.right E hr).mpr (pull_from_id R E a.left hl)

theorem derived_pull_inv (a : Retraction w) (K : CochainComplex (I ⥤ N) ℤ) :
    IsIso ((coverDerivedLimitPull R w).app (Q.obj K)) :=
  (pull_iff R w K).mp (pull_inv R a K)

end Restriction

end Masullo.Complete.EInfinity.CechLimit
