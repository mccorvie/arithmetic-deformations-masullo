module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Determine

/-!
# Transitivity for the restriction of derived limits

Paper: Complete I.3.5.3.1, pp. 102–103. Identify a composite of derived restrictions with
restriction along the composite functor of index categories.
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

variable (w : J ⥤ I) (v : L ⥤ J)

theorem restrict_comp (K : CochainComplex (I ⥤ N) ℤ) :
    restrict R w K ≫ restrict R v ((along R w).obj K) = restrict R (v ⋙ w) K := by
  apply HomologicalComplex.Hom.ext
  funext n
  change limit.pre (K.X n) w ≫ limit.pre (w ⋙ K.X n) v = limit.pre (K.X n) (v ⋙ w)
  apply limit.hom_ext
  intro i
  rw [Category.assoc, limit.pre_π, limit.pre_π]
  exact (limit.pre_π (K.X n) (v ⋙ w) i).symm

theorem pull_comp (K : CochainComplex (I ⥤ N) ℤ) :
    pull R w K ≫ pull R v ((along R w).obj K) = pull R (v ⋙ w) K := by
  refine determine R (along R (v ⋙ w) ⋙ total R L)
    (fun E => pull R w E ≫ pull R v ((along R w).obj E)) (pull R (v ⋙ w))
    ?_ (fun f => pull_natural R (v ⋙ w) f) (fun f _ => along_inv R (v ⋙ w) f) ?_ K
  · intro X Y f
    erw [← Category.assoc, pull_natural, Category.assoc, pull_natural]
    exact (Category.assoc (pull R w X) (pull R v ((along R w).obj X)) _).symm
  · intro E
    erw [← Category.assoc, unit_pull, Category.assoc, unit_pull, unit_pull R (v ⋙ w),
      ← Category.assoc, ← Functor.map_comp, restrict_comp]
    rfl

end Restriction

end Masullo.Complete.EInfinity.CechLimit
