module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Compose

/-!
# Varying the reindexing functor

Paper: Complete I.3.5.3.1, pp. 102–103. A natural transformation from one choice of indices
to another gives the corresponding comparison of the two pullbacks.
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

variable {w v : J ⥤ I} (t : w ⟶ v)

/-- The map on diagrams induced by a transformation of index functors. -/
@[expose] def change : along R w ⟶ along R v :=
  NatTrans.mapHomologicalComplex ((Functor.whiskeringLeft J I N).map t) Z

theorem change_app (K : CochainComplex (I ⥤ N) ℤ) (n : ℤ) (j : J) :
    (((change R t).app K).f n).app j = (K.X n).map (t.app j) := rfl

theorem restrict_change (K : CochainComplex (I ⥤ N) ℤ) :
    restrict R w K ≫ (ordinary R J).map ((change R t).app K) = restrict R v K := by
  apply HomologicalComplex.Hom.ext
  funext n
  change limit.pre (K.X n) w ≫ limMap (Functor.whiskerRight t (K.X n)) =
    limit.pre (K.X n) v
  apply limit.hom_ext
  intro i
  rw [Category.assoc, limMap_π, limit.pre_π_assoc, limit.pre_π]
  exact limit.w (K.X n) (t.app i)

theorem pull_change (K : CochainComplex (I ⥤ N) ℤ) :
    pull R w K ≫ (total R J).map ((change R t).app K) = pull R v K := by
  refine determine R (along R v ⋙ total R J)
    (fun E => pull R w E ≫ (total R J).map ((change R t).app E)) (pull R v)
    ?_ (fun f => pull_natural R v f) (fun f _ => along_inv R v f) ?_ K
  · intro X Y f
    erw [← Category.assoc, pull_natural, Category.assoc, ← Functor.map_comp,
      (change R t).naturality, Functor.map_comp, ← Category.assoc]
    rfl
  · intro E
    erw [← Category.assoc, unit_pull, Category.assoc, unit_natural, unit_pull,
      ← Category.assoc, ← Functor.map_comp, restrict_change]

end Restriction

end Masullo.Complete.EInfinity.CechLimit
