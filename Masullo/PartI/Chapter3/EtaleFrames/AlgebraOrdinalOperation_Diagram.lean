module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Naturality

/-!
# Factorization for diagrams of algebras

Paper: Complete I.3.5.5.1, pp. 107–108. The triangle specializes coherently to any diagram of algebras. A proposed operation is determined by its total arrow.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


variable {Z : SSet.{1}}
local notation "H" U:max => hm (ℒ U)
open TauCeti CAlgEndpoint

variable (p : X ⟶ nerve FinPointed.{1})
local notation "A" => (inertSections p : SSet)
variable {m n : FinPointed.{1}} (u : m ⟶ n)

variable [InnerFibration p]
theorem diagram_factor [((ihom A).obj (fiber p n.vertex : SSet)).Quasicategory]
    (T : CoCartesianTransport p (nerve.edgeMk u)) (F : K ⟶ (inertSections p : SSet)) :
    homMk (liftedEdge p T (F ≫ atArity p m)) ≫
        postArrow (fiber p n.vertex).ι (preArrow F (homMk (operation p u T))) =
      preArrow F (homMk (sectionEdge p u)) := by
  have h := congrArg (preArrow F) (section_factor p u T)
  rw [preArrow_comp] at h
  refine Eq.trans ?_ h
  exact congrArg₂ CategoryStruct.comp (pre_lifted p T F (atArity p m)).symm
    (post_pre F (fiber p n.vertex).ι (homMk (operation p u T)))

theorem diagram_operation_unique
    [((ihom A).obj (fiber p n.vertex : SSet)).Quasicategory]
    [((ihom K).obj X).Quasicategory] [((ihom K).obj (nerve FinPointed.{1})).IsStrictSegal]
    [((ihom K).obj (fiber p n.vertex : SSet)).Quasicategory]
    (T : CoCartesianTransport p (nerve.edgeMk u)) (F : K ⟶ (inertSections p : SSet))
    (f : H ((F ≫ atArity p m) ≫ T.functor) ⟶ H (F ≫ atArity p n))
    (h : homMk (liftedEdge p T (F ≫ atArity p m)) ≫ postArrow (fiber p n.vertex).ι f =
      preArrow F (homMk (sectionEdge p u))) :
    f = preArrow F (homMk (operation p u T)) :=
  cancel_lifted p T _ _ _ _ (h.trans (diagram_factor p u T F).symm)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
