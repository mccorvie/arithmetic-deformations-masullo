module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Diagram
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Sides

/-!
# Reading the operation on prescribed diagrams

Paper: Complete I.3.5.5.1, pp. 107–108. Change the endpoints of a functorial operation by actual equalities and keep its factorization through the given coCartesian lift.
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


local notation "H" w:max => hm (ℒ w)
open TauCeti CAlgEndpoint
variable (p : X ⟶ nerve FinPointed.{1})
local notation "A" => (inertSections p : SSet)
variable {m n : FinPointed.{1}} (u : m ⟶ n)

theorem prescribed_factor [InnerFibration p]
    [((ihom A).obj (fiber p n.vertex : SSet)).Quasicategory]
    (T : CoCartesianTransport p (nerve.edgeMk u))
    (F : K ⟶ (inertSections p : SSet))
    (a : K ⟶ (fiber p m.vertex : SSet)) (b : K ⟶ (fiber p n.vertex : SSet))
    (ha : F ≫ atArity p m = a) (hb : F ≫ atArity p n = b) :
    let c := eqToHom (show H (a ≫ T.functor) = H ((F ≫ atArity p m) ≫ T.functor)
      from by rw [ha]) ≫ preArrow F (homMk (operation p u T)) ≫
      eqToHom (show H (F ≫ atArity p n) = H b from by rw [hb])
    ∃ d : Edge (ℒ (a ≫ (fiber p m.vertex).ι)) (ℒ (b ≫ (fiber p n.vertex).ι)),
      d.edge = ((pre F).app X).app _ (sectionEdge p u).edge ∧
        homMk (liftedEdge p T a) ≫ postArrow (fiber p n.vertex).ι c = homMk d := by
  subst a b
  let i := sectionEdge p u
  let d := (i.map ((pre F).app X)).ofEq (pre_app_app_ihomObj₀Equiv_symm F _)
    (pre_app_app_ihomObj₀Equiv_symm F _)
  refine ⟨d, rfl, ?_⟩
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, diagram_factor]
  exact preArrow_edge F i d rfl


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
