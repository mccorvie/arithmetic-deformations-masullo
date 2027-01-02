module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Lift

/-!
# Uniqueness of the vertical operation

Paper: Complete I.3.5.5.1, pp. 107–108. Apply cancellation to a comparison of the two proposed operations after transport.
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

lemma path_moved {x y : K _⦋0⦌} {w a b : X _⦋0⦌} (i : K ⟶ X)
    (ha : i.app _ x = a) (hb : i.app _ y = b) (f : Edge w a)
    (g g' : Edge x y)
    (h : homMk f ≫ moveArrow i ha hb (homMk g) =
      homMk f ≫ moveArrow i ha hb (homMk g')) :
    operatorPath i (f.ofEq rfl ha.symm) g = operatorPath i (f.ofEq rfl ha.symm) g' := by
  subst a b
  rw [moveArrow_edge i _ _ g (g.map i) rfl, moveArrow_edge i _ _ g' (g'.map i) rfl] at h
  exact h


variable (p : X ⟶ Y) {s t : Y _⦋0⦌} {e : Edge s t}
local notation "Fs" => (fiber p s : SSet)
local notation "Ft" => (fiber p t : SSet)
local notation "Iₛ" => Subcomplex.ι (fiber p s)
local notation "Iₜ" => Subcomplex.ι (fiber p t)

theorem cancel_lifted [InnerFibration p] [((ihom K).obj X).Quasicategory]
    [((ihom K).obj Y).IsStrictSegal] [((ihom K).obj (fiber p t : SSet)).Quasicategory]
    (T : CoCartesianTransport p e) (a : K ⟶ (fiber p s : SSet)) (b : K ⟶ (fiber p t : SSet))
    (f g : H (a ≫ T.functor) ⟶ H b)
    (h : homMk (liftedEdge p T a) ≫ postArrow (fiber p t).ι f =
      homMk (liftedEdge p T a) ≫ postArrow (fiber p t).ι g) :
    f = g := by
  obtain ⟨d, rfl⟩ := homMk_surjective f
  obtain ⟨d', rfl⟩ := homMk_surjective g
  refine cancel_operator K p t
    ((liftedEdge p T a).ofEq rfl (post_vertex _ (fiber p t).ι).symm)
    e.edge (liftedEdge_over p T a) ?_ d d' ?_
  · exact fun k => (liftedEdge_cart p T a k).of_edge_eq rfl
  · exact path_moved _ (post_vertex _ _) (post_vertex b _) (liftedEdge p T a) d d' h

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
