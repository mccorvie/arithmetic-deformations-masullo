module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Lines

/-!
# The specified coCartesian family

Paper: Complete I.3.5.5.1, pp. 107–108. Transport a diagram along an operator, retaining the edge in the total category.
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

variable (p : X ⟶ Y) {s t : Y _⦋0⦌} {e : Edge s t}
local notation "Fs" => (fiber p s : SSet)
local notation "Ft" => (fiber p t : SSet)
local notation "Iₛ" => Subcomplex.ι (fiber p s)
local notation "Iₜ" => Subcomplex.ι (fiber p t)

@[expose] def liftedLine (T : CoCartesianTransport p e) (a : K ⟶ (fiber p s : SSet)) :
    SSet.Homotopy (a ≫ (fiber p s).ι) ((a ≫ T.functor) ≫ (fiber p t).ι) :=
  SSet.Homotopy.mk' (a ▷ Δ[1] ≫ T.homotopy)
    (by rw [ι₀_comp_assoc, T.ι₀_homotopy])
    (by rw [ι₁_comp_assoc, T.ι₁_homotopy, Category.assoc])

@[expose] def liftedEdge (T : CoCartesianTransport p e) (a : K ⟶ (fiber p s : SSet)) :
    Edge (ℒ (a ≫ (fiber p s).ι)) (ℒ ((a ≫ T.functor) ≫ (fiber p t).ι)) :=
  (ihomEdgeEquiv _ _).symm (liftedLine p T a)

theorem liftedEdge_eq (T : CoCartesianTransport p e) (a : K ⟶ (fiber p s : SSet)) :
    (liftedEdge p T a).edge =
      SSet.yonedaEquiv (curry (a ▷ Δ[1] ≫ T.homotopy)) := by
  rw [liftedEdge, ihomEdgeEquiv_symm_apply_edge, liftedLine, SSet.Homotopy.mk'_h]

theorem liftedEdge_over (T : CoCartesianTransport p e) (a : K ⟶ (fiber p s : SSet)) :
    ((ihom K).map p).app _ (liftedEdge p T a).edge = (curry (snd K Y)).app _ e.edge := by
  rw [liftedEdge_eq, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc,
    T.homotopy_comp, whiskerRight_snd_assoc, ← whiskerLeft_snd,
    curry_natural_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

theorem liftedEdge_cart (T : CoCartesianTransport p e) (a : K ⟶ (fiber p s : SSet)) (k : K _⦋0⦌) :
    ((liftedEdge p T a).map (evalAt k X)).IsCoCartesian p := by
  refine (T.isCoCartesian (a.app _ k)).of_edge_eq ?_
  rw [liftedEdge, ihomEdgeEquiv_symm_map_evalAt_edge, liftedLine, SSet.Homotopy.mk'_h,
    lift_whiskerRight_assoc, const_comp, Edge.mk'_edge]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
