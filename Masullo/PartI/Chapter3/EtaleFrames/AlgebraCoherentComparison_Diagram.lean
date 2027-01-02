module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraCoherentComparison_Lift
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core

/-!
# Agreement over a diagram

Paper: Complete I.3.5.5.1, pp. 107–108. For maps of cones between limiting cones,
agreement in the homotopy category of diagrams implies agreement at the vertex.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

variable {F G : X ⟶ Y}
local notation "E" A:max B:max => Edge (Equiv.symm (ihomObj₀Equiv _ _) A)
  (Equiv.symm (ihomObj₀Equiv _ _) B)

/-- Regard a coherent transformation as a diagram of arrows. -/
@[expose] def line (a : E F G) : X ⟶ (ihom Δ[1]).obj Y :=
  curry ((β_ Δ[1] X).hom ≫ (ihomEdgeEquiv F G a).h)

theorem line_ends (a : E F G) :
    line a ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) Y = F ∧
    line a ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y = G := by
  have h (i : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X) ≫ (β_ Δ[1] X).hom =
        lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    ext : 1 <;> simp
  unfold line
  rw [curry_evalAt, curry_evalAt, ← Category.assoc, ← Category.assoc, h, h]
  exact ⟨(ihomEdgeEquiv F G a).h₀, (ihomEdgeEquiv F G a).h₁⟩

theorem line_pre {i : K ⟶ X} (a b : E F G)
    (h : a.map ((pre i).app Y) = b.map ((pre i).app Y)) :
    i ≫ line a = i ≫ line b := by
  have ht := congrArg Edge.edge h
  rw [Edge.map_edge, Edge.map_edge] at ht
  unfold line
  rw [← curry_natural_left, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, ihomEdgeEquiv_apply_h,
    ihomEdgeEquiv_apply_h, ← uncurry_pre_app, ← uncurry_pre_app, SSet.yonedaEquiv_symm_comp,
    SSet.yonedaEquiv_symm_comp, ht]

theorem line_point (a : E F G) (x : X _⦋0⦌) :
    SSet.yonedaEquiv (ihomObj₀Equiv _ _ ((line a).app _ x)) =
      (a.map (evalAt x Y)).edge := by
  rw [line, ihomObj₀Equiv_app, uncurry_curry]
  have h : (((ihomEdgeEquiv F G).symm (ihomEdgeEquiv F G a)).map (evalAt x Y)).edge =
      (a.map (evalAt x Y)).edge := by rw [Equiv.symm_apply_apply]
  rw [← h, ihomEdgeEquiv_symm_map_evalAt_edge]
  congr 1

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
