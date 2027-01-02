module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraCoherentComparison_Diagram
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core

/-!
# Testing morphisms between coherent limits

Paper: Complete I.3.5.5.1, pp. 107–108. Equality on the whole restricted diagram is
sufficient. No faithfulness hypothesis on ordinary projections is used.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "E" A:max B:max => Edge (Equiv.symm (ihomObj₀Equiv _ _) A)
  (Equiv.symm (ihomObj₀Equiv _ _) B)

variable [Y.Quasicategory] {c d : join Δ[0] K ⟶ Y}

theorem strict_detection (hc : IsLimitCone c) (hd : IsLimitCone d) (a b : E c d)
    (h : a.map ((pre (join.inr Δ[0] K)).app Y) = b.map ((pre (join.inr Δ[0] K)).app Y)) :
    homMk (a.map (evalAt (joinApex K) Y)) = homMk (b.map (evalAt (joinApex K) Y)) := by
  have he (i : Fin 2) : line a ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y =
      line b ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y := by
    fin_cases i
    · exact (line_ends a).1.trans (line_ends b).1.symm
    · exact (line_ends a).2.trans (line_ends b).2.symm
  have hb (i : Fin 2) : IsLimitCone (line b ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y) := by
    fin_cases i
    · exact (congrArg IsLimitCone (line_ends b).1).mpr hc
    · exact (congrArg IsLimitCone (line_ends b).2).mpr hd
  obtain ⟨e, he⟩ := identity_ends (line_pre a b h) he hb
  have eq (k : E c d) :
      SSet.yonedaEquiv (ihomObj₀Equiv _ _ (apex (line k))) =
        (k.map (evalAt (joinApex K) Y)).edge := by
    rw [apex, SSet.yonedaEquiv_comp]
    exact line_point k _
  exact identity_arrow e he _ _ (eq a) (eq b)

theorem detect_limit_maps (hc : IsLimitCone c) (hd : IsLimitCone d) (a b : E c d)
    (h : homMk (a.map ((pre (join.inr Δ[0] K)).app Y)) =
      homMk (b.map ((pre (join.inr Δ[0] K)).app Y))) :
    homMk (a.map (evalAt (joinApex K) Y)) = homMk (b.map (evalAt (joinApex K) Y)) := by
  obtain ⟨a', ha, he⟩ := strictify _ a b h
  exact (congrArg (mapHomotopyCategory (evalAt (joinApex K) Y)).map ha).trans
    (strict_detection hc hd a' b he)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
