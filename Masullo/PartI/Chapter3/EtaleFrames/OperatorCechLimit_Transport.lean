module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Limits

/-!
# Extending a specified equivalence to an entire cone

Paper: Complete I.3.5.3.1, pp. 102–103. The extending homotopy restricts to the given cylinder strictly, which retains the comparison of diagrams and its parametrization.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory


open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
variable {K Y : SSet.{1}} {f g : K ⟶ Y}

theorem extend_cone [Quasicategory Y] (e : Edge pt(f) pt(g))
    (he : e.IsEquivalence) (c : join Δ[0] K ⟶ Y) (hc : join.inr _ _ ≫ c = f) :
    ∃ H : Δ[1] ⊗ join Δ[0] K ⟶ Y,
      Δ[1] ◁ join.inr _ _ ≫ H = cylinder e ∧
      atEnd 0 _ ≫ H = c ∧ Invertible H ∧ join.inr _ _ ≫ atEnd 1 _ ≫ H = g := by
  have h₀ := (cylinder_left e).trans hc.symm
  obtain ⟨H, hH, -, ha, hi⟩ := extends_of_isTerminal (toUnit Y)
    CartesianMonoidalCategory.isTerminalTensorUnit (join.inr Δ[0] K) (toUnit _) c (cylinder e)
    (toUnit_unique _ _) (toUnit_unique _ _) h₀ (cylinder_invertible e he) fun v =>
      ⟨(Edge.id (c.app _ v)).edge, (Edge.isEquivalence_mk'_edge_iff _).2 (Edge.isEquivalence_id _),
        rfl⟩
  exact ⟨H, hH, ha, hi, by
    rw [← Category.assoc, ← atEnd_natural, Category.assoc, hH, cylinder_right]⟩

end Masullo.Complete.EInfinity.CechLimit
