module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Reverse

/-!
# Coherent descent over a fixed ordinary nerve

The descended diagram has exactly the specified projection. The equivalence comparing its pullback with the given diagram is vertical.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable (q : X ⟶ nerve B) (G : nerve D ⟶ X) (b : nerve D ⟶ nerve B)


/-- Descend a relative diagram along independent string contractions while preserving
the operator base and the comparison over it. -/
theorem descend_over [Quasicategory X] [CategoricalFibration q]
    (F : nerve C ⟶ X) (hF : F ≫ q = nerveMap P ≫ b)
    (h : Strings.Inverts P F) (hc : ∀ k : ℕ, Nonempty (Strings.Contraction P k)) :
    ∃ H : nerve D ⟶ X, H ≫ q = b ∧ ∃ d : Edge point(F) point(nerveMap P ≫ H),
      d.IsEquivalence ∧ ((ihom (nerve C)).map q).app _ d.edge =
        (Edge.id point(nerveMap P ≫ b)).edge := by
  have := epi_projection P hc
  obtain ⟨H,hH⟩ := Strings.descend_relative P F h hc
  obtain ⟨e,he⟩ := reverse hH
  exact rectify P q H b (hc 0).some F hF e he

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
