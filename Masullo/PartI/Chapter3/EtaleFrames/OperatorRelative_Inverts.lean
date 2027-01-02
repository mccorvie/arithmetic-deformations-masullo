module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Edge

/-!
# Functor cores for vertical equivalences

Apply the pointwise criterion for equivalences inside the functor quasicategory.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings

variable {n m : ℕ}


variable {Q : SSet.{u}} (F : nerve C ⟶ Q)

/-- The vertical morphisms of P are sent to equivalences in Q. -/
@[expose] def Inverts : Prop :=
  ∀ ⦃x y : C⦄ (f : x ⟶ y), OverId P f → ((nerve.edgeMk f).map F).IsEquivalence

theorem range_core [Quasicategory Q] (h : Inverts P F) (n : ℕ) :
    Subcomplex.range (curry (evaluate P n ≫ F)) ≤ ((ihom Δ[n]).obj Q).core := by
  refine (range_le_core_iff _).2 fun a =>
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x => ?_
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  exact (Edge.isEquivalence_iff_of_edge_eq (curry_edge P F a i)).mpr
    (h _ (a.hom.over i))

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
