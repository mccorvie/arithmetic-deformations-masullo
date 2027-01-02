module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMappingSpace_Slices

/-!
# Detection of equivalences by the boundary faces

A family parametrized by a boundary factors through any subcomplex as soon as all its restrictions do.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite

variable (Q : SSet.{u}) {K L M T : SSet.{u}}

local notation "Maps(" K "," Q ")" => (SSet.core (Functor.obj (ihom K) Q) : SSet)

theorem range_boundary {n : ℕ} (a : (∂Δ[n+1] : SSet) ⟶ T) (U : T.Subcomplex)
    (h : ∀ j : Fin (n+2), Subcomplex.range (boundary.ι j ≫ a) ≤ U) :
    Subcomplex.range a ≤ U := by
  rintro t _ ⟨⟨x,hx⟩,rfl⟩
  simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
    Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff] at hx
  obtain ⟨i,⟨y,rfl⟩⟩ := hx
  exact h i t ⟨ULift.up y,rfl⟩

theorem equiv_boundary [Quasicategory Q] {n : ℕ}
    (a : Δ[1] ⟶ (ihom (∂Δ[n+1] : SSet)).obj Q)
    (h : ∀ j : Fin (n+2), (Edge.mk' (yonedaEquiv (a ≫ (pre (boundary.ι j)).app Q))).IsEquivalence) :
    (Edge.mk' (yonedaEquiv a)).IsEquivalence := by
  rw [← range_ihomSwapEquiv_le_isom_iff]
  apply range_boundary
  intro j
  rw [← ihomSwapEquiv_comp_pre_app,range_ihomSwapEquiv_le_isom_iff]
  exact h j

end Masullo.Complete.EInfinity.OperatorDescent
