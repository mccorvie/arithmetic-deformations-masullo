module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMappingSpace_Glue
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMappingSpace_Detection

/-!
# Boundary families of natural equivalences

Restrict to each parameter edge and use detection on all the horizontal faces.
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

variable [Quasicategory Q]

theorem boundary_range {n : ℕ} (v : Fin (n+2) → (T ⟶ (space Q) _⦋n⦌))
    (g : T ⟶ (ihom (∂Δ[n+1] : SSet)).obj Q)
    (h : ∀ j : Fin (n+2), g ≫ (pre (boundary.ι j)).app Q =
      v j ≫ ((ihom Δ[n]).obj Q).core.ι) :
    Subcomplex.range g ≤ ((ihom (∂Δ[n+1] : SSet)).obj Q).core := by
  apply (range_le_core_iff g).mpr
  intro x
  rw [← Equiv.apply_symm_apply yonedaEquiv x,← yonedaEquiv_comp]
  apply equiv_boundary
  intro j
  rw [Category.assoc,h,← range_le_core_iff_isEquivalence_yonedaEquiv]
  rintro t _ ⟨y,rfl⟩
  exact (((yonedaEquiv.symm x ≫ v j).app t y)).property

theorem fill {n : ℕ} (v : Fin (n+2) → (T ⟶ (space Q) _⦋n⦌))
    (h : Faces (Z := space Q) n v) :
    ∃ g : T ⟶ Maps((∂Δ[n+1] : SSet),Q), ∀ j : Fin (n+2),
      g ≫ res Q (boundary.ι j) = v j := by
  obtain ⟨a,ha⟩ := raw_faces Q v h
  refine ⟨Subcomplex.lift _ (boundary_range Q v a ha),fun j => ?_⟩
  apply (cancel_mono ((ihom Δ[n]).obj Q).core.ι).mp
  rw [Category.assoc,res,core.map_ι,Subcomplex.lift_ι_assoc]
  exact ha j

end Masullo.Complete.EInfinity.OperatorDescent
