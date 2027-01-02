module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCylinder_Monic

/-!
# Weak equivalence of cylinder inclusions

The far end is a cobase change of an anodyne inclusion. Use the collapse to identify the weak equivalence on the initial end.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory Opposite

variable {X Y : SSet.{u}} (p : X ⟶ Y)

local notation "Cyl(" p ")" => pushout ι₁ p

/-- The map collapsing the cylinder. -/
@[expose] def collapse : Cyl(p) ⟶ Y :=
  pushout.desc (fst X Δ[1] ≫ p) (𝟙 Y) (by rw [ι₁_fst_assoc,Category.comp_id])

theorem final_collapse : pushout.inr ι₁ p ≫ collapse p = 𝟙 Y := by
  rw [collapse,pushout.inr_desc]

theorem initial_collapse : (ι₀ ≫ pushout.inl ι₁ p) ≫ collapse p = p := by
  rw [Category.assoc,collapse,pushout.inl_desc,ι₀_fst_assoc]

theorem final_weak : IsWeakHomotopyEquivalence (pushout.inr ι₁ p) := by
  have hm : Mono (ι₁ : X ⟶ X ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst X)
  have := (anodyneExtensions_ι₁ X).isWeakHomotopyEquivalence
  exact weak_push (IsPushout.of_hasPushout ι₁ p).flip

theorem collapse_weak : IsWeakHomotopyEquivalence (collapse p) := by
  have := final_weak p
  have : IsWeakHomotopyEquivalence (pushout.inr ι₁ p ≫ collapse p) := by
    rw [final_collapse]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_precomp (pushout.inr ι₁ p) _

theorem cylinder_weak [IsWeakHomotopyEquivalence p] :
    IsWeakHomotopyEquivalence (ι₀ ≫ pushout.inl ι₁ p) := by
  have := collapse_weak p
  have : IsWeakHomotopyEquivalence ((ι₀ ≫ pushout.inl ι₁ p) ≫ collapse p) := by
    rw [initial_collapse]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_postcomp _ (collapse p)

end Masullo.Complete.EInfinity.OperatorDescent
