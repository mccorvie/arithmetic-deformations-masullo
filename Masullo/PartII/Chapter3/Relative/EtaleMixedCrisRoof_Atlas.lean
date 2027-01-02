module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Windows

/-!
# The indexing functor for a finite affine cover
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}

variable [Finite ι]

local notation "Faces" => {j : Finset ι // j.Nonempty}

/-- Index by the full set of members containing the closed part. -/
@[expose] def labels (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) :
    (Object g U)ᵒᵖ ⥤ Faces := by
  classical
  letI := Fintype.ofFinite ι
  exact {
    obj P := ⟨Finset.univ.filter (fun i ↦ Set.range P.unop.window.j ⊆ (U i : Set X)), by
      obtain ⟨i, hi⟩ := P.unop.window.sub
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
    map {P Q} f := homOfLE (by
      change Finset.univ.filter (fun i ↦ Set.range P.unop.window.j ⊆ (U i : Set X)) ⊆
        Finset.univ.filter (fun i ↦ Set.range Q.unop.window.j ⊆ (U i : Set X))
      intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (range_le f.unop).trans (Finset.mem_filter.mp hi).2⟩) }

/-- All nonempty finite intersections with the specified affine labels. -/
@[expose] def atlas (W : Faces → Window g U)
    (h : ∀ j, Set.range (W j).j = ⋂ i ∈ j.val, SetLike.coe (U i)) :
    Atlas g U Faces where
  atOpen := W
  label := labels g U
  le_iff j P := by
    rw [h]
    classical
    let := Fintype.ofFinite ι
    change j.val ⊆ Finset.univ.filter (fun i ↦ Set.range P.window.j ⊆ (U i : Set X)) ↔ _
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, Set.subset_iInter_iff]

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
