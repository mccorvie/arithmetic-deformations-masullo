module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity_Inert

/-!
# Detecting equivalences of sections

Paper: Complete I.3.5.3.1, pp. 102–103. The coherent sections form the fibre over the identity on the base. The full inert sections therefore detect equivalences in the ambient mapping simplicial set.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Arity

open CategoryTheory SSet TauCeti
open scoped Simplicial CategoryTheory.Prod
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet.HomotopyCategory

variable {K X : SSet.{1}}
local notation "B" => nerve (FinPointed : Type 1)
local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable (q : X ⟶ B)

theorem section_fiber :
    coherentSections q = fiber ((ihom B).map q) point(𝟙 B) := by
  ext n z
  have h : Subcomplex.range (SSet.yonedaEquiv.symm z) ≤ coherentSections q ↔
      Subcomplex.range (SSet.yonedaEquiv.symm z) ≤ fiber ((ihom B).map q) point(𝟙 B) := by
    rw [range_le_ihomOver_iff, range_le_fiber_iff, const_ihomObj₀Equiv_symm,
      eq_curry_iff, uncurry_natural_right]
  rwa [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff,
    Subcomplex.ofSimplex_le_iff] at h

theorem sections_detect {x y : (coherentSections q : SSet) _⦋0⦌} (e : Edge x y)
    (he : (e.map (coherentSections q).ι).IsEquivalence) : e.IsEquivalence := by
  revert e x y
  rw [section_fiber]
  exact fun a h => fibre_reflects a h

theorem inert_detect {x y : (inertSections q : SSet) _⦋0⦌} (e : Edge x y)
    (he : (e.map (includeSections q)).IsEquivalence) : e.IsEquivalence := by
  apply (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ e).mp
  apply sections_detect
  exact (Edge.isEquivalence_iff_of_edge_eq (e' := e.map (includeSections q)) rfl).mpr he

theorem track_edge {Y Z : SSet.{1}} (j : Y ⟶ Z) {f g : K ⟶ Y} (H : SSet.Homotopy f g)
    (x : K _⦋0⦌) :
    ((((ihomEdgeEquiv f g).symm H).map (evalAt x Y)).map j).edge =
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h ≫ j) := by
  rw [Edge.map_edge, Edge.map_edge, ihomEdgeEquiv_symm_apply_edge,
    ← SSet.yonedaEquiv_comp, curry_evalAt, ← SSet.yonedaEquiv_comp, Category.assoc]

end Masullo.Complete.EInfinity.OperatorDescent.Arity
