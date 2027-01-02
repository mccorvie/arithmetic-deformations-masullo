module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SingletonCells
public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellDiagram

/-!
# An explicit augmented map from the simplex weight to the singleton
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

open scoped Simplicial

variable {I : Type} [Fintype I] [Unique I] (R : Type) [CommRing R] (r : LinearOrder I)
variable {n : ℕ} {a b : SimplexCategory}

local notation "W" T:max => cellWeight T r

private def inDegree (n : ℕ) : (simplexChains R).X (-(n : ℤ)) ⟶ (W R).X (-(n : ℤ)) :=
  (simplexChainsHomEquiv n _).symm (cellWeightGen R r (simpleCell I (𝟙 ⦋n⦌)))

private def levelMap : ∀ i : ℤ, (simplexChains R).X i ⟶ (W R).X i
  | .ofNat 0 => inDegree R r 0
  | .ofNat (_+1) => 0
  | .negSucc n => inDegree R r (n+1)

private theorem levelMap_gen (f : ⦋n⦌ ⟶ b) :
    (levelMap R r (-(n : ℤ))).app b (simplexChainGen R f) =
      cellWeightGen R r (simpleCell I f) := by
  have e : levelMap R r (-(n : ℤ)) = inDegree R r n := by cases n <;> rfl
  rw [e, inDegree, simplexChainsHomEquiv_symm_gen]
  erw [cellWeight_map_gen, simpleCell_post, Category.id_comp]

private theorem levelMap_comm (i j : ℤ) (h : (ComplexShape.up ℤ).Rel i j) :
    levelMap R r i ≫ (W R).d i j = (simplexChains R).d i j ≫ levelMap R r j := by
  by_cases hj : 0 < j
  · exact ((W R).isZero_of_isStrictlyLE 0 j hj).eq_of_tgt _ _
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
  change i + 1 = -(m : ℤ) at h
  obtain rfl : i = -((m+1 : ℕ) : ℤ) := by omega
  apply (simplexChainsHomEquiv (m+1) _).injective
  rw [simplexChainsHomEquiv_apply, simplexChainsHomEquiv_apply, NatTrans.comp_app,
    NatTrans.comp_app, ModuleCat.comp_apply, ModuleCat.comp_apply, levelMap_gen,
    simplexChains_d_gen, map_sum]
  erw [simpleCell_d]
  refine Finset.sum_congr rfl fun l _ => ?_
  erw [map_zsmul, levelMap_gen]

/-- The canonical comparison sending a simplex to the same simplex in
the unique coordinate. -/
def fromSimplex : simplexChains R ⟶ W R where
  f := levelMap R r
  comm' := levelMap_comm R r

theorem fromSimplex_gen (f : ⦋n⦌ ⟶ b) :
    ((fromSimplex R r).f (-(n : ℤ))).app b (simplexChainGen R f) =
      cellWeightGen R r (simpleCell I f) :=
  levelMap_gen R r f

theorem fromSimplex_augmentation :
    fromSimplex R r ≫ weightAugmentation R r = simplexChainsAugmentation R := by
  apply Hom.ext
  funext i
  by_cases h : i = 0
  · subst i
    apply (simplexChainsHomEquiv 0 _).injective
    rw [simplexChainsHomEquiv_apply, simplexChainsHomEquiv_apply]
    erw [comp_f, NatTrans.comp_app, ModuleCat.comp_apply, fromSimplex_gen]
    exact (weightAugmentation_gen R r (simpleCell I (𝟙 ⦋0⦌))).trans
      (simplexChainsAugmentation_gen R (𝟙 ⦋0⦌)).symm
  exact (isZero_single_obj_X (.up ℤ) 0 (simplexUnit R) i h).eq_of_tgt _ _

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
