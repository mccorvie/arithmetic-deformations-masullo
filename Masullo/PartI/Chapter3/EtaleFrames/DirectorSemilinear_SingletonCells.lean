module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellProjective

/-!
# The single-factor cell of a simplex and its signed boundary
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

/-- A simplex considered as a cell in the unique factor. -/
@[expose] def simpleCell (I : Type) [Fintype I] [Unique I] (f : ⦋n⦌ ⟶ b) : Cells I b n :=
  ofCoords (fun _ => ⟨n, f⟩) (by rw [Fintype.sum_unique])

theorem simpleCell_post (f : ⦋n⦌ ⟶ a) (g : a ⟶ b) :
    post g (simpleCell I f) = simpleCell I (f ≫ g) := by
  apply cells_ext
  intro i
  rw [coord_post]
  rfl

theorem simpleCell_face (f : ⦋n+1⦌ ⟶ b) (i : I) (j : Fin (n+2)) :
    faceOfPos (simpleCell I f) i (Nat.zero_lt_succ n) j =
      simpleCell I (SimplexCategory.δ j ≫ f) := by
  apply cells_ext
  intro l
  obtain rfl : l = i := Subsingleton.elim _ _
  unfold faceOfPos
  rw [coord_face_self]
  rfl

private theorem prefix_degree_single (d : I → ℕ) (i : I) : prefixDegree r d i = 0 := by
  let _ := r
  unfold prefixDegree
  refine Finset.sum_eq_zero fun j hj => ?_
  exact (lt_irrefl i (show i < i from (Subsingleton.elim j i) ▸ (Finset.mem_filter.mp hj).2)).elim

theorem simpleCell_d (f : ⦋n+1⦌ ⟶ b) :
    (((W R).d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ))).app b).hom (cellWeightGen R r (simpleCell I f)) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val •
        cellWeightGen R r (simpleCell I (SimplexCategory.δ j ≫ f)) := by
  let p : I → Prop := fun i => 0 < (simpleCell I f).1.val i
  let _ : Unique (Subtype p) :=
    { default := ⟨default, Nat.zero_lt_succ n⟩
      uniq x := Subtype.ext (Subsingleton.elim _ _) }
  rw [cellWeight_d_gen, Fintype.sum_unique, prefix_degree_single, pow_zero, one_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [simpleCell_face f _ j, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
