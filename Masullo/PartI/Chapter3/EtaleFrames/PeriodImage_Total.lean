module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_MooreTests
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_DirectSum

/-!
# The image test on positive degrees of the total complex

Paper: Complete I.3.5.3.1, pp. 102–103. In a positive total degree all contributing terms have positive internal degree.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]
open AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open scoped Simplicial
local notation "Cx" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "M₀" => mooreRows R
local notation "upZ" => ComplexShape.up ℤ
local notation "down" => ComplexShape.embeddingDownNat

variable {X Y D : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ)}

open HomologicalComplex₂

local notation "T₀" => simplicialTotal R
local notation "Part" n:arg => {z : ℤ × ℤ // Prod.fst z + Prod.snd z = n}

variable {f : X ⟶ Y} {π : X ⟶ D}

/-- The decomposition of a graded component, keeping the horizontal index. -/
def totalSum (X : SimplicialObject Cx) (n : ℤ) :
    ((T₀).obj X).X n ≅ ∐ fun i : Part n => (((M₀).obj X).X i.val.1).X i.val.2 :=
  Iso.refl _

theorem totalSum_put (X : SimplicialObject Cx) {n : ℤ} (i : Part n) :
    put (totalSum X n) i =
      ιTotal ((M₀).obj X) upZ i.val.1 i.val.2 n i.property := by
  unfold put totalSum
  erw [Iso.refl_inv, Category.comp_id]
  rfl

theorem totalSum_map (f : X ⟶ Y) (n : ℤ) (i : Part n) :
    put (totalSum X n) i ≫ ((T₀).map f).f n =
      (((M₀).map f).f i.val.1).f i.val.2 ≫ put (totalSum Y n) i := by
  rw [totalSum_put, totalSum_put]
  exact ιTotal_map (K := (M₀).obj X) (L := (M₀).obj Y)
    (φ := (M₀).map f) (c₁₂ := upZ) i.val.1 i.val.2 n i.property

theorem total_detect {r : R} {n : ℤ} (hn : 0 < n)
    (h : ∀ (p : ℕ) (q : ℤ), 0 < q →
      Detect r ((f.app (op ⦋p⦌)).f q) ((π.app (op ⦋p⦌)).f q)) :
    Detect r (((T₀).map f).f n) (((T₀).map π).f n) := by
  refine Detect.directSum (totalSum X n) (totalSum Y n) (totalSum D n)
    (g := fun i => (((M₀).map f).f i.val.1).f i.val.2)
    (q := fun i => (((M₀).map π).f i.val.1).f i.val.2)
    (totalSum_map f n) (totalSum_map π n) ?_
  rintro ⟨⟨i,q⟩,e⟩
  change i + q = n at e
  by_cases hq : 0 < q
  · exact moore_detect i q (fun p => h p q hq)
  · have := row_positive_zero_at X i q (by omega)
    intro x
    have hx : x = 0 := @Subsingleton.elim _ this _ _
    rw [hx, map_zero, map_zero]
    exact ⟨fun _ => ⟨0, smul_zero _⟩, fun _ => rfl⟩

/-- On horizontal degree zero no horizontal differential leaves a summand. -/
theorem zero_column (X : SimplicialObject Cx) (q : ℤ) :
    ιTotal ((M₀).obj X) upZ 0 q q (zero_add q) ≫ ((T₀).obj X).d q (q+1) =
      (((M₀).obj X).X 0).d q (q+1) ≫
        ιTotal ((M₀).obj X) upZ 0 (q+1) (q+1) (zero_add _) := by
  have hz := (row_positive_zero X 1 (by decide)).eq_of_tgt (((M₀).obj X).d 0 (0+1)) 0
  have h := EInfinity.total_d X 0 q q (zero_add q)
  simp only [hz, zero_f, zero_comp, zero_add, Int.negOnePow_zero, one_smul] at h
  exact h

end Masullo.Complete.EInfinity.BEDecalage.Residue
