module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Total

/-!
# Boundary lifting on the total complex

Paper: Complete I.3.5.3.1, pp. 102–103. Only the zero column needs the weaker condition. In the negative columns the internal degree is strictly positive.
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

private theorem column_put (D : SimplicialObject Cx) (n : ℤ) :
    put (totalSum D n) ⟨(0,n), zero_add n⟩ ≫ ((T₀).obj D).d n (n+1) =
      (((M₀).obj D).X 0).d n (n+1) ≫
        put (totalSum D (n+1)) ⟨(0,n+1), zero_add _⟩ := by
  rw [totalSum_put, totalSum_put]
  exact zero_column D n

private theorem column_lift (n : ℤ)
    (h : LiftBoundaries ((π.app (op ⦋0⦌)).f n) ((D _⦋0⦌).d n (n+1)))
    (z : (((M₀).obj D).X 0).X n) :
    ∃ x : ((T₀).obj X).X n, (((T₀).obj D).d n (n+1)).hom ((((T₀).map π).f n).hom x) =
      (((T₀).obj D).d n (n+1)).hom ((put (totalSum D n) ⟨(0,n), zero_add n⟩).hom z) := by
  obtain ⟨y,hy⟩ := moore_zero_lift (π := π) n h z
  let i : Part n := ⟨(0,n), zero_add n⟩
  refine ⟨(put (totalSum X n) i).hom y, ?_⟩
  have he := ConcreteCategory.congr_hom (totalSum_map π n i) y
  exact (congrArg (((T₀).obj D).d n (n+1)).hom he).trans <|
    (ConcreteCategory.congr_hom (column_put D n) _).trans <|
    (congrArg (put (totalSum D (n+1)) ⟨(0,n+1), zero_add _⟩).hom hy).trans
      (ConcreteCategory.congr_hom (column_put D n) z).symm

theorem total_lift {n : ℤ} (hn : 0 ≤ n)
    (h : LiftBoundaries ((π.app (op ⦋0⦌)).f n) ((D _⦋0⦌).d n (n+1)))
    (hs : ∀ (p : ℕ) (q : ℤ), 0 < q → Function.Surjective ((π.app (op ⦋p⦌)).f q).hom) :
    LiftBoundaries (((T₀).map π).f n) (((T₀).obj D).d n (n+1)) := by
  apply LiftBoundaries.of_summands (totalSum D n)
  rintro ⟨⟨i,q⟩,e⟩ z
  change i + q = n at e
  rcases lt_trichotomy i 0 with hi | hi | hi
  · obtain ⟨x,hx⟩ := moore_onto (π := π) i q (fun p => hs p q (by omega)) z
    let j : Part n := ⟨(i,q),e⟩
    refine ⟨(put (totalSum X n) j).hom x, congrArg (((T₀).obj D).d n (n+1)).hom ?_⟩
    exact (ConcreteCategory.congr_hom (totalSum_map π n j) x).trans
      (congrArg (put (totalSum D n) j).hom hx)
  · subst i
    obtain rfl : q = n := by omega
    exact column_lift q h z
  · have hz := row_positive_zero_at D i q hi
    have he : z = 0 := @Subsingleton.elim _ hz _ _
    refine ⟨0, ?_⟩
    simp only [he, map_zero]

end Masullo.Complete.EInfinity.BEDecalage.Residue
