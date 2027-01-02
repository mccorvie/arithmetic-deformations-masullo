module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellScalars
public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellDiagram

/-!
# Base change of the cell differential and restriction maps
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

variable {R S : Type} [CommRing R] [CommRing S]
variable {I : Type} [Fintype I] (φ : R →+* S) (r : LinearOrder I)

local notation "Res" => (ModuleCat.restrictScalars φ : (ModuleCat S : Type 1) ⥤ (ModuleCat R : Type 1))
local notation "W" T:max => cellWeight T r

open Limits

private theorem incl_smul {i : ℤ} {b : SimplexCategory} (a : R)
    (z : ((W R).X i).obj b) :
    ((incl φ r i).app b).hom (a • z) =
      φ a • (show ((W S).X i).obj b from ((incl φ r i).app b).hom z) :=
  map_smul ((incl φ r i).app b).hom a z

private theorem incl_boundary {b : SimplexCategory} {n : ℕ} (x : Cells I b (n + 1)) :
    ((incl φ r (-(n : ℤ))).app b).hom
      ((((W R).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).app b).hom (cellWeightGen R r x)) =
    (((W S).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).app b).hom (cellWeightGen S r x) := by
  rw [cellWeight_d_gen R, cellWeight_d_gen S]
  simp only [map_sum, incl_smul, incl_gen,
    map_pow, map_neg, map_one]
  rfl

theorem incl_d (i j : ℤ) :
    (W R).d i j ≫ incl φ r j =
      incl φ r i ≫ Functor.whiskerRight ((W S).d i j) Res := by
  by_cases h : (ComplexShape.up ℤ).Rel i j
  · by_cases hj : 0 < j
    · have z := (W R).isZero_of_isStrictlyLE 0 j hj
      have z' := (W S).isZero_of_isStrictlyLE 0 j hj
      rw [z.eq_of_tgt ((W R).d i j) 0, z'.eq_of_tgt ((W S).d i j) 0,
        zero_comp, Functor.whiskerRight_zero, comp_zero]
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    change i + 1 = -(n : ℤ) at h
    have e : i = -((n+1 : ℕ) : ℤ) := by omega
    subst i
    apply cellWeight_hom_ext R r
    intro b x
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [incl_gen]
    exact incl_boundary φ r x
  rw [shape _ i j h, shape _ i j h, zero_comp, Functor.whiskerRight_zero, comp_zero]

theorem incl_d_apply (i j : ℤ) (b : SimplexCategory) (w : ((W R).X i).obj b) :
    (incl φ r j).app b (((W R).d i j).app b w) =
    ((W S).d i j).app b ((incl φ r i).app b w) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (incl_d φ r i j) b) w

variable {J : Type} [Fintype J] (s : LinearOrder J) (u : I ↪ J)

theorem incl_restrict (i : ℤ) :
    (restrictWeight R r s u).f i ≫ incl φ r i =
      incl φ s i ≫ Functor.whiskerRight ((restrictWeight S r s u).f i) Res := by
  by_cases h : 0 < i
  · exact ((cellWeight R s).isZero_of_isStrictlyLE 0 i h).eq_of_src _ _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  apply cellWeight_hom_ext R s
  intro b x
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [incl_gen]
  change _ = (((restrictWeight S r s u).f (-(n : ℤ))).app b).hom (cellWeightGen S s x)
  by_cases h : Supported u x.1.val
  · rw [restrictWeight_gen R r s u x h, incl_smul, incl_gen,
      map_intCast, restrictWeight_gen S r s u x h]
  rw [restrictWeight_gen_zero R r s u x h, map_zero, restrictWeight_gen_zero S r s u x h]
  rfl

theorem incl_restrict_apply (i : ℤ) (b : SimplexCategory) (z : ((cellWeight R s).X i).obj b) :
    (incl φ r i).app b (((restrictWeight R r s u).f i).app b z) =
      ((restrictWeight S r s u).f i).app b ((incl φ s i).app b z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (incl_restrict φ r s u i) b) z

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
