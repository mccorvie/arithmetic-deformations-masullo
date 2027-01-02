module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Appending

/-!
# The ordered codegeneracy operator

Paper: Complete I.3.5.5.1, pp. 107–108. Contracting neighbouring vertices from the right
records precisely the correction term for an unnormalized cochain.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Ordered

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open KaehlerDifferential
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "D₀" n:max => CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z" => Functor.obj (diagonalAlgebras F) E
local notation "V" n:max => (Functor.obj Z ⦋n⦌ : CommAlgCat R)
local notation "A" => (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
local notation "Ω" n:max => ⋀[A]^n (KaehlerDifferential R A)
local notation "ω" => KaehlerDifferential R A
local notation "W" => ExteriorAlgebra A ω
local notation "φ" n:max => forms F E n
local notation "v" n:max => vertex F E ⦋n⦌ (Fin.last n)
local notation "ℓ" n:max => readLevel (D₀ n)
local notation "δ" n:max => CosimplicialObject.δ Z (Fin.last (n+1))
local notation "σ" n:max => CosimplicialObject.σ Z (Fin.last n)

local notation "s" n:max i:max => CosimplicialObject.σ Z (i : Fin (n+1))

/-- Signed sum of all codegeneracies, starting at the right. -/
def boundary (n : ℕ) : V (n+1) →ₗ[R] V n :=
  ∑ i : Fin (n+1), ((-1 : ℤ) ^ (n - i.val)) • (s n i).hom.toLinearMap

theorem boundary_apply (n : ℕ) (x : V (n+1)) :
    boundary F E n x = ∑ i : Fin (n+1), ((-1 : ℤ) ^ (n - i.val)) • (s n i) x := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]

theorem boundary_zero (n : ℕ) (x : V (n+1)) (hx : ∀ i : Fin (n+1), (s n i) x = 0) :
    boundary F E n x = 0 := by
  rw [boundary_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hx i, smul_zero]

theorem boundary_level {n k : ℕ} {x y : V (n+1)}
    (h : (ℓ (n+1)) k x = (ℓ (n+1)) k y) :
    (ℓ n) k (boundary F E n x) = (ℓ n) k (boundary F E n y) := by
  erw [boundary_apply, boundary_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_zsmul, map_zsmul]
  exact congrArg (_ • ·) (simplex_level F E (SimplexCategory.σ i) h)

theorem last_collapse (n : ℕ) (b : E.obj) (i : Fin (n+1)) :
    (s n i) ((v (n+1)) b) = (v n) b := by
  refine (vertex_simplex F (SimplexCategory.σ i) (Fin.last (n+1)) b).trans ?_
  change vertex F E ⦋n⦌ ((SimplexCategory.σ i) (Fin.last (n+1))) b = _
  rw [SimplexCategory.σ_apply, Fin.predAbove_right_last]

theorem last_append (n : ℕ) (b : E.obj) (x : V n) :
    (σ n) (append F E n b x) = x * (v n) b := by
  rw [append_apply, map_mul, last_collapse]
  have e := CosimplicialObject.δ_comp_σ_succ Z (i := Fin.last n)
  rw [Fin.succ_last] at e
  exact congrArg (· * (v n) b) (ConcreteCategory.congr_hom e x)

theorem earlier_append (n : ℕ) (b : E.obj) (x : V (n+1)) (i : Fin (n+1)) :
    (s (n+1) i.castSucc) (append F E (n+1) b x) =
      append F E n b ((s n i) x) := by
  rw [append_apply, append_apply, map_mul, last_collapse]
  have e := CosimplicialObject.δ_comp_σ_of_gt Z (i := Fin.last (n+1))
    (j := i) (Fin.castSucc_lt_last i)
  rw [Fin.succ_last] at e
  exact congrArg (· * (v (n+1)) b) (ConcreteCategory.congr_hom e x)

theorem boundary_first (b : E.obj) (x : V 0) :
    boundary F E 0 (append F E 0 b x) = x * (v 0) b := by
  rw [boundary_apply, Fin.sum_univ_one]
  exact (one_smul ℤ _).trans (last_append F E 0 b x)

theorem boundary_successor (n : ℕ) (b : E.obj) (x : V (n+1)) :
    boundary F E (n+1) (append F E (n+1) b x) =
      x * (v (n+1)) b - append F E n b (boundary F E n x) := by
  rw [boundary_apply, Fin.sum_univ_castSucc, last_append, Fin.val_last,
    Nat.sub_self, pow_zero, one_smul, sub_eq_add_neg, add_comm _ (x * _), boundary_apply, map_sum,
    ← Finset.sum_neg_distrib]
  refine congrArg (x * (v (n+1)) b + ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_castSucc, earlier_append, map_zsmul, show n + 1 - i.val = n - i.val + 1 by omega,
    pow_succ, mul_neg_one, neg_smul]

end Masullo.ADII.Scholze.SpecialComparison.Ordered
