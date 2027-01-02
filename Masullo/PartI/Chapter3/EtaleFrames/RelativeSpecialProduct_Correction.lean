module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Leibniz

/-!
# The correction term for the last coefficient

Paper: Complete I.3.5.5.1, pp. 107–108. For an arbitrary cochain, the failure of right
linearity factors through the alternating sum of codegeneracies.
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

private theorem from_boundary (n : ℕ)
    (e : ∀ (a : E.obj) (y : V n), (φ n) (boundary F E n (append F E n a y)) = a • (φ n) y)
    (b : E.obj) (x : V (n+1)) :
    (φ (n+1)) (x * (v (n+1)) b) =
      b • (φ (n+1)) x + appendDifferential E n b ((φ n) (boundary F E n x)) := by
  have h : (φ (n+1)).comp (LinearMap.mulRight R ((v (n+1)) b)) =
      b • (φ (n+1)) + (appendDifferential E n b).comp ((φ n).comp (boundary F E n)) := by
    apply word_ext F E _ _ (2^(n+1))
    · intro x y hx
      exact forms_level F E _ _ _ (product_level F E _ hx)
    · intro x y hx
      have h₁ := forms_level F E (n+1) x y hx
      have h₂ := forms_level F E n _ _ (boundary_level F E
        (readLevel_mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) hx))
      exact congrArg₂ (fun u w => b • u + appendDifferential E n b w) h₁ h₂
    · intro z
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.mulRight_apply]
      rw [← append_word F E n z, append_mul, e, form_append, form_append,
        appendDifferential_mul]
  exact DFunLike.congr_fun h x

theorem boundary_form (n : ℕ) (a : E.obj) (x : V n) :
    (φ n) (boundary F E n (append F E n a x)) = a • (φ n) x := by
  induction n generalizing a with
  | zero =>
    rw [boundary_first, forms_product_zero]
  | succ n ih =>
    rw [boundary_successor, map_sub, from_boundary F E n ih, form_append, add_sub_cancel_right]

theorem correction (n : ℕ) (b : E.obj) (x : V (n+1)) :
    (φ (n+1)) (x * (v (n+1)) b) =
      b • (φ (n+1)) x + appendDifferential E n b ((φ n) (boundary F E n x)) :=
  from_boundary F E n (boundary_form F E n) b x

/-- A normalized cochain is killed by every elementary codegeneracy. -/
@[expose] def Normal : (n : ℕ) → V n → Prop
  | 0, _ => True
  | n+1, x => ∀ i : Fin (n+1), (CosimplicialObject.σ Z i) x = 0

theorem last_coefficient (n : ℕ) (b : E.obj) (x : V n) (hx : Normal F E n x) :
    (φ n) (x * (v n) b) = b • (φ n) x := by
  cases n with
  | zero => exact forms_product_zero F E b x
  | succ n =>
    rw [Normal] at hx
    rw [correction, boundary_zero F E n x hx, map_zero, map_zero, add_zero]

end Masullo.ADII.Scholze.SpecialComparison.Ordered
