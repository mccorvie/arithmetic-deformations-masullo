module

public import StacksFrontier.LinearAlgebra.ExteriorPower.Wedge
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Appending

/-!
# The final differential in an ordered form

Paper: Complete I.3.5.5.1, pp. 107–108. The ordered map takes the operation of appending a
coefficient to exterior multiplication by its differential.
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

/-- Right multiplication in the exterior algebra by the differential of b. -/
def appendDifferential (n : ℕ) (b : E.obj) : Ω n →ₗ[R] Ω (n+1) :=
  let t : Ω 1 := exteriorPower.ιMulti E.obj 1 (fun _ => D R E.obj b)
  (LinearMap.flip (exteriorPower.wedgeMul (R := E.obj) (M := ω) n 1) t).restrictScalars R

theorem appendDifferential_val (n : ℕ) (b : E.obj) (w : Ω n) :
    (appendDifferential E n b w).val = w.val * ExteriorAlgebra.ι E.obj (D R E.obj b) := by
  unfold appendDifferential
  refine (exteriorPower.wedgeMul_apply_coe n 1 w _).trans ?_
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]

theorem word_last_form (n : ℕ) (x : Fin (n+2) → E.obj) :
    (φ (n+1)) (word F E x) = appendDifferential E n (x (Fin.last (n+1)))
      ((φ n) (word F E (fun i : Fin (n+1) => x i.castSucc))) := by
  rw [forms_word, forms_word]
  apply Subtype.ext
  rw [appendDifferential_val]
  simp only [Submodule.coe_smul_of_tower, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    smul_mul_assoc]
  rfl

theorem form_append (n : ℕ) (b : E.obj) (x : V n) :
    (φ (n+1)) (append F E n b x) = appendDifferential E n b ((φ n) x) := by
  have he : (φ (n+1)).comp (append F E n b) = (appendDifferential E n b).comp (φ n) := by
    apply word_ext F E _ _ (2^(n+1))
    · intro x y e
      exact forms_level F E _ _ _ (append_level F E b e)
    · intro x y e
      exact congrArg (appendDifferential E n b)
        (forms_level F E n x y (readLevel_mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) e))
    · intro x
      have h := word_last_form F E n (Fin.snoc x b)
      rw [← append_word F E n (Fin.snoc x b)] at h
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact h
  exact DFunLike.congr_fun he x

end Masullo.ADII.Scholze.SpecialComparison.Ordered
