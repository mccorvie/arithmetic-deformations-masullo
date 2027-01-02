module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_LastForm
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Codegeneracies

/-!
# Right coefficients and the Leibniz rule

Paper: Complete I.3.5.5.1, pp. 107–108. The degree-zero case and the rule for the
final differential are independent of normalization.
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

theorem appendDifferential_mul (n : ℕ) (a b : E.obj) (w : Ω n) :
    appendDifferential E n (a*b) w =
      b • appendDifferential E n a w + appendDifferential E n b (a • w) := by
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, appendDifferential_val,
    Derivation.leibniz, map_add, map_smul, mul_add, mul_smul_comm, smul_mul_assoc]
  exact add_comm _ _

theorem word_zero (a : Fin 1 → E.obj) : word F E a = (v 0) (a 0) := by
  rw [word, Fin.prod_univ_one]
  rfl

theorem forms_vertex_zero (b : E.obj) : ((φ 0) ((v 0) b)).val = b • (1 : W) := by
  rw [← word_zero F E (fun _ => b), forms_word]
  rw [Submodule.coe_smul_of_tower, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply]

theorem product_level {n k : ℕ} (z : V n) {x y : V n} (h : (ℓ n) k x = (ℓ n) k y) :
    (ℓ n) k (x * z) = (ℓ n) k (y * z) := by
  erw [map_mul, map_mul, h]

theorem forms_product_zero (b : E.obj) (x : V 0) :
    (φ 0) (x * (v 0) b) = b • (φ 0) x := by
  have e : (φ 0).comp (LinearMap.mulRight R ((v 0) b)) = b • (φ 0) := by
    apply word_ext F E _ _ (2^0)
    · intro x y h
      exact forms_level F E 0 _ _ (product_level F E _ h)
    · intro x y h
      exact congrArg (b • ·) (forms_level F E 0 _ _ h)
    · intro a
      change (φ 0) (word F E a * (v 0) b) = b • (φ 0) (word F E a)
      rw [word_zero, ← map_mul]
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower, forms_vertex_zero, forms_vertex_zero,
        mul_smul, smul_comm]
  exact DFunLike.congr_fun e x

end Masullo.ADII.Scholze.SpecialComparison.Ordered
