module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Correction
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Intervals

/-!
# Alexander–Whitney products are sent to exterior products

Paper: Complete I.3.5.5.1, pp. 107–108. Only the left input must be normalized. No
cocycle condition is required on either factor.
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

open Masullo.ADIV.PrimeComparison.HodgeTateCup SimplexCategory
local notation "aw₀" i:max j:max =>
  Masullo.ADIV.PrimeComparison.HodgeTateCup.aw Z (rfl : i + j = i + j)
local notation "front" i:max j:max => subinterval 0 i (by omega : 0 + i ≤ i + j)
local notation "back" i:max j:max => subinterval i j (le_rfl : i + j ≤ i + j)

private theorem extend_words (i j : ℕ) (x : V i)
    (e : ∀ y : Fin (j+1) → E.obj, (φ (i+j)) ((aw₀ i j) x (word F E y)) =
      exteriorPower.wedgeMul i j ((φ i) x) ((φ j) (word F E y))) (y : V j) :
    (φ (i+j)) ((aw₀ i j) x y) = exteriorPower.wedgeMul i j ((φ i) x) ((φ j) y) := by
  have he : (φ (i+j)).comp (leftAction F E i j x) =
      ((exteriorPower.wedgeMul i j ((φ i) x)).restrictScalars R).comp (φ j) := by
    apply word_ext F E _ _ (2^(i+j))
    · intro y z h
      exact forms_level F E _ _ _ (aw_level F E x h)
    · intro y z h
      exact congrArg (exteriorPower.wedgeMul i j ((φ i) x)) (forms_level F E _ _ _
        (readLevel_mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_left j i)) h))
    · exact e
  exact DFunLike.congr_fun he y

/-- The ordered form map on the completed relative diagonal preserves cup products
for every normalized left cochain. -/
theorem forms_wedge (i j : ℕ) (x : V i) (y : V j) (hx : Normal F E i x) :
    (φ (i+j)) ((aw₀ i j) x y) = exteriorPower.wedgeMul i j ((φ i) x) ((φ j) y) := by
  induction j with
  | zero =>
    apply extend_words
    intro a
    erw [word_zero, aw_zero, last_coefficient F E i _ x hx]
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, exteriorPower.wedgeMul_apply_coe,
      forms_vertex_zero, mul_smul_comm, mul_one]
  | succ j ih =>
    apply extend_words
    intro a
    rw [← append_word F E j a, aw_append]
    apply Subtype.ext
    erw [exteriorPower.wedgeMul_apply_coe, form_append F E (i+j), form_append F E j,
      appendDifferential_val, ih, exteriorPower.wedgeMul_apply_coe,
      appendDifferential_val, mul_assoc]

theorem forms_unit : ((φ 0) (1 : V 0)).val = (1 : W) := by
  rw [← map_one (v 0), forms_vertex_zero, one_smul]

end Masullo.ADII.Scholze.SpecialComparison.Ordered
