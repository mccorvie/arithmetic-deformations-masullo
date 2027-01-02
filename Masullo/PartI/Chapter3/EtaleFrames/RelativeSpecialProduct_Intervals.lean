module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Appending
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Cochains

/-!
# The last face of an Alexander–Whitney product

Paper: Complete I.3.5.5.1, pp. 107–108. Appending one vertex on the right commutes with
the cup product on the entire completed diagonal.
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

theorem aw_zero (i : ℕ) (x : V i) (b : E.obj) :
    (aw₀ i 0) x ((v 0) b) = x * (v i) b := by
  have e : (front i 0) = 𝟙 ⦋i⦌ := by ext k : 3; rfl
  unfold aw
  rw [e, CategoryTheory.Functor.map_id]
  refine congrArg (x * ·) ((vertex_simplex F (back i 0) (Fin.last 0) b).trans ?_)
  exact congrArg (fun z : Fin (i+1) => vertex F E ⦋i⦌ z b)
    (Fin.ext (show 0 + i = i from zero_add i))

private theorem front_last (i j : ℕ) :
    (front i j) ≫ SimplexCategory.δ (Fin.last (i+j+1)) = (front i (j+1)) := by
  ext k : 3
  change (Fin.last (i+j+1)).succAbove ((front i j).toOrderHom k) = _
  rw [Fin.succAbove_last]
  rfl

private theorem back_last (i j : ℕ) :
    (back i j) ≫ SimplexCategory.δ (Fin.last (i+j+1)) =
      SimplexCategory.δ (Fin.last (j+1)) ≫ (back i (j+1)) := by
  ext k : 3
  change (Fin.last (i+j+1)).succAbove ((back i j).toOrderHom k) =
    (back i (j+1)).toOrderHom ((Fin.last (j+1)).succAbove k)
  rw [Fin.succAbove_last, Fin.succAbove_last]
  rfl

theorem aw_append (i j : ℕ) (x : V i) (y : V j) (b : E.obj) :
    (aw₀ i (j+1)) x (append F E j b y) = append F E (i+j) b ((aw₀ i j) x y) := by
  have h : (back i (j+1)).toOrderHom (Fin.last (j+1)) = Fin.last (i+j+1) := by
    apply Fin.ext
    change j + 1 + i = i + j + 1
    omega
  have hv : ((Z).map (back i (j+1))).hom ((v (j+1)) b) = (v (i+j+1)) b := by
    refine (vertex_simplex F (back i (j+1)) (Fin.last (j+1)) b).trans ?_
    rw [h]
    rfl
  rw [append_apply, append_apply]
  unfold aw
  change ((Z).map (front i (j+1))).hom x *
    ((Z).map (back i (j+1))).hom (((Z).map (SimplexCategory.δ (Fin.last (j+1)))).hom y *
      (v (j+1)) b) = ((Z).map (SimplexCategory.δ (Fin.last (i+j+1)))).hom (_ * _) *
      (v (i+j+1)) b
  rw [map_mul, hv, map_mul, ← mul_assoc, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← AlgHom.comp_apply, ← CommAlgCat.hom_comp, ← CommAlgCat.hom_comp,
    ← CommAlgCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    front_last, back_last]

/-- The cup product with fixed first argument. -/
@[expose] def leftAction (i j : ℕ) (x : V i) : V j →ₗ[R] V (i+j) where
  toFun y := (aw₀ i j) x y
  map_add' := aw_add_right _ _ _
  map_smul' a y := aw_smul_right _ _ a x y

theorem aw_level {i j k : ℕ} (x : V i) {y z : V j} (h : (ℓ j) k y = (ℓ j) k z) :
    (ℓ (i+j)) k ((aw₀ i j) x y) = (ℓ (i+j)) k ((aw₀ i j) x z) := by
  unfold aw
  erw [map_mul, map_mul]
  exact congrArg (_ * ·) (simplex_level F E (back i j) h)

end Masullo.ADII.Scholze.SpecialComparison.Ordered
