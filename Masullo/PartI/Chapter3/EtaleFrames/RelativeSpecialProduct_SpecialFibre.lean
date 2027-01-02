module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Wedge
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Cochain
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Normalization

/-!
# Products on the actual termwise special fibre

Paper: Complete I.3.5.5.1, pp. 107–108. The ordered map on the diagonal is applied
after the specified algebra comparison. The source is the kernel normalization of the
special fibre, with the Alexander–Whitney product.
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

open Masullo.ADIV.PrimeComparison.HodgeTateCup
local notation "S" => Functor.obj (specialNerve F) E
local notation "X" => Functor.obj (specialModules F) E
local notation "Y" => Functor.obj (diagonalModules F) E
local notation "π" => NatTrans.app (SpecialComparison.comparison F) E
local notation "β" => NatTrans.app (specialToForms F) E
local notation "T" n:max => RelativeTotal.term X n

theorem mem_normalized_iff (n : ℕ) (x : (S).obj ⦋n⦌) :
    x ∈ T n ↔ x ∈ Masullo.Complete.EInfinity.normalized S n := by
  cases n <;> rfl

theorem aw_mem_term {i j n : ℕ} (h : i+j = n) (x : T i) (y : T j) :
    aw S h x.val y.val ∈ T n :=
  (mem_normalized_iff F E n _).mpr (Masullo.Complete.EInfinity.aw_mem S h
    ⟨x.val, (mem_normalized_iff F E i _).mp x.property⟩
    ⟨y.val, (mem_normalized_iff F E j _).mp y.property⟩)

/-- Restricted Alexander–Whitney product on the relative special fibre. -/
@[expose] def specialCup {i j n : ℕ} (h : i+j = n) :
    T i →ₗ[R] T j →ₗ[R] T n :=
  LinearMap.mk₂ R (fun x y => ⟨aw S h x.val y.val, aw_mem_term F E h x y⟩)
    (fun x x' y => Subtype.ext (aw_add_left S h x.val x'.val y.val))
    (fun a x y => Subtype.ext (aw_smul_left S h a x.val y.val))
    (fun x y y' => Subtype.ext (aw_add_right S h x.val y.val y'.val))
    (fun a x y => Subtype.ext (aw_smul_right S h a x.val y.val))

theorem evaluated_normal (n : ℕ) (x : T n) :
    Normal F E n (((π).app ⦋n⦌).hom x.val) := by
  cases n with
  | zero => rw [Normal]; trivial
  | succ n =>
    let y : RelativeTotal.term Y (n+1) := ((normalizedComparison F).app E).f (n+1) x
    have e : y.val = ((π).app ⦋n+1⦌).hom x.val :=
      normalization_map_val ((moduleComparison F).app E) (n+1) x
    rw [← e]
    exact (mem_term Y n y.val).mp y.property

theorem special_value (n : ℕ) (x : T n) :
    (β).f n x = (φ n) (((π).app ⦋n⦌).hom x.val) := by
  let y : RelativeTotal.term Y n := ((normalizedComparison F).app E).f n x
  have e : y.val = ((π).app ⦋n⦌).hom x.val :=
    normalization_map_val ((moduleComparison F).app E) n x
  change (φ n) (((RelativeTotal.inclusion R).app Y).f n y) = _
  rw [inclusion_val, e]

/-- The specific normalized special-fibre comparison preserves products on arbitrary
cochains, with no closedness hypothesis. -/
theorem special_wedge (i j : ℕ) (x : T i) (y : T j) :
    (β).f (i+j) (specialCup F E rfl x y) =
      exteriorPower.wedgeMul i j ((β).f i x) ((β).f j y) := by
  rw [special_value, special_value, special_value]
  change (φ (i+j)) (((π).app ⦋i+j⦌).hom (aw S rfl x.val y.val)) = _
  erw [aw_natural S π (rfl : i+j = i+j) x.val y.val]
  exact forms_wedge F E i j _ _ (evaluated_normal F E i x)

/-- The unit in the normalization. -/
@[expose] def specialUnit : T 0 := ⟨(1 : (S).obj ⦋0⦌), by rw [RelativeTotal.term]; exact Submodule.mem_top⟩

theorem special_unit : ((β).f 0 (specialUnit F E) : Ω 0).val = (1 : W) := by
  rw [special_value]
  change ((φ 0) (((π).app ⦋0⦌).hom 1)).val = _
  rw [map_one, forms_unit]

end Masullo.ADII.Scholze.SpecialComparison.Ordered
