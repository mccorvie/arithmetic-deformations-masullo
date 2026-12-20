module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Forms

/-! # Compatibility with products on normalized cochains

For a back face of positive degree the last derivative falls entirely on
the second factor. For a back face of degree zero, normalization kills the
extra summand in the Leibniz rule after the last two vertices are merged.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory Crystalline DividedPowers HomologicalComplex exteriorPower
open ADIV ADIV.PrimeComparison.Poincare
open scoped Classical TensorProduct Simplicial
attribute [local instance] dpMorphismRingHomClass ADIV.AllOrders.Presentation.pdLimitAlgebra

universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable (V : Presentation (A ⧸ G.I))
local notation "E(" V "," n ")" => ADIV.AllOrders.Presentation.pdEnvelope (chart (G := G) V n)
local notation "T(" V "," n ")" => Masullo.System.limit
  (ADIV.AllOrders.Presentation.pdLevels (chart (G := G) V n))

open SimplexCategory

/-- Normalization expressed on the completed PD envelopes. -/
@[expose] public def IsNormal (n : ℕ) : T(V,n) → Prop :=
  match n with
  | 0 => fun _ => True
  | n+1 => fun x => ∀ j : Fin (n+1), reindex (𝟙 V) (σ j) x = 0

private theorem earlier (n : ℕ) (j : Fin (n+1)) (k : Fin (n+3)) :
    (σ j.castSucc).toOrderHom k = Fin.last (n+1) ↔ k = Fin.last (n+2) := by
  change j.castSucc.predAbove k = _ ↔ _
  constructor
  · intro h
    by_cases hk : k ≤ j.castSucc.castSucc
    · rw [Fin.predAbove_of_le_castSucc _ _ hk] at h
      have hv := congrArg Fin.val h
      simp only [Fin.coe_castPred, Fin.val_last] at hv
      change k.val ≤ j.val at hk
      omega
    · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hk)] at h
      have hv := congrArg Fin.val h
      simp only [Fin.val_pred, Fin.val_last] at hv
      exact Fin.ext (by rw [Fin.val_last]; omega)
  · rintro rfl
    exact Fin.predAbove_right_last

private theorem diff_normal (n : ℕ) (x : T(V,n+1)) (hx : IsNormal V (n+1) x) (i : V.V) :
    IsNormal V n (differentiate V n i x) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [IsNormal] at hx ⊢
    intro j
    have h := σ_comp_σ (i := j) (j := Fin.last n) (Fin.le_last _)
    rw [Fin.succ_last] at h
    simp only [differentiate, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [reindex_comp, ← h, ← reindex_comp, ← partial_simplex _ (earlier n j),
      hx, map_zero, map_zero]

private def front (i j : ℕ) : ⦋i⦌ ⟶ ⦋i+j⦌ := subinterval 0 i (by omega)
private def back (i j : ℕ) : ⦋j⦌ ⟶ ⦋i+j⦌ := subinterval i j le_rfl

private theorem front_zero (i : ℕ) : front i 0 = 𝟙 ⦋i⦌ := by
  ext k : 3
  rfl

private theorem back_zero (i : ℕ) : back i 0 = SimplexCategory.const ⦋0⦌ ⦋i⦌ (Fin.last i) := by
  ext k : 3
  apply Fin.ext
  change k.val + i = i
  have hk : k.val < 1 := k.isLt
  omega

private theorem front_skip (i j : ℕ) (k : Fin (i+1)) :
    (front i (j+1)).toOrderHom k ≠ Fin.last (i+j+1) := by
  intro h
  have hv := congrArg Fin.val h
  change k.val + 0 = i+j+1 at hv
  omega

private theorem back_last (i j : ℕ) (k : Fin (j+2)) :
    (back i (j+1)).toOrderHom k = Fin.last (i+j+1) ↔ k = Fin.last (j+1) := by
  rw [Fin.ext_iff, Fin.ext_iff]
  change k.val + i = i+j+1 ↔ k.val = j+1
  omega

private theorem front_merge (i j : ℕ) : front i (j+1) ≫ σ (Fin.last (i+j)) = front i j := by
  ext k : 3
  change (Fin.last (i+j)).predAbove ((front i (j+1)).toOrderHom k) = _
  erw [Fin.predAbove_last_of_ne_last (front_skip i j k)]
  rfl

private theorem back_merge (i j : ℕ) :
    back i (j+1) ≫ σ (Fin.last (i+j)) = σ (Fin.last j) ≫ back i j := by
  ext k : 3
  change (Fin.last (i+j)).predAbove ((back i (j+1)).toOrderHom k) =
    (back i j).toOrderHom ((Fin.last j).predAbove k)
  by_cases h : k = Fin.last (j+1)
  · rw [(back_last i j k).mpr h, Fin.predAbove_right_last, h, Fin.predAbove_right_last]
    exact Fin.ext (Nat.add_comm _ _)
  · erw [Fin.predAbove_last_of_ne_last (mt (back_last i j k).mp h),
      Fin.predAbove_last_of_ne_last h]
    rfl

private def product (i j : ℕ) (x : T(V,i)) (y : T(V,j)) : T(V,i+j) :=
  reindex (𝟙 V) (front i j) x * reindex (𝟙 V) (back i j) y

private theorem partial_product (i j : ℕ) (x : T(V,i)) (y : T(V,j+1)) (l : V.V) :
    partialLast V (i+(j+1)) l (product V i (j+1) x y) =
      reindex (𝟙 V) (front i (j+1)) x *
      reindex (𝟙 V) (back i (j+1)) (partialLast V (j+1) l y) := by
  rw [product, partial_mul, partial_skip (front i (j+1)) (front_skip i j) l x, mul_zero, add_zero,
    partial_simplex (back i (j+1)) (back_last i j) l y]

private theorem product_step (i j : ℕ) (x : T(V,i)) (y : T(V,j+1)) (l : V.V) :
    differentiate V (i+j) l (product V i (j+1) x y) =
      product V i j x (differentiate V j l y) := by
  refine (congrArg (reindex (𝟙 V) (σ (Fin.last (i+j)))) (partial_product V i j x y l)).trans ?_
  simp only [product, differentiate, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  have hf := reindex_comp (𝟙 V) (𝟙 V) (front i (j+1)) (σ (Fin.last (i+j))) x
  have hb := reindex_comp (𝟙 V) (𝟙 V) (back i (j+1)) (σ (Fin.last (i+j))) (partialLast V (j+1) l y)
  rw [front_merge, Category.id_comp] at hf
  rw [back_merge, ← reindex_comp] at hb
  exact congrArg₂ (· * ·) hf hb

private theorem product_zero_step (i : ℕ) (x : T(V,i+1)) (hx : IsNormal V (i+1) x)
    (y : T(V,0)) (l : V.V) :
    differentiate V i l (product V (i+1) 0 x y) =
      product V i 0 (differentiate V i l x) y := by
  rw [IsNormal] at hx
  simp only [product, front_zero, back_zero, reindex_id, differentiate, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  rw [partial_mul, map_add, map_mul, hx, zero_mul, zero_add, map_mul, reindex_comp,
    SimplexCategory.const_comp, Category.id_comp, mul_comm]
  rw [show (σ (Fin.last i)).toOrderHom (Fin.last (i+1)) = Fin.last i from Fin.predAbove_right_last]

private theorem product_zero (i : ℕ) (x : T(V,i)) (hx : IsNormal V i x) (y : T(V,0)) :
    ambient V i (value V i (product V i 0 x y)) =
      ambient V i (value V i x) * ambient V 0 (value V 0 y) := by
  induction i with
  | zero =>
    have h : back 0 0 = 𝟙 ⦋0⦌ := by
      ext k : 3
      rfl
    simp only [product, front_zero, h, reindex_id,
      ambient_zero, map_mul]
  | succ i ih =>
    rw [ambient_succ, ambient_succ V i x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [product_zero_step V i x hx, ih _ (diff_normal V i x hx l), ambient_zero,
      mul_assoc, mul_assoc, Algebra.commutes]

private theorem product_formula (i j : ℕ) (x : T(V,i)) (hx : IsNormal V i x) (y : T(V,j)) :
    ambient V (i+j) (value V (i+j) (product V i j x y)) =
      ambient V i (value V i x) * ambient V j (value V j y) := by
  induction j with
  | zero => exact product_zero V i x hx y
  | succ j ih =>
    refine (ambient_succ V (i+j) (product V i (j+1) x y)).trans ?_
    rw [ambient_succ V j y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [product_step, ih, mul_assoc]

local notation "K" => CategoryTheory.Functor.obj algebraCochains (CategoryTheory.Functor.obj (diagram G) V)

/-- The normalized Alexander–Whitney product maps to the wedge product, already
at the level of cochains. Only the front factor needs to be normalized. -/
public theorem toForms_mul (i j : ℕ) (x : (K).X i) (y : (K).X j)
    (hx : IsNormal V i (coordinates V i x)) :
    (toForms V).f (i+j) (frontBack ((diagram G).obj V) rfl x y) =
      wedgeForms V.R.ring rfl ((toForms V).f i x) ((toForms V).f j y) := by
  have hp : coordinates V (i+j) (frontBack ((diagram G).obj V) rfl x y) =
      product V i j (coordinates V i x) (coordinates V j y) := by
    erw [frontBack_apply]
    exact (map_mul (coord V ⦋i+j⦌).hom.hom _ _).trans
      (congrArg₂ (· * ·) (simplex_coord V (front i j) x) (simplex_coord V (back i j) y))
  erw [toForms_apply, hp, toForms_apply, toForms_apply]
  apply Subtype.ext
  refine (product_formula V i j (coordinates V i x) hx (coordinates V j y)).trans ?_
  let a : ⋀[V.R.ring]^i Ω[V.R.ring⁄B] := value V i (coordinates V i x)
  let b : ⋀[V.R.ring]^j Ω[V.R.ring⁄B] := value V j (coordinates V j y)
  exact ((coe_degCongr rfl (wedgeMul i j a b)).trans (wedgeMul_apply_coe i j a b)).symm

end Masullo.PartII.Chapter2.FactorialNerve
