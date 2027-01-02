module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Cochain

/-!
# Appending a vertex to a relative diagonal

Paper: Complete I.3.5.5.1, pp. 107–108. A word is obtained by inserting the last vertex and
multiplying by a coefficient from that vertex. This operation is continuous.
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

/-- Append the coefficient at a fresh last vertex. -/
@[expose] def append (n : ℕ) (b : E.obj) : V n →ₗ[R] V (n+1) :=
  (LinearMap.mulRight R ((v (n+1)) b)).comp (δ n).hom.toLinearMap

theorem append_apply (n : ℕ) (b : E.obj) (x : V n) :
    append F E n b x = (δ n) x * (v (n+1)) b := by rfl

theorem append_word (n : ℕ) (x : Fin (n+2) → E.obj) :
    append F E n (x (Fin.last (n+1))) (word F E (fun i : Fin (n+1) => x i.castSucc)) =
      word F E x := by
  rw [append_apply]
  unfold word
  rw [Fin.prod_univ_castSucc (n := n+1)]
  refine congrArg (· * (v (n+1)) (x (Fin.last (n+1)))) ?_
  change ((δ n).hom) (∏ j, vertex F E ⦋n⦌ j (x j.castSucc)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  refine (vertex_simplex F (SimplexCategory.δ (Fin.last (n+1))) i (x i.castSucc)).trans ?_
  change vertex F E ⦋n+1⦌ ((SimplexCategory.δ (Fin.last (n+1))) i) (x i.castSucc) = _
  rw [SimplexCategory.δ_apply, Fin.succAbove_last]

theorem append_mul (n : ℕ) (x : V n) (b c : E.obj) :
    append F E n b x * (v (n+1)) c = append F E n (b*c) x := by
  rw [append_apply, append_apply, map_mul, mul_assoc]

theorem simplex_level {n m k : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) {x y : V n}
    (h : (ℓ n) k x = (ℓ n) k y) :
    (ℓ m) k ((Z).map g x) = (ℓ m) k ((Z).map g y) :=
  readLevel_map (Presentation.substitution (identity F E).refl g.toOrderHom) h

theorem append_level {n k : ℕ} (b : E.obj) {x y : V n}
    (h : (ℓ n) k x = (ℓ n) k y) :
    (ℓ (n+1)) k (append F E n b x) = (ℓ (n+1)) k (append F E n b y) := by
  erw [append_apply, append_apply, map_mul, map_mul]
  exact congrArg (· * _) (simplex_level F E (SimplexCategory.δ (Fin.last (n+1))) h)

end Masullo.ADII.Scholze.SpecialComparison.Ordered
