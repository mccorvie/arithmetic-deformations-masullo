module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsVertices

/-!
# The vertex column is the strict limit

Paper: Complete I.2.1.2.1, pp. 55–56. An element supported on vertices whose
differential is also supported there descends to the ordinary limit.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "P" => System.ofFunctor F
local notation "G" q:max => F ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q
local notation "P₀" q:max => zeroSystem (G q)

open Limits
variable {m : ℤ}

theorem vertex_surjective (y : (P).total m)
    (hy : Above F m y) (hd : Above F (m+1) ((P).diffHom m y)) :
    ∃ a : (limit (G m) : ModuleCat.{0} R), vertices F m a = y := by
  have h : m + (0:ℕ) = m := by simp
  obtain ⟨x,hx⟩ := (stringsTotal (G m) 0).surjective (extract F m h y)
  have hz := (extract_diff F h y hy).trans (extract_zero F _ _ (hd _ (by omega)))
  rw [← hx] at hz
  have he := (diffHom_stringsTotal (G m) 0 x).symm.trans hz
  have h0 := (stringsTotal (G m) 1).map_eq_zero_iff.mp he
  obtain ⟨a,ha⟩ := exists_εₗ (G m) x.val
    ((roos_d (G m) 0 x.val).trans (congrArg Subtype.val h0))
  refine ⟨a, eval_ext F _ _ (vertices_above F a) hy fun j => ?_⟩
  rw [vertices_eval, vertex_row F y x hx.symm]
  exact congrFun ha (ComposableArrows.mk₀ j)

theorem vertices_injective (m : ℤ) : Function.Injective (vertices F m) := by
  intro a b e
  apply Concrete.limit_ext
  intro i
  exact (vertices_eval F a i).symm.trans
    ((congrArg ((P).evalHom i m) e).trans (vertices_eval F b i))

theorem vertices_add (a b : (limit (G m) : ModuleCat.{0} R)) :
    vertices F m (a+b) = vertices F m a + vertices F m b := by
  refine eval_ext F _ _ (vertices_above F _) ?_ ?_
  · intro d hd k κ j S
    change (vertices F m a).val k κ j S d + (vertices F m b).val k κ j S d = 0
    rw [vertices_above F a d hd, vertices_above F b d hd, add_zero]
  · intro i
    rw [map_add, vertices_eval, vertices_eval, vertices_eval, map_add]
    rfl

theorem vertices_smul (r : R) (a : (limit (G m) : ModuleCat.{0} R)) :
    vertices F m (r • a) = r • vertices F m a := by
  refine eval_ext F _ _ (vertices_above F _) ?_ ?_
  · intro d hd k κ j S
    change r • (vertices F m a).val k κ j S d = 0
    rw [vertices_above F a d hd, smul_zero]
  · intro i
    rw [map_smul, vertices_eval, vertices_eval, map_smul]
    rfl

/-- The linear map from the ordinary limit to total cochains of the same degree. -/
def vertexMap (m : ℤ) : (limit (G m) : ModuleCat.{0} R) →ₗ[R] (P).total m where
  toFun := vertices F m
  map_add' := vertices_add F
  map_smul' := vertices_smul F

theorem vertexMap_apply (a : (limit (G m) : ModuleCat.{0} R)) :
    vertexMap F m a = vertices F m a := by rfl

end Masullo.Complete.EInfinity.Holim.RowLimit
