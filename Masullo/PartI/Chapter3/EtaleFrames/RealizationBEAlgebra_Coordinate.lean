module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Vertices

/-! # Comparing the two inclusions of the vertex summand -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂ Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle
open Masullo.ADII.Higher BarrattEccles InjectionBar InjectionBar.Element External Equiv
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}}
local notation "C" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "T" => simplicialTotal R
local notation "c" => ComplexShape.up ℤ
local notation "dn" => ComplexShape.embeddingDownNat
local notation "πₙ" => PInftyToNormalizedMooreComplex

section
local notation "constS" => Functor.const SimplexCategoryᵒᵖ

private theorem first_row (Z : C) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((mooreRows R).obj ((constS).obj Z)).X i) := by
  by_cases h : 0 < i
  · exact isZero_extend_X _ dn _ (fun n ↦ by rw [ComplexShape.embeddingDownNat_f]; omega)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -((n+1 : ℕ) : ℤ) := ⟨i.natAbs - 1, by omega⟩
  let X : SimplicialObject C := (constS).obj Z
  apply IsZero.of_iso _ (rowIso X (n+1))
  have he := HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n 0 (by simp)
  change (inclusionOfMooreComplexMap X).f (n+1) ≫ 𝟙 _ = 0 at he
  rw [Category.comp_id] at he
  apply (IsZero.iff_id_eq_zero _).mpr
  have hs := congrArg (fun f ↦ Hom.f f (n+1)) (inclusion_projection X)
  rw [comp_f, he, zero_comp, id_f] at hs
  exact hs.symm

private theorem first_column (K : HomologicalComplex₂ (ModuleCat.{0} R) c c)
    (hK : ∀ i, i ≠ 0 → IsZero (K.X i)) (n : ℤ) :
    IsIso (ιTotal K c 0 n n (zero_add n)) := by
  let f (i j : ℤ) (h : i + j = n) : (K.X i).X j ⟶ (K.X 0).X n :=
    if e : i = 0 then eqToHom (by subst i; rw [zero_add] at h; subst j; rfl) else 0
  refine ⟨K.totalDesc (c₁₂ := c) (i₁₂ := n) f, ?_, ?_⟩
  · rw [ι_totalDesc]
    simp only [f, dite_eq_left rfl, eqToHom_refl]
  · apply total.hom_ext c
    intro i j h
    by_cases hi : i = 0
    · subst i
      obtain rfl : j = n := (zero_add j).symm.trans h
      rw [ι_totalDesc_assoc, Category.comp_id]
      simp only [f, dite_eq_left rfl, eqToHom_refl, Category.id_comp]
    · exact ((HomologicalComplex.eval _ _ j).map_isZero (hK i hi)).eq_of_src _ _

private theorem includeZero_constant (Z : C) : IsIso (includeZero ((constS).obj Z)) := by
  let X : SimplicialObject C := (constS).obj Z
  have hp : IsIso ((πₙ X).f 0) := by
    refine ⟨(inclusionOfMooreComplexMap X).f 0, ?_, ?_⟩
    · erw [← comp_f, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
      rfl
    · erw [← comp_f, inclusion_projection, id_f]
      rfl
  suffices ∀ p, IsIso ((includeZero X).f p) from Hom.isIso_of_components (includeZero X)
  intro p
  rw [includeZero_f]
  have ha := first_column ((mooreRows R).obj X) (first_row Z) p
  have hb : IsIso ((rowIso X 0).inv.f p) := inferInstance
  have hc : IsIso (((πₙ X).f 0).f p) := inferInstance
  exact IsIso.comp_isIso' hc (IsIso.comp_isIso' hb ha)

/-- The two normalizations on constant simplicial objects. This isolates
the comparison with the opaque map `vertices` at constant diagrams. -/
def alignment (Z : C) : Z ≅ Z :=
  letI := includeZero_constant Z
  letI := vertices_constant Z
  asIso (vertices ((constS).obj Z)) ≪≫ (asIso (includeZero ((constS).obj Z))).symm

private lemma aligned (Z : C) :
    (alignment Z).hom ≫ includeZero ((constS).obj Z) = vertices ((constS).obj Z) := by
  have := includeZero_constant Z
  erw [alignment, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

theorem alignment_natural {Z W : C} (f : Z ⟶ W) :
    (alignment Z).hom ≫ f = f ≫ (alignment W).hom := by
  have := includeZero_constant W
  apply (cancel_mono (includeZero ((constS).obj W))).mp
  erw [Category.assoc, ← includeZero_natural ((constS).map f), ← Category.assoc, aligned,
    vertices_natural, Category.assoc, aligned]
  rfl

private def extendVertex (X : SimplicialObject C) : (constS).obj (X _⦋0⦌) ⟶ X where
  app s := X.map (SimplexCategory.const s.unop ⦋0⦌ 0).op
  naturality s t f := by
    erw [Functor.const_obj_map, Category.id_comp, ← X.map_comp]
    exact congrArg X.map (Subsingleton.elim _ _)

/-- Naturality reduces the identification of the two maps to constant diagrams. -/
theorem vertices_factor (X : SimplicialObject C) :
    vertices X = includeZero X ≫ (alignment ((T).obj X)).hom := by
  have h : (extendVertex X).app (op ⦋0⦌) = 𝟙 _ := by
    unfold extendVertex
    dsimp only
    rw [SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0), op_id, X.map_id]
    rfl
  erw [← alignment_natural, ← Category.id_comp (includeZero X), ← h,
    ← includeZero_natural, ← Category.assoc, aligned, vertices_natural, h, Category.id_comp]

end

end RealizationBE
end Masullo.Complete.EInfinity
