module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Retract
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Replacement
public import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# A split summand for each nonzero Moore row

Paper: Complete I.3.5.3.1, pp. 102–103. The Moore inclusion and projection commute with the coefficient maps.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]
open AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open scoped Simplicial
local notation "Cx" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "M₀" => mooreRows R
local notation "upZ" => ComplexShape.up ℤ
local notation "down" => ComplexShape.embeddingDownNat

variable {X Y D : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ)}

/-- Include a reindexed Moore row into the original simplicial object. -/
@[expose] def intoRow (X : SimplicialObject Cx) (p : ℕ) :
    ((M₀).obj X).X (-↑p) ⟶ X _⦋p⦌ :=
  (rowIso X p).hom ≫ (inclusionOfMooreComplexMap X).f p

/-- Projection onto the reindexed row in the category of cochain complexes. -/
@[expose] def ontoRow (X : SimplicialObject Cx) (p : ℕ) :
    X _⦋p⦌ ⟶ ((M₀).obj X).X (-↑p) :=
  (PInftyToNormalizedMooreComplex X).f p ≫ (rowIso X p).inv

theorem into_onto (X : SimplicialObject Cx) (p : ℕ) :
    intoRow X p ≫ ontoRow X p = 𝟙 _ := by
  have h : inclusionOfMooreComplexMap X ≫ PInftyToNormalizedMooreComplex X = 𝟙 _ :=
    (splitMonoInclusionOfMooreComplexMap X).id
  unfold intoRow ontoRow
  erw [Category.assoc, ← Category.assoc ((inclusionOfMooreComplexMap X).f p),
    ← comp_f, h, id_f, Category.id_comp, Iso.hom_inv_id]

theorem intoRow_map (f : X ⟶ Y) (p : ℕ) :
    intoRow X p ≫ f.app (op ⦋p⦌) = ((M₀).map f).f (-↑p) ≫ intoRow Y p := by
  let g := (normalizedMooreComplex Cx).map f
  have h : (inclusionOfMooreComplexMap X).f p ≫ f.app (op ⦋p⦌) =
      g.f p ≫ (inclusionOfMooreComplexMap Y).f p :=
    congrArg (fun u => Hom.f u p) ((inclusionOfMooreComplex Cx).naturality f).symm
  unfold intoRow
  erw [Category.assoc, h]
  change _ = (extendMap g down).f (-↑p) ≫ _
  unfold rowIso
  erw [extendMap_f g down (ComplexShape.embeddingDownNat_f p), Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem ontoRow_map (f : X ⟶ Y) (p : ℕ) :
    ontoRow X p ≫ ((M₀).map f).f (-↑p) = f.app (op ⦋p⦌) ≫ ontoRow Y p := by
  let g := (normalizedMooreComplex Cx).map f
  have h : f.app (op ⦋p⦌) ≫ (PInftyToNormalizedMooreComplex Y).f p =
      (PInftyToNormalizedMooreComplex X).f p ≫ g.f p :=
    congrArg (fun u => Hom.f u p) (PInftyToNormalizedMooreComplex_naturality f)
  unfold ontoRow
  erw [← Category.assoc (f.app _), h]
  change _ ≫ (extendMap g down).f (-↑p) = _
  unfold rowIso
  erw [extendMap_f g down (ComplexShape.embeddingDownNat_f p), Category.assoc,
    Iso.inv_hom_id_assoc, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.BEDecalage.Residue
