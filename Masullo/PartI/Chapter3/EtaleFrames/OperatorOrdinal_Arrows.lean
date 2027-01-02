module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Constant

/-!
# Naturality of the positive augmentation

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Detect the equation at the empty finite set and use naturality of the comparison for complexes there.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Masullo.ADII.Scholze
open scoped Simplicial

attribute [local instance] FintypeCat.fintype

variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Dm" => DiscreteAlgebras.embed (RelativeAlgebra.discrete R)
local notation "W" => RelativeAlgebra.functor R
local notation "zi" => FintypeCat.of (Fin 0)
local notation "oi" => FintypeCat.of (Fin 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ SimplexCategory ⥤ Alg)
local notation "X₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (Dm ⋙ SimplexWeights.coefficients zi)

variable (R) in
/-- The simultaneous augmentation from the discrete algebras. -/
theorem augmentation_exists :
    ∃ η : Dm ⟶ C₀ ⋙ W, (∀ A, QuasiIso ((η.app A).app oi)) ∧
      ∃ o : Cell.Orders, ∀ (A : Alg) (I : FintypeCat.{0}),
        ∃ h : ((C₀ ⋙ W).obj A).level I =
            (Functor.const Δ ⋙ total ((Cell.diagram RS o).K I)).obj (((Dm).obj A).level I),
          (η.app A).app I ≫ eqToHom h = (constComparison ((Cell.diagram RS o).ε I)).app _ := by
  obtain ⟨o,h⟩ := augmentations R
  unfold HasAugmentation at h
  choose f hf hg using h
  let D := Cell.diagram RS o
  let C := Dm ⋙ SimplexWeights.coefficients zi
  let e := eqToHom (at_empty (R := R) o)
  let t := constComparison (D.ε zi)
  have hv (A : Alg) : (f A).app zi ≫ e.app A = t.app (C.obj A) := by
    obtain ⟨u,hu⟩ := hg A zi
    dsimp only [e]
    rw [eqToHom_app]
    exact hu
  refine ⟨⟨f, ?_⟩, hf, o, hg⟩
  intro A B g
  apply from_discrete
  change C.map g ≫ (f B).app zi = (f A).app zi ≫ ((C₀ ⋙ W) ⋙ SimplexWeights.coefficients zi).map g
  have : IsIso e := by unfold e; infer_instance
  apply (cancel_mono (e.app B)).mp
  erw [Category.assoc, hv B, Category.assoc, e.naturality,
    ← Category.assoc ((f A).app zi), hv A]
  exact t.naturality (C.map g)

variable (R) in
/-- The natural comparison is built from the actual cell augmentation. -/
def augmentation : Dm ⟶ C₀ ⋙ W :=
  (augmentation_exists R).choose

theorem augmentation_quasi (A : Alg) :
    QuasiIso ((ChainAlgebra.evaluation RS).map ((augmentation R).app A)) :=
  (augmentation_exists R).choose_spec.1 A

variable (R) in
theorem augmentation_formula :
    ∃ o : Cell.Orders, ∀ (A : Alg) (I : FintypeCat.{0}),
      ∃ h : ((C₀ ⋙ W).obj A).level I =
          (Functor.const Δ ⋙ total ((Cell.diagram RS o).K I)).obj (((Dm).obj A).level I),
        ((augmentation R).app A).app I ≫ eqToHom h =
          (constComparison ((Cell.diagram RS o).ε I)).app _ :=
  (augmentation_exists R).choose_spec.2

end Masullo.Complete.EInfinity.OperatorOrdinal
