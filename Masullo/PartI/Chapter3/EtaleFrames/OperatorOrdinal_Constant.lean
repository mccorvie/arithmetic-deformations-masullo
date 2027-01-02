module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Components
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAssoc
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAug
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellNatural
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellSymmetry
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellUnit

/-!
# Constants in the actual relative algebra

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The canonical augmentation is a map of positive algebras. Its component at the empty finite set identifies it naturally in all coefficient maps.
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
theorem augmentations : ∃ o : Cell.Orders, ∀ A : Alg, HasAugmentation o A ((C₀ ⋙ W).obj A) := by
  obtain ⟨o,ho⟩ := RelativeAlgebra.cellPresentation_def
  let P := Cell.products RS o
  let D := Cell.diagram RS o
  have hn : P.Compatible :=
    P.compatible_iff.mpr (fun {_ _ _ _} ↦ Cell.products_compatible_apply RS o)
  have hu : P.Unital := P.unital_iff.mpr (Cell.products_unital_explicit RS o)
  have hc : P.Symmetric := P.symmetric_iff.mpr (Cell.products_symmetric RS o)
  have ha : P.Associative := P.associative_iff.mpr (Cell.products_associative RS o)
  let G := (Functor.whiskeringRight SimplexCategory _ _).obj (Dm) ⋙
    D.toSimplexWeights.functor (P.operations hn hu hc ha)
  let U := RelativeAlgebra.underlying R ⋙ single (ModuleCat R) (ComplexShape.up ℤ) 0
  have e : G ⋙ ChainAlgebra.evaluation RS =
      (Functor.whiskeringRight Δ _ _).obj U ⋙ D.toSimplexWeights.total oi := by
    unfold G U
    rw [Functor.assoc, SimplexWeights.evaluation_functor, ← RelativeAlgebra.discrete_evaluation]
    rfl
  refine ⟨o, fun A => ?_⟩
  apply (ho R ((C₀).obj A) (fun T _ => HasAugmentation o A T) hn hu hc ha e).mpr
  exact hasAugmentation o A (P.operations hn hu hc ha) (P.preservesConstants _ _ _ _
    (Cell.diagram_bounded RS o) (P.augmented_iff.mpr (Cell.products_augmented RS o)))

end Masullo.Complete.EInfinity.OperatorOrdinal
