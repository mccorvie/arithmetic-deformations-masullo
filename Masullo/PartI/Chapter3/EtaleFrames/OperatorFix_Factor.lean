module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFix_Output

/-!
# Factorization as actual operators

Recombining the two operators recovers the original map on the nose, with all orderings and unused inputs.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {X X' X'' Y Y' Y'' : CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ)}

theorem first_last (f : X ⟶ Y) : first R f ≫ last R f = f := by
  refine CategoryOfOperators.hom_ext (Category.comp_id f.base) fun j => ?_
  dsimp only [last,ι]
  erw [comp_ofFamily_app]
  dsimp only [first]
  erw [RelativeFlat.left_proj R (f.app j)]
  rfl

end Masullo.Complete.EInfinity.OperatorTuples
