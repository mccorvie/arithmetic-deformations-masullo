module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Packing

/-!
# Recovery on pointed maps

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The level functor on a constant object retains the full operation on each fibre, simultaneously in every algebra map.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorConstant

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar SSet
open scoped Mixed TensorProduct MonObj Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

open TauCeti CategoryOfOperators OperatorLevels OperatorTuples OperatorRestriction DiscreteResolution
open scoped CategoryTheory.Prod
attribute [local instance high] resolutionFlatBraided

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

open OperatorRealization
variable {A B : CommMon (CochainComplex (ModuleCat.{0} R) ℤ)}
variable {X Y : positive.FullSubcategory}

/-- The ordered fold in the original symmetric tensor presentation. -/
@[expose] def originalProduct (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))
    {I : Type} (l : List I) : listTensor (fun _ => A.X) l ⟶ A.X :=
  strictProduct A l

attribute [local instance] CochainComplex.symmetricCategory

local instance (priority := high) originalBraiding (S : CommRingCat.{0}) :
    BraidedCategory (CochainComplex (ModuleCat.{0} S) ℤ) :=
  Mixed.cochainSymmetric.toBraidedCategory

theorem family_map (f : A ⟶ B) (g : X ⟶ Y) :
    (family R).map (map (A := A) (B := B) f ×ₘ g) =
      ⟨g.hom.base,fun j => originalProduct A (g.hom.base.fiber j) ≫ f.hom.hom⟩ := by
  have e : (map (A := A) (B := B) f ×ₘ g) = (𝟙 (obj A) ×ₘ g) ≫ (map (A := A) (B := B) f ×ₘ 𝟙 Y) :=
    Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm
  rw [e, Functor.map_comp, family_fixed, family_parameter]
  refine CategoryOfOperators.hom_ext (Category.comp_id g.hom.base) fun j => ?_
  dsimp only [OperatorLax.entry, CategoryOfOperators.ι]
  erw [comp_ofFamily_app, OperatorLax.send_app, product,
    listTensorPermIso_self, Iso.refl_hom, Category.id_comp]

end Masullo.Complete.EInfinity.OperatorConstant
