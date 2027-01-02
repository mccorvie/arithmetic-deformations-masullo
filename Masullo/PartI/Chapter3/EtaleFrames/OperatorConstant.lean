module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Family

/-!
# Recovery of the full strict diagram

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Before localization, the constant algebra construction agrees on the nose with the ordinary diagram of strict K-flat algebras after forgetting the positive labels.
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
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] originalBraiding

variable {S : Type 1} [SmallCategory S]
variable (G : S ⥤ CommMon (CochainComplex (ModuleCat.{0} R) ℤ))

/-- Retain exactly the arity and the strict K-flat algebra. -/
@[expose] def direct (hG : ∀ s, flatCochains R (G.obj s).X) :
    S × positive.FullSubcategory ⥤ FinPointed.{1} × CommMon Flat :=
  (CategoryTheory.Prod.snd S positive.FullSubcategory ⋙ OperatorLabels.arity).prod'
    (CategoryTheory.Prod.fst S positive.FullSubcategory ⋙ flatLift G hG)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The two families agree on all arities,
including nullary operations, changes of algebra and compositions. -/
theorem recovery (hG : ∀ s, flatCochains R (G.obj s).X) :
    flatOperation G hG ⋙ toFlatOp R = direct G hG ⋙ strictOperators Flat := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  change restrict (pack (flatCochains R) ((flatOperation G hG).obj x))
    (pack (flatCochains R) ((flatOperation G hG).obj y)) ((operation G).map f) = _
  rw [operation_map]
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  apply InducedCategory.hom_ext
  let l := f.2.hom.base.fiber j
  change (forgetTensor (fun _ => (flatObject (G.obj x.1) (hG x.1)).X) l).hom ≫
    originalProduct (G.obj x.1) l ≫ (G.map f.1).hom.hom =
    (strictProduct (flatObject (G.obj x.1) (hG x.1)) l).hom ≫ (G.map f.1).hom.hom
  erw [pack_product, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.OperatorConstant
