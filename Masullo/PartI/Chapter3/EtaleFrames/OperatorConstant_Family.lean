module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant_Operations

/-!
# Constant diagrams of flat algebras

Paper: Complete Theorem I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. A family of strict K-flat commutative algebras defines a family of actual K-flat tuples over the full category of positive labels.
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

/-- Substitute the constant algebra without changing the label. -/
@[expose] def substitute : S × positive.FullSubcategory ⥤
    ChainAlgebra R × positive.FullSubcategory :=
  (G ⋙ constant R).prod (𝟭 _)

/-- The operation on complexes over the labelled family. -/
@[expose] def operation : S × positive.FullSubcategory ⥤
    CategoryOfOperators.{1} Ch :=
  substitute G ⋙ family R

/-- Record K-flatness on every entry. -/
@[expose] def flatOperation (hG : ∀ s, flatCochains R (G.obj s).X) :
    S × positive.FullSubcategory ⥤ (flat R).FullSubcategory where
  obj x := ⟨(operation G).obj x, fun _ => hG x.1⟩
  map f := ObjectProperty.homMk ((operation G).map f)
  map_id x := InducedCategory.hom_ext ((operation G).map_id x)
  map_comp f g := InducedCategory.hom_ext ((operation G).map_comp f g)

theorem operation_map {x y : S × positive.FullSubcategory} (f : x ⟶ y) :
    (operation G).map f =
      ⟨f.2.hom.base,fun j =>
        originalProduct (G.obj x.1) (f.2.hom.base.fiber j) ≫ (G.map f.1).hom.hom⟩ :=
  family_map (G.map f.1) f.2

end Masullo.Complete.EInfinity.OperatorConstant
