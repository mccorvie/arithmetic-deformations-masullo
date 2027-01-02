module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorConstant
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton

/-!
# Trivial resolutions of a K-flat operator family

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Every K-flat entry admits the identity resolution, functorially for the entire diagram.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorConstant

open CategoryTheory MonoidalCategory Masullo.ADII.Higher
open OperatorLabels InjectionBar SSet OperatorDescent OperatorDescent.Series
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms
variable {R : CommRingCat.{0}}

open TauCeti CategoryOfOperators OperatorLevels OperatorTuples OperatorRestriction DiscreteResolution
open scoped CategoryTheory.Prod
attribute [local instance high] resolutionFlatBraided

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

open OperatorRealization
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] originalBraiding

variable {S : Type 1} [SmallCategory S]
variable (G : S ⥤ CommMon (CochainComplex (ModuleCat.{0} R) ℤ))

/-- The simultaneous identity resolution of the operation diagram. -/
@[expose] def identityChoice (hG : ∀ s, flatCochains R (G.obj s).X) :
    S × positive.FullSubcategory ⥤ Choice (flat R) (weak R) where
  obj x := {
    source := (operation G).obj x
    target := (operation G).obj x
    arrow := 𝟙 _
    good := fun _ => hG x.1
    weak := weak_id R _ }
  map f := ⟨(operation G).map f,(operation G).map f,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id x := Choice.Hom.ext ((operation G).map_id x) ((operation G).map_id x)
  map_comp f g := Choice.Hom.ext ((operation G).map_comp f g) ((operation G).map_comp f g)

theorem identity_source (hG : ∀ s, flatCochains R (G.obj s).X) :
    identityChoice G hG ⋙ goodSource (flat R) (weak R) = flatOperation G hG := rfl

theorem identity_target (hG : ∀ s, flatCochains R (G.obj s).X) :
    identityChoice G hG ⋙ projection (flat R) (weak R) = operation G := rfl

end Masullo.Complete.EInfinity.OperatorConstant
