module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLevels_Maps
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax

/-!
# The full diagram of chain algebras

The family of operators retains all maps, before restriction to positive labels.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorLevels

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

/-- Paper: Theorem I.1.6.4.3, p. 46. The external-product diagram as a
family of lax symmetric monoidal functors. -/
@[expose] def algebras (R : CommRingCat.{0}) :
    ChainAlgebra R ⥤ LaxBraidedFunctor Label (CochainComplex (ModuleCat.{0} R) ℤ) where
  obj A := LaxBraidedFunctor.of (levels A)
  map f := ⟨⟨transform f, instTransformMonoidal f⟩⟩
  map_id A := LaxBraidedFunctor.hom_ext rfl
  map_comp _ _ := LaxBraidedFunctor.hom_ext rfl

open TauCeti

/-- All levels, with the algebra as a second parameter. -/
@[expose] def diagram (R : CommRingCat.{0}) :
    ChainAlgebra R × CategoryOfOperators.{1} Label ⥤
      CategoryOfOperators.{1} (CochainComplex (ModuleCat.{0} R) ℤ) :=
  OperatorLax.family (algebras R)

theorem diagram_over (R : CommRingCat.{0}) :
    diagram R ⋙ CategoryOfOperators.toFinPointed _ =
      CategoryTheory.Prod.snd (ChainAlgebra R) (CategoryOfOperators.{1} Label) ⋙
        CategoryOfOperators.toFinPointed Label :=
  OperatorLax.family_over (algebras R)

end Masullo.Complete.EInfinity.OperatorLevels
