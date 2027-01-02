module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorStrict_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution_Realization
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Cylinder

/-!
# The actual discrete polynomial resolution

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Compare the resolution and its augmentation as a family on all ordinary algebras, with positive constant models at both ends.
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

variable (R : CommRingCat.{0})
local notation "Alg" => (inertSections (derivedArity R) : SSet)

/-- Change just the universe of the hom sets of a parameter category. -/
@[expose] def raiseIndex (C : Type 1) [Category.{0} C] :
    nerve C ⟶ nerve (ULiftHom.{1} C) where
  app _ := ↾fun x => x ⋙ ULiftHom.up
  naturality _ _ _ := rfl

/-- The standard polynomial resolution with raised indexing category. -/
@[expose] def resolved : ULiftHom.{1} (CommAlgCat.{0} R) ⥤
    CommMon (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ULiftHom.down ⋙ ambientResolution R

/-- The family of algebras in degree zero. -/
@[expose] def original : ULiftHom.{1} (CommAlgCat.{0} R) ⥤
    CommMon (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ULiftHom.down ⋙ discrete R

/-- The actual multiplication-preserving augmentation on the constant positive diagrams. -/
@[expose] def resolveToOriginal :
    resolved R ⋙ constant R ⟶ original R ⋙ constant R :=
  Functor.whiskerRight (Functor.whiskerLeft ULiftHom.down (ambientAugmentation R)) (constant R)

theorem resolve_quasi (s : ULiftHom.{1} (CommAlgCat.{0} R)) :
    QuasiIso ((ChainAlgebra.evaluation R).map ((resolveToOriginal R).app s)) := by
  change QuasiIso (((ambientAugmentation R).app (ULiftHom.down.obj s)).hom.hom)
  rw [ambientAugmentation_app, ← augmentation_app]
  exact augmentation_quasiIso _

theorem resolve_equiv :
    Equivalent Alg (positiveMap (resolved R)) (positiveMap (original R)) := by
  let : Quasicategory (TotalLoc.derivedAlgebras R).obj := inferInstanceAs (Quasicategory Alg)
  refine ⟨AlgebraRoof.Family.mapTransformation (OperatorRealization.algebras R)
    (resolveToOriginal R), AlgebraRoof.Family.mapTransformation_equivalence _ _ fun s => ?_⟩
  exact OperatorSingleton.inverts R _ (resolve_quasi R s)

end Masullo.Complete.EInfinity.OperatorConstant
