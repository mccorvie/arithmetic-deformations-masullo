module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ExtendedSquare

/-!
# Restriction of the two reading steps to a family of algebras
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher Holim.OrdinalResolution
open scoped Simplicial CategoryTheory.Prod

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk (pt(f))
variable {K X Y Z : SSet.{1}}

open OperatorLabels OperatorLevels OperatorTuples OperatorDescent OperatorSingleton
open CAlgEndpoint Arity
attribute [local instance] CochainComplex.symmetricCategory modAdditive
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]
variable {φ : R →+* S} {F : J ⥤ ChainAlgebra R} {G : J ⥤ ChainAlgebra S}

local notation "pr" => Union.withParam OperatorLabels.arity J
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "s₁" C:max => nerveMap (fixed C (singles one))
local notation "inOne" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))
local notation "U" T:max => TotalLoc.underlying T

open Series

local notation "choices₁" W:max => nerveMap (W ⋙ choices _ one)
local notation "ev" T:max => ChainAlgebra.evaluation T
local notation "res" T:max => goodSource (OperatorTuples.flat T) (weak T)
local notation "proj" T:max => Series.projection (OperatorTuples.flat T) (weak T)

local notation "Repl" T:max => flatReplacement T
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "row" T:max W:max => (W ⋙ ev T ⋙ Repl T)

local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "Ext" t:max => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars t : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1)) (ComplexShape.up ℤ)
local notation "Tuple" T:max => diagonal (Ch T) one ⋙ ι (Ch T) one
local notation "DAll" T:max => OperatorSingleton.read (localizeAll T)
local notation "DFlat" T:max => OperatorSingleton.read (localizeFlat T)
local notation "at₀" x:max => nerveEquiv.symm x

open DiscreteResolution
local notation "One" T:max => (fiber (derivedArity T) (FinPointed.vertex one) : SSet)
local notation "j₁" T:max => mapHomotopyCategory (inOne T)
local notation "sFlat" T:max => CAlgEndpoint.diagram (onSingleton T)
local notation "sAll" T:max => CAlgEndpoint.diagram (CAlgEndpoint.toSingleton T)
open AlgebraRoof.Family
attribute [local instance] HasDerivedCategory.standard
local notation "lbl" T:max => CategoryTheory.Equivalence.functor (singletonEquivalence T (And.right (TotalLoc.endpoint T)))
local notation "inc" T:max => ObjectProperty.ι (flatCochains T)
local notation "dst" T:max W:max => nerveMap W ≫ lower (ev T) ≫ CAlgEndpoint.toSingleton T
local notation "src" T:max W:max => lower W ≫ onSingleton T
local notation "Z" t:max W:max => row R W ⋙ flat t
local notation "Q" => DerivedCategory.Q
/-- The normalization convention for the two explicitly chosen edges.
It is phrased before pulling back along any parameter category. -/
@[expose] def StepsFormula (S : CommRingCat.{0}) : Prop :=
  (Explicit.readSteps S).hom =
    Reads.value (homMk (Explicit.resolve S).choose) ≫ Reads.value (homMk (Explicit.realize S).choose)

theorem targetSteps_value (h : StepsFormula S) (G : J ⥤ ChainAlgebra S) (j : J) :
    Arrow.mk ((Reads.value (targetSteps G)).app j) =
      Arrow.mk ((Explicit.readSteps S).hom.app (G.obj j)) := by
  have := TotalLoc.quasicategory_singleton S
  unfold StepsFormula at h
  erw [targetSteps, Reads.value_comp (resolveMap G) (labelMap G)]
  rw [h, NatTrans.comp_app, NatTrans.comp_app]
  exact Reads.trans (((Reads.value_app (resolveMap G) j).symm).trans
    (Reads.pre G j (Reads.value_app (homMk (Explicit.resolve S).choose) (G.obj j))))
    (((Reads.value_app (labelMap G) j).symm).trans
      (Reads.pre G j (Reads.value_app (homMk (Explicit.realize S).choose) (G.obj j))))

private theorem app_cast {K : Type*} [Category* K] {A B C D : J ⥤ K}
    (u : A = B) (i : B ≅ C) (v : C = D) (j : J) :
    Arrow.mk (i.hom.app j) = Arrow.mk (((eqToIso u.symm).symm ≪≫ i ≪≫ eqToIso v).hom.app j) := by
  subst A D
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- The canonical presentation of the target in its fibre. -/
theorem targetSteps_readFibre (h : StepsFormula S) (G : J ⥤ ChainAlgebra S) (j : J) :
    Arrow.mk ((Reads.value (targetSteps G)).app j) =
      Arrow.mk ((Explicit.readFibre S).hom.app (G.obj j)) := by
  refine (targetSteps_value h G j).trans ?_
  exact app_cast (read_lower (ev S) (CAlgEndpoint.toSingleton S)).symm
    (Explicit.readSteps S) (read_post (OperatorRealization.algebras S) (U S)) (G.obj j)


end Masullo.Complete.EInfinity.AlgebraScalar
