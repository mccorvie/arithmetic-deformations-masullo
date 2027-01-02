module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryFibre

/-!
# Natural presentation of the localized K-flat input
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
/-- The same singleton localization with the replacement explicit. -/
theorem replacement_read (S : CommRingCat.{0}) :
    sAll S = Repl S ⋙ sFlat S :=
  diagram_pre (Repl S) (onSingleton S)

theorem target_read (G : J ⥤ ChainAlgebra S) :
    G ⋙ ev S ⋙ sAll S = read (dst S G) := by
  rw [read_pre, read_lower]

variable (S) (W : J ⥤ Flat S)

/-- The augmentation at the K-flat input is an isomorphism after
localization, naturally in a whole family. -/
@[expose] def flatPresentation :
    W ⋙ inc S ⋙ sAll S ≅ read (src S W) :=
  let c := Functor.whiskerRight (flatCounit S) (sFlat S)
  have _hc (x : Flat S) : IsIso (c.app x) := fibre_counit_iso (S := S) x
  have := NatIso.isIso_of_isIso_app c
  Functor.isoWhiskerLeft W
      (eqToIso (congrArg (fun p => inc S ⋙ p) (replacement_read S)) ≪≫ asIso c) ≪≫
    (eqToIso (read_lower W (onSingleton S))).symm

theorem flatPresentation_app (i : J) :
    Arrow.mk ((flatPresentation S W).hom.app i) =
      Arrow.mk ((sFlat S).map ((flatCounit S).app (W.obj i))) := by
  erw [flatPresentation, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    Iso.symm_hom, eqToIso.inv, eqToHom_app, Arrow.arrow_mk_comp_eqToHom,
    Arrow.arrow_mk_eqToHom_comp]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar
