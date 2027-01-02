module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_FibreSquare

/-!
# Reading the unary comparison in the derived category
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
/-- Reading the singleton localization at the K-flat source. -/
@[expose] def flatDerived (S : CommRingCat.{0}) (W : J ⥤ Flat S) :
    W ⋙ inc S ⋙ Q ≅ read (src S W) ⋙ lbl S :=
  Functor.isoWhiskerLeft (W ⋙ inc S) (CAlgEndpoint.singletonIso S (TotalLoc.endpoint S).2).symm ≪≫
    Functor.isoWhiskerRight (flatPresentation S W) (lbl S)

/-- Reading the same localization on the unreplaced target. -/
@[expose] def targetDerived (G : J ⥤ ChainAlgebra S) :
    G ⋙ ev S ⋙ Q ≅ read (dst S G) ⋙ lbl S :=
  Functor.isoWhiskerLeft (G ⋙ ev S) (CAlgEndpoint.singletonIso S (TotalLoc.endpoint S).2).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (target_read G)) (lbl S)

private theorem read_square {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P : C ⥤ D} (L : D ⥤ E) {Q₁ : C ⥤ E} (i : P ⋙ L ≅ Q₁)
    {x y : C} (f : x ⟶ y) {u v : D} {a : P.obj x ⟶ u} {b : P.obj y ⟶ v} {g : u ⟶ v}
    (h : a ≫ g = P.map f ≫ b) :
    (i.inv.app x ≫ L.map a) ≫ L.map g = Q₁.map f ≫ i.inv.app y ≫ L.map b := by
  rw [Category.assoc, ← L.map_comp, h, L.map_comp, ← Category.assoc, ← Category.assoc,
    i.inv.naturality f]
  rfl

/-- The derived value of the unary operation recovers the actual
cochain map on the K-flat replacement. -/
theorem SemilinearChains.derived_square (t : SemilinearChains φ F G) (j : J) :
    (flatDerived S (Z φ F)).hom.app j ≫ (lbl S).map ((Reads.value t.extended.family.onUnary).app j) =
      (Q).map (t.atReplacement j) ≫ (targetDerived G).hom.app j :=
  read_square (C := Ch S) (P := sAll S) (Q₁ := Q) (lbl S) (CAlgEndpoint.singletonIso S (TotalLoc.endpoint S).2)
    (t.atReplacement j) (a := (flatPresentation S (Z φ F)).hom.app j)
    (b := (eqToHom (target_read G)).app j) (g := (Reads.value t.extended.family.onUnary).app j)
    (t.fibre_square j)

end Masullo.Complete.EInfinity.AlgebraScalar
