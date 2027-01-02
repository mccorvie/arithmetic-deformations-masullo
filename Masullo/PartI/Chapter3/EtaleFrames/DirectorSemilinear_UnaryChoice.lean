module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingResolution
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Discrete

/-!
# Two comparisons for a singleton tuple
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

/-- The usual single-entry tuple with its K-flatness certificate. -/
@[expose] def unaryTuple (S : CommRingCat.{0}) : Flat S ⥤ (OperatorTuples.flat S).FullSubcategory :=
  (OperatorTuples.flat S).lift ((flatCochains S).ι ⋙ Tuple S) (fun x _ => x.property)

/-- Operator localization of a unary tuple of K-flat complexes. -/
@[expose] def unaryFlat (S : CommRingCat.{0}) : Flat S ⥤ (derivedOp S).HomotopyCategory :=
  unaryTuple S ⋙ DFlat S

/-- The unary resolution of a complex, without an algebra structure. -/
@[expose] def unaryChoice (x : Ch S) : Choice (OperatorTuples.flat S) (weak S) :=
  ⟨(Tuple S).obj ((Repl S).obj x).obj, (Tuple S).obj x,
    (Tuple S).map ((flatAugmentation S).app x), fun _ => ((Repl S).obj x).property,
    IsWeak.tuple _ (fun _ => flatAugmentation_quasiIso S x)⟩

/-- The comparison at the functorial resolution. -/
@[expose] def unaryResolution (x : Ch S) :
    (unaryFlat S).obj ((Repl S).obj x) ⟶ (unaryAll S).obj x :=
  (tupleComparison S).app (unaryChoice (S := S) x)

/-- The comparison at the identity resolution. -/
@[expose] def unaryTrivial (x : Flat S) :
    (unaryFlat S).obj x ⟶ (unaryAll S).obj x.obj :=
  (tupleComparison S).app ((trivialResolution S).obj ((unaryTuple S).obj x))

theorem unaryResolution_natural {x y : Ch S} (f : x ⟶ y) :
    (unaryFlat S).map ((Repl S).map f) ≫ unaryResolution (S := S) y =
      unaryResolution (S := S) x ≫ (unaryAll S).map f := by
  let a : unaryChoice (S := S) x ⟶ unaryChoice (S := S) y :=
    ⟨(Tuple S).map ((Repl S).map f).hom, (Tuple S).map f, by
      change (Tuple S).map _ ≫ (Tuple S).map _ = (Tuple S).map _ ≫ (Tuple S).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (Tuple S).map ((flatAugmentation S).naturality f)⟩
  exact (tupleComparison S).naturality a

theorem unaryResolution_counit (x : Flat S) :
    (unaryFlat S).map ((flatCounit S).app x) ≫ unaryTrivial (S := S) x =
      unaryResolution (S := S) x.obj := by
  let c := unaryChoice (S := S) x.obj
  let d := (trivialResolution S).obj ((unaryTuple S).obj x)
  let a : c ⟶ d := ⟨c.arrow, 𝟙 _, by
    change c.arrow ≫ 𝟙 _ = c.arrow ≫ 𝟙 _
    rfl⟩
  have e := (tupleComparison S).naturality a
  change _ = (tupleComparison S).app c ≫ (DAll S).map (𝟙 _) at e
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at e
  exact e

end Masullo.Complete.EInfinity.AlgebraScalar
