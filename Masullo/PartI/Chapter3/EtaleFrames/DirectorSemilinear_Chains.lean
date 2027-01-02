module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Levels
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Elements
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Unit

/-!
# Semilinear maps between positive chain algebras
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet HomotopyCategory
open OperatorLevels
open Masullo.ADII.Higher OperatorDescent OperatorLabels OperatorTuples
open scoped Simplicial CategoryTheory.Prod

attribute [local instance] CochainComplex.symmetricCategory modAdditive
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]

local notation "extC" t:max => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars t : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1)) (ComplexShape.up ℤ)

local notation "resC" t:max => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars t : (ModuleCat S : Type 1) ⥤ (ModuleCat R : Type 1)) (ComplexShape.up ℤ)
local notation "adjC" t:max => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj t : (ModuleCat.extendScalars t :
    (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1)) ⊣ ModuleCat.restrictScalars t)
  (ComplexShape.up ℤ)

open InjectionBar

variable (φ : R →+* S) (F : J ⥤ ChainAlgebra R) (G : J ⥤ ChainAlgebra S)

/-- Chain maps over a change of scalars. The structure requires only maps before
extension, both ordinary naturalities, and the two elementwise multiplicative laws. -/
structure SemilinearChains where
  app : ∀ j I, (F.obj j).level I ⟶ (resC φ).obj ((G.obj j).level I)
  natural : ∀ j {I K : FintypeCat.{0}} (a : I ↪ K),
    (F.obj j).rename a ≫ app j K = app j I ≫ (resC φ).map ((G.obj j).rename a)
  unit : ∀ j, (app j (FintypeCat.of (Fin 0))).f 0 (F.obj j).unit = (G.obj j).unit
  mul : ∀ j (I K : FintypeCat.{0}) (p q : ℤ)
    (x : ((F.obj j).level I).X p) (y : ((F.obj j).level K).X q),
    (app j (FintypeCat.of (Sum I K))).f (p+q) ((F.obj j).mul I K p q x y) =
      (G.obj j).mul I K p q ((app j I).f p x) ((app j K).f q y)
  param : ∀ {i j} (f : i ⟶ j) (I : FintypeCat.{0}),
    (F.map f).app I ≫ app j I = app i I ≫ (resC φ).map ((G.map f).app I)

namespace SemilinearChains

variable {φ : R →+* S} {F : J ⥤ ChainAlgebra R} {G : J ⥤ ChainAlgebra S}
variable (u : SemilinearChains φ F G)

/-- The ordinary linear extension on a single label in a single parameter. -/
@[expose] def linear (j : J) (I : FintypeCat.{0}) :
    (extC φ).obj ((F.obj j).level I) ⟶ (G.obj j).level I :=
  ((adjC φ).homEquiv _ _).symm (u.app j I)

theorem linear_adjoint (j : J) (I : FintypeCat.{0}) :
    (adjC φ).homEquiv _ _ (u.linear j I) = u.app j I :=
  Equiv.apply_symm_apply _ _

theorem linear_elem (j : J) (I : FintypeCat.{0}) (x : Element ((F.obj j).level I)) :
    (pure φ x).map (u.linear j I) =
      Element.mk (R := S) (X := (G.obj j).level I) x.deg ((u.app j I).f x.deg x.val) := by
  rw [← u.linear_adjoint j I]
  rfl

theorem linear_natural {i j : J} {I K : FintypeCat.{0}}
    (a : (F.obj i).level I ⟶ (F.obj j).level K) (b : (G.obj i).level I ⟶ (G.obj j).level K)
    (h : a ≫ u.app j K = u.app i I ≫ (resC φ).map b) :
    (extC φ).map a ≫ u.linear j K = u.linear i I ≫ b :=
  ((adjC φ).homEquiv_naturality_left_symm a _).symm.trans
    ((congrArg ((adjC φ).homEquiv _ _).symm h).trans
      ((adjC φ).homEquiv_naturality_right_symm _ b))

/-- The associated natural transformation on the injection category. -/
@[expose] def comparison (j : J) : levels (F.obj j) ⋙ extC φ ⟶ levels (G.obj j) where
  app I := u.linear j I.val
  naturality _ _ a := u.linear_natural _ _ (u.natural j (Label.emb a))

end SemilinearChains

end Masullo.Complete.EInfinity.AlgebraScalar
