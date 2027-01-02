module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Chains

/-!
# The chain adjoint preserves every external multiplication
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

open InjectionBar

namespace SemilinearChains

variable {φ : R →+* S} {F : J ⥤ ChainAlgebra R} {G : J ⥤ ChainAlgebra S}
variable (u : SemilinearChains φ F G)

/-- On a coefficient we can use the original semilinear map without tensors. -/
@[expose] def act (j : J) {I : FintypeCat.{0}} (x : Coeff (F.obj j) I) :
    Coeff (G.obj j) I := ⟨x.deg, (u.app j I).f x.deg x.val⟩

theorem linear_coeff (j : J) {I : FintypeCat.{0}} (x : Coeff (F.obj j) I) :
    (pure φ x.elem).map (u.linear j I) = (u.act j x).elem :=
  u.linear_elem j I x.elem

theorem linear_one (j : J) :
    Functor.LaxMonoidal.ε (extC φ) ≫ (extC φ).map (unitChain (F.obj j)) ≫
      u.linear j Label.zero.val = unitChain (G.obj j) := by
  apply (Element.Generates.unit S).ext
  intro _
  erw [Element.map_comp, pure_one, Element.map_comp, pure_map, unitChain_one, unitChain_one,
    u.linear_coeff]
  exact congrArg (Element.mk 0) (u.unit j)

theorem linear_pair (j : J) (I K : FintypeCat.{0}) :
    Functor.LaxMonoidal.μ (extC φ) ((F.obj j).level I) ((F.obj j).level K) ≫
      (extC φ).map (mulChain (F.obj j) I K) ≫ u.linear j (FintypeCat.of (Sum I K)) =
    (u.linear j I ⊗ₘ u.linear j K) ≫ mulChain (G.obj j) I K := by
  have h (L : FintypeCat.{0}) := pure_generates φ (generate (F.obj j) L)
  apply ((h I).pair (h K)).ext
  rintro ⟨x,y⟩
  dsimp only
  rw [Element.map_comp, pure_pair, Element.map_comp, pure_map, mulChain_pair, u.linear_coeff,
    Element.map_comp, Element.tensor, u.linear_coeff, u.linear_coeff, mulChain_pair]
  exact congrArg (Element.mk (x.deg + y.deg)) (u.mul j I K _ _ x.val y.val)

instance instComparisonMonoidal (j : J) : NatTrans.IsMonoidal (u.comparison j) where
  unit := u.linear_one j
  tensor I K := u.linear_pair j I.val K.val

/-- Ordinary base change of a semilinear natural family on chain algebras. -/
@[expose] def extended : ExtendedLevels φ F G where
  app := u.comparison
  monoidal _ := inferInstance
  param f I := u.linear_natural _ _ (u.param f I.val)

end SemilinearChains

end Masullo.Complete.EInfinity.AlgebraScalar
