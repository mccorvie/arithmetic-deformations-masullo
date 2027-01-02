module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_LabelExtension

/-!
# The specified comparison on K-flat complexes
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

local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)

/-- Fix the inclusion of singleton operators as an equality of simplicial maps. -/
theorem include_nerve (T : Type) [CommRing T] (W : J ⥤ Flat T) :
    lower W ≫ includeSingleton T = nerveMap (W ⋙ diagonal (Flat T) one ⋙ ι (Flat T) one) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h : nerveMap (diagonal (Flat T) one) ≫ (nerveFiberIso (Flat T) one).hom =
      (nerveFiberOneIso (Flat T)).inv := by
    rw [← cancel_mono (nerveFiberOneIso (Flat T)).hom, Iso.inv_hom_id, nerveFiberOneIso_hom,
      Category.assoc, nerveFiberIso_hom_eval]
    rfl
  rw [NatTrans.comp_app_apply, includeSingleton, ← h]
  exact nerveFiberIso_hom_app_coe (Flat T) one n ((x ⋙ W) ⋙ diagonal (Flat T) one)

/-- Use the very equivalence supplied by operator descent on the complexes
of K-flat modules. The image equation will remain available on the fibre. -/
theorem module_edge {T V : Type} [CommRing T] [CommRing V] (f : T →+* V) :
    ∃ e : Edge pt(onSingleton T ≫ modules f) pt(nerveMap (flat f) ≫ onSingleton V),
      e.IsEquivalence ∧
        ((ihom (nerve (Flat T))).map (inOne V)).app _ e.edge =
          ((MonoidalClosed.pre (includeSingleton T)).app (derivedOp V)).app _
            (descent f).comparison.edge := by
  apply Explicit.restrict_witness
  have h : Explicit.Witness (derivedArity V) (localizeOp T ≫ (descent f).map)
      (input f) (descent f).comparison.edge :=
    ⟨(descent f).comparison, rfl, (descent f).equiv, (descent f).vertical⟩
  have b : includeSingleton T ≫ input f =
      (nerveMap (flat f) ≫ onSingleton V) ≫ inOne V := by
    unfold AlgebraScalar.input
    rw [← Category.assoc, include_operators, Category.assoc, includeSingleton_localize,
      Category.assoc]
  have a : includeSingleton T ≫ localizeOp T ≫ (descent f).map =
      (onSingleton T ≫ modules f) ≫ inOne V := by
    rw [← Category.assoc, includeSingleton_localize, Category.assoc, Category.assoc,
      modules, fiber.map_ι]
  rw [← a, ← b]
  exact h.pre (includeSingleton T)

end Masullo.Complete.EInfinity.AlgebraScalar
