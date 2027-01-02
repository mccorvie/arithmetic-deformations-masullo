module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_LabelExtension
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ArrowTransports

/-!
# Scalar extension on the singleton in the total category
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

variable (φ F)

theorem extended_underlying :
    (nerveMap F ≫ underlying R) ≫ modules φ = (paramAlgebra F ≫ extend φ) ≫ U S := by
  rw [Category.assoc (paramAlgebra F), extend_underlying]
  rfl

/-- The specific comparison from the extended ordinary singleton to the
underlying diagram of the extended algebra. -/
@[expose] def labelExtended :
    H((nerveMap F ≫ localized R one) ≫ modules φ) ⟶ H((paramAlgebra F ≫ extend φ) ≫ U S) :=
  postArrow (modules φ) (labelMap F) ≫
    eqToHom (congrArg (fun x => H(x)) (extended_underlying φ F))

theorem labelExtended_project :
    Matches (postArrow (inOne S) (labelExtended φ F))
      (preArrow (s₁ J) (homMk (paramExtended F φ).val)) := by
  exact ((Matches.after (f := postArrow (modules φ) (labelMap F))
    (extended_underlying φ F)).push (inOne S)).trans (labelMap_extend φ F)

variable {φ F}

namespace SemilinearFamily

variable (u : SemilinearFamily φ F G)

/-- The projected algebra map, with its source label comparison, has
the same image as the derived-to-ordinary comparison followed by the
original transformation and the target labels. -/
theorem projected_square :
    Matches
      (postArrow (inOne S) (labelExtended φ F ≫ postArrow (U S) (homMk u.algebra)))
      (preArrow (s₁ J) (preArrow (nerveMap (paramFamily F)) (homMk (ordinaryComparison φ).val)) ≫
        preArrow (s₁ J) (homMk u.ordinary.val) ≫ preArrow (s₁ J) (homMk (paramEdge G).val)) := by
  have := (TotalLoc.derivedAlgebras S).property
  rw [postArrow_comp, post_post]
  exact ((labelExtended_project φ F).comp u.read_at_one).trans (Matches.of_eq u.singleton_square)

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
