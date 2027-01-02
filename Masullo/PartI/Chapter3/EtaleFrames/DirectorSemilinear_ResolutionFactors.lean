module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ResolvedSquare
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ArrowFactors

/-!
# Resolving the projected square before reading modules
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

/-- Arity one of the realized algebra over the original ring. -/
@[expose] def sourceSteps (φ : R →+* S) (F : J ⥤ ChainAlgebra R) :
    H((nerveMap F ≫ lower (ev R) ≫ toSingleton R) ≫ modules φ) ⟶
      H((paramAlgebra F ≫ extend φ) ≫ U S) :=
  postArrow (modules φ) (resolveMap F) ≫ labelExtended φ F

/-- The target resolution and label comparison in the singleton fibre. -/
@[expose] def targetSteps (G : J ⥤ ChainAlgebra S) :
    H(nerveMap G ≫ lower (ev S) ≫ toSingleton S) ⟶ H(paramAlgebra G ≫ U S) :=
  resolveMap G ≫ labelMap G

namespace SemilinearFamily

variable (u : SemilinearFamily φ F G)

/-- The first two factors of the projected morphism form exactly the
scalar comparison pulled back to the singleton resolutions. -/
theorem resolution_factors :
    ∃ m : H(choices₁ F ≫ nerveMap (proj R) ≫ nerveMap (ordinaryOperators φ) ≫ localizeAll S) ⟶
        H((paramAlgebra G ≫ U S) ≫ inOne S),
      Matches (postArrow (inOne S) (sourceSteps φ F ≫ postArrow (U S) (homMk u.algebra)))
          (preArrow (choices₁ F)
            (homMk (startEdge φ).val ≫ preArrow (nerveMap (proj R))
              (homMk (ordinaryComparison φ).val)) ≫ m) ∧
        Matches m (preArrow (s₁ J) (homMk u.ordinary.val) ≫
          preArrow (s₁ J) (homMk (paramEdge G).val)) := by
  rw [sourceSteps, Category.assoc (postArrow (modules φ) (resolveMap F)),
    postArrow_comp, preArrow_comp]
  exact Matches.split_left (resolveMap_extend F φ) u.projected_square (comparison_at_labels φ F)

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
