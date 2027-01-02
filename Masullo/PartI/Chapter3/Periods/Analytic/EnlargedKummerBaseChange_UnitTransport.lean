module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SingleTranspose

/-!
# The completion unit is natural for derived direct image

Paper: Complete I.3.5.3.1, p. 102. Transpose the exact inverse image square and pass to unbounded complexes.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {M N P D : Type 2} [Category.{1} M] [Category.{1} N]
  [Category.{1} P] [Category.{1} D] [Abelian M] [Abelian N] [Abelian P] [Abelian D]

local notation "cc" => ComplexShape.up ℤ
local notation "z" X:max => inDegreeZero X
local notation "mc" F:max => CategoryTheory.Functor.mapCochainComplexPlus F
local notation "s" X:max => CochainComplex.singleFunctor X 0
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F cc 0
local notation "Δ₀" A:max => (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)
local notation "t" A:max => (ℕᵒᵖ ⥤ A)

open DerivedCategory.Plus
local notation "q" X:max => HomotopyCategory.Plus.quotient X
local notation "θ" X:max => DerivedCategory.Plus.quotientCompQhIso X
local notation "η" F:max => CategoryTheory.Functor.rightDerivedFunctorPlusUnit F
local notation "ηh" F:max => CategoryTheory.Functor.rightDerivedFunctorPlusUnith F
local notation "δ" F:max => CategoryTheory.Functor.mapDerivedCategoryPlus F
local notation "r" F:max => CategoryTheory.Functor.rightDerivedFunctorPlus F
local notation "fac" F:max => CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh F
local notation "hp" F:max => CategoryTheory.Functor.mapHomotopyCategoryPlus F

open Stacks.DerivedFunctor
variable [IsGrothendieckAbelian.{1} M] [IsGrothendieckAbelian.{1} N]

attribute [local instance] IsGrothendieckAbelian.enoughInjectives

local notation "tR" F:max => totalRightDerived F
local notation "compι" F:max => rightDerivedFunctorPlusCompιIso F
local notation "σ" D:max => DerivedCategory.singleFunctorIsoCompQ D 0
local notation "Q₀" => DerivedCategory.Q

variable (L : M ⥤ N) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (U : N ⥤ M) [U.Additive] (adj : L ⊣ U)
  {X : M} {Y : N} (a : X ⟶ U.obj Y)

local notation "adj₀" => exactLeftAdjunctionModel L U adj
local notation "b" => Equiv.symm (Adjunction.homEquiv adj X Y) a

variable [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
  [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)] (p : ℕ)

/-- The canonical arrow into the unbounded model of completion. -/
@[expose] def unitModel (X : M) :
    (DerivedCategory.singleFunctor M 0).obj X ⟶ koszulCompletion p X :=
  (σ M).hom.app X ≫ ι.map (plusUnit p X)

theorem unit_pull :
    L.mapDerivedCategory.map (ι.map (plusUnit p X)) ≫ koszulCompletionChange L p (b) =
      ι.map (plusFactor L ((z M).obj X) ≫ Q.map (zeroChange L (b))) ≫ ι.map (plusUnit p Y) := by
  have h := congrArg (fun f => ι.map f) (plusChange_unit L p (b))
  rw [ι.map_comp, ← Category.assoc (plusFactor L _), ι.map_comp] at h
  rw [koszul_change_plus]
  exact h

theorem unit_push :
    singlePush U (X := X) (Y := Y) a ≫ (tR U).map (unitModel p Y) =
      unitModel p X ≫ (adj₀).homEquiv _ _
        (koszulCompletionChange L p (b)) := by
  unfold unitModel
  erw [(tR U).map_comp, ← Category.assoc, singlePush_transpose L U adj, Category.assoc,
    Category.assoc ((σ M).hom.app X) (ι.map (plusUnit p X)),
    ← (adj₀).homEquiv_naturality_right, ← (adj₀).homEquiv_naturality_left (ι.map (plusUnit p X)),
    unit_pull L U adj a p]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
