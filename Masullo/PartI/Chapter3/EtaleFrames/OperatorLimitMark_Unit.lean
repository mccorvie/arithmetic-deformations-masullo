module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Strings

/-!
# The map from the ordinary to the unbounded derived limit

Paper: Complete I.3.5.3.1, pp. 102–103. Use the canonical unit in the homotopy category, with its identification under the two presentations of the localization.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace Detection

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "L" => (lim : (J ⥤ M) ⥤ M)
local notation "F" => (lim : (J ⥤ N) ⥤ N)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "A" => CategoryTheory.Functor.obj (Functor.whiskeringRight J M N) U

local notation "Sep" => (complexOfFunctorsToFunctorToComplex :
  CochainComplex (J ⥤ M) ℤ ⥤ (J ⥤ CochainComplex M ℤ))


attribute [local instance] additive

namespace Marks
open Masullo.Complete.EInfinity.CechLimit
local notation "Ch" => CochainComplex (J ⥤ M) ℤ
local notation "X₀" => CategoryTheory.Functor.mapHomologicalComplex (A) Z
local notation "SmallTest" => (Sep) ⋙ totalFunctor R J ⋙ Q
local notation "LargeTest" => CategoryTheory.Functor.mapHomologicalComplex (A) Z ⋙ Q ⋙ coverDerivedLimit J R
local notation "Str" => (Sep) ⋙ totalFunctor R J ⋙ Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U)
local notation "Ord" => CategoryTheory.Functor.mapHomologicalComplex (L) Z


variable (R J)

/-- The ordinary limit maps to the unbounded derived one before changing localization. -/
@[expose] def unitNat :
    Restriction.ordinary R J ⋙ Restriction.localize R ⟶ Restriction.total R J where
  app := Restriction.unit R
  naturality _ _ f := (Restriction.unit_natural R f).symm

/-- The unit of the unbounded derived limit in the direct localization. -/
@[expose] def intoDerived : Restriction.ordinary R J ⋙ Q ⟶ Q ⋙ coverDerivedLimit J R :=
  Functor.whiskerLeft (Restriction.ordinary R J) (quotientCompQhIso (ModuleCat.{1} R)).inv ≫
    unitNat R J ≫ (Restriction.totalIso R J).hom

variable {R J}

theorem intoDerived_isIso (K : CochainComplex (J ⥤ ModuleCat.{1} R) ℤ)
    [K.IsKInjective] : IsIso ((intoDerived R J).app K) := by
  have h : IsIso ((unitNat R J).app K) := Restriction.unit_inv R K
  erw [intoDerived, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app]
  exact IsIso.comp_isIso' ((quotientCompQhIso (ModuleCat.{1} R)).app
    ((Restriction.ordinary R J).obj K)).isIso_inv
    (IsIso.comp_isIso' h ((Restriction.totalIso R J).app K).isIso_hom)

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
