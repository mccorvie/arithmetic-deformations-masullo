module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Change

/-!
# A natural pair of maps from the ordinary limit

Paper: Complete I.3.5.3.1, pp. 102–103. The ordinary limit in each degree carries the two natural arrows. On injective resolutions they are isomorphisms. The first compares with the complex of strings and the second with the unbounded derived limit.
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

local notation "Origin" => (Ord) ⋙ Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U)

variable (R J)

/-- The ordinary limit to the localization of the complex of strings. -/
@[expose] def toStrings : (Origin) ⟶ (Str) :=
  Functor.whiskerRight (strings R J) (Q ⋙ (U).mapDerivedCategory)

/-- The ordinary limit to the derived limit in the larger universe. -/
@[expose] def toDerived : (Origin) ⟶ (LargeTest) :=
  Functor.whiskerLeft (Ord) (U).mapDerivedCategoryFactors.hom ≫
    Functor.whiskerRight (change (R := R) (J := J)).hom Q ≫
      Functor.whiskerLeft (X₀) (intoDerived R J)

variable {R J}
variable {K : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ}

theorem strings_iso (h : Resolved K) : IsIso ((toStrings R J).app K) := by
  have := strings_quasi K h
  exact inferInstanceAs (IsIso ((U).mapDerivedCategory.map (Q.map ((strings R J).app K))))

theorem derived_iso (h : Resolved K) : IsIso ((toDerived R J).app K) := by
  have := raised_injective K h
  have := intoDerived_isIso ((X₀).obj K)
  erw [toDerived, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  exact IsIso.comp_isIso' ((U).mapDerivedCategoryFactors.app ((Ord).obj K)).isIso_hom
    (IsIso.comp_isIso' (Q.mapIso ((change (R := R) (J := J)).app K)).isIso_hom
      (intoDerived_isIso ((X₀).obj K)))

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
