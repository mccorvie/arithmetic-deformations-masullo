module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Resolved

/-!
# The comparison on an arbitrary nonnegative complex

Paper: Complete I.3.5.3.1, pp. 102–103. Both constructions invert the resolving map. This gives a specified marking on each object before considering any of its morphisms.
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

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ}

theorem inv_strings {f : K ⟶ T} (h : QuasiIso f) : IsIso ((Str).map f) := by
  have := small_inv f h
  exact inferInstanceAs (IsIso ((U).mapDerivedCategory.map ((SmallTest).map f)))

/-- Pull the isomorphism back from the chosen resolution, with its two specified arrows. -/
def Model.comparison (m : Model K) : (Str).obj K ≅ (LargeTest).obj K := by
  have := inv_strings m.iso
  have := large_inv m.unit m.iso
  exact asIso ((Str).map m.unit) ≪≫ onResolved m.resolved ≪≫
    (asIso ((LargeTest).map m.unit)).symm

theorem Model.comparison_unit (m : Model K) :
    m.comparison.hom ≫ (LargeTest).map m.unit = (Str).map m.unit ≫
      (onResolved m.resolved).hom := by
  have := large_inv m.unit m.iso
  rw [comparison, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    asIso_inv, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
