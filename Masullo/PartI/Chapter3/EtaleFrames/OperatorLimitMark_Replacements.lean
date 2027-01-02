module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Application
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Invert

/-!
# Monic resolutions of a nonnegative diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Choose a resolution for every object independently. The monomorphism in each degree makes a strictly commuting lift possible for every map, even over a large category of parameters.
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

/-- A nonnegative injective replacement with a monic unit in each degree. -/
structure Model (K : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ) where
  value : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ
  unit : K ⟶ value
  iso : QuasiIso unit
  mono : ∀ n, Mono (unit.f n)
  resolved : Resolved value

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ}

theorem has_model (h : K.IsStrictlyGE 0) : Nonempty (Model K) := by
  obtain ⟨E, he, hs⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 K
  exact ⟨⟨E.cocomplex, E.ι, E.quasiIso, he h, hs, E.injective⟩⟩

theorem Model.extend (m : Model K) (n : Model T) (f : K ⟶ T) :
    ∃ g : m.value ⟶ n.value, m.unit ≫ g = f ≫ n.unit := by
  have := m.iso
  have := m.mono
  have := n.resolved.1
  have := n.resolved.2
  have := CochainComplex.isKInjective_of_injective n.value 0
  exact (CochainComplex.IsKInjective.exists_factorization_of_quasiIso m.unit
    (f ≫ n.unit)).2

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
