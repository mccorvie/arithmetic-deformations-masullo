module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Independence

/-!
# Naturality of the limit identification

Paper: Complete I.3.5.3.1, pp. 102–103. A simultaneous choice of the limit comparison on any family of nonnegative systems. Its components are independent of the injective resolutions and the parameter category can live in a larger universe.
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

/-- Compare the total complex of strings with the derived limit of the collected system. -/
@[expose] def component (X : J ⥤ CochainComplex M ℤ) (h : ∀ i, (X.obj i).IsStrictlyGE 0) :
    ((totalFunctor R J ⋙ Q ⋙ (U).mapDerivedCategory).obj X) ≅ (test J R).obj X :=
  (Classical.choice (has_model (bound X h))).comparison

theorem component_natural {X Y : J ⥤ CochainComplex M ℤ} (u : X ⟶ Y)
    (h : ∀ i, (X.obj i).IsStrictlyGE 0) (k : ∀ i, (Y.obj i).IsStrictlyGE 0) :
    (totalFunctor R J ⋙ Q ⋙ (U).mapDerivedCategory).map u ≫ (component Y k).hom =
      (component X h).hom ≫ (test J R).map u :=
  Model.natural (Classical.choice (has_model (bound X h)))
    (Classical.choice (has_model (bound Y k))) (collectQ.map u)

/-- A natural isomorphism over all parameters, with the maps specified on either side. -/
@[expose] def comparison {C : Type*} [Category* C] (D : C ⥤ J ⥤ CochainComplex M ℤ)
    (h : ∀ c i, ((D.obj c).obj i).IsStrictlyGE 0) :
    D ⋙ totalFunctor R J ⋙ Q ⋙ (U).mapDerivedCategory ≅ D ⋙ test J R :=
  NatIso.ofComponents (fun c => component (D.obj c) (h c)) fun {_ _} f =>
    component_natural (D.map f) _ _

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
