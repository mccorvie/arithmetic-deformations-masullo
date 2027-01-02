module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Replacements

/-!
# The ordinary limit maps to the complex of strings

Paper: Complete I.3.5.3.1, pp. 102–103. Pass from strict compatible sections to the totalization. Both the augmentation and the comparison with the termwise replacements are natural chain maps.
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

variable (R J) in
/-- From ordinary limits in each degree to the functorial complex of strings. -/
@[expose] def strings :
    (Ord) ⟶ (Sep) ⋙ totalFunctor R J where
  app K := RowLimit.coneMap K.asFunctor (diagramCone K) ≫
    System.limMap (System.toReplacement K.asFunctor)
  naturality K T f := by
    erw [← Category.assoc, diagramCone_square f, Category.assoc,
      System.limMap_toReplacement_natural ((Sep).map f), ← Category.assoc]

theorem strings_quasi (K : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ) (h : Resolved K) :
    QuasiIso ((strings R J).app K) := by
  have := diagramCone_quasi K h.2 0 h.1
  have := System.quasiIso_limMap_toReplacement K.asFunctor
  exact inferInstanceAs (QuasiIso (RowLimit.coneMap K.asFunctor (diagramCone K) ≫
    System.limMap (System.toReplacement K.asFunctor)))

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
