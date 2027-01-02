module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Detection

/-!
# Derived-limit test on ordinary diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the test to strict diagrams
of complexes. The arrow is the original one before any replacement or change of universe.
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

/-- The derived limit of the collected diagram in the universe of the q-site. -/
@[expose] def test (J : Type) [SmallCategory J] (R : Type) [CommRing R] :
    (J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤ DerivedCategory (ModuleCat.{1} R) :=
  (Functor.whiskeringRight _ _ _).obj
      ((ModuleCat.uliftFunctor.{1,0} R).mapHomologicalComplex (.up ℤ)) ⋙
    collectQ ⋙ Q ⋙ coverDerivedLimit J R

theorem bound (X : J ⥤ CochainComplex M ℤ) (h : ∀ i, (X.obj i).IsStrictlyGE 0) :
    (collectQ.obj X).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    (Functor.isZero_iff _).mpr fun i => (CochainComplex.isStrictlyGE_iff _ _).mp (h i) n hn

theorem test_iff {X Y : J ⥤ CochainComplex M ℤ} (u : X ⟶ Y)
    (h : ∀ i, (X.obj i).IsStrictlyGE 0) (k : ∀ i, (Y.obj i).IsStrictlyGE 0) :
    QuasiIso (System.limMap (System.homOfNatTrans u)) ↔ IsIso ((test J R).map u) :=
  (CechLimit.strict_iff (R := CommRingCat.of R) u).symm.trans
    (detect (collectQ.map u) (bound X h) (bound Y k))

end Detection

end Masullo.Complete.EInfinity.Holim
