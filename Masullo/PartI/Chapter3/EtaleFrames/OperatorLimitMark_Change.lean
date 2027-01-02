module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Unit

/-!
# Raising the coefficients of the comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Taking the ordinary limit in complexes commutes with enlarging the coefficient universe. Use this natural isomorphism before passing to the derived limit.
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

/-- The natural change of coefficient universe on ordinary limits. -/
@[expose] def change :
    (Ord) ⋙ (U).mapHomologicalComplex Z ≅ (X₀) ⋙ Restriction.ordinary R J :=
  NatIso.ofComponents (fun K => enlargement K) (fun f => change_natural f)

theorem raised_injective (K : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ) (h : Resolved K) :
    CochainComplex.IsKInjective ((X₀).obj K) := by
  have := Detection.injective (R := R) (J := J)
  have : CochainComplex.IsStrictlyGE ((X₀).obj K) 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
      (A).map_isZero ((CochainComplex.isStrictlyGE_iff _ _).mp h.1 n hn)
  have : ∀ n, Injective (((X₀).obj K).X n) := fun n =>
    (A).injective_obj_of_injective (h.2 n)
  exact CochainComplex.isKInjective_of_injective _ 0

end Marks

end Detection

end Masullo.Complete.EInfinity.Holim
