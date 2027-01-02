module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Tests

/-!
# Detecting the original map of totalizations

Paper: Complete I.3.5.3.1, pp. 102–103. For nonnegative diagrams the
coherent totalization detects precisely what the derived limit detects in the larger
coefficient universe.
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

local notation "SmallTest" => (Sep) ⋙ totalFunctor R J ⋙ Q
local notation "LargeTest" => CategoryTheory.Functor.mapHomologicalComplex (A) Z ⋙ Q ⋙ coverDerivedLimit J R

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ} (φ : K ⟶ T)

theorem detect (h : K.IsStrictlyGE 0) (k : T.IsStrictlyGE 0) :
    QuasiIso ((totalFunctor R J).map ((Sep).map φ)) ↔ IsIso ((LargeTest).map φ) := by
  obtain ⟨X, Y, i, j, ψ, hx, hy, hi, hj, e⟩ := square φ h k
  exact (isIso_Q_map_iff_quasiIso _ _).symm.trans
    ((move_test (SmallTest) e (small_inv i hi) (small_inv j hj)).trans
      ((isIso_Q_map_iff_quasiIso _ _).trans
        ((detect_resolved ψ hx hy).trans
          (move_test (LargeTest) e (large_inv i hi) (large_inv j hj)).symm)))

end Detection

end Masullo.Complete.EInfinity.Holim
