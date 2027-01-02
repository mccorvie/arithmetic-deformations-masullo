module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Unit

/-!
# The criterion on all resolved arrows

Paper: Complete I.3.5.3.1, pp. 102–103. After lifting coefficients to the universe
of the q-site, the derived limit tests the original map of total cochains.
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

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ} (φ : K ⟶ T)

/-- Lift a bounded below diagram of complexes without changing coefficients. -/
def bounded (E : CochainComplex (J ⥤ M) ℤ) (h : Resolved E) :
    CochainComplex.Plus (J ⥤ N) :=
  ⟨((A).mapHomologicalComplex Z).obj E, 0, (CochainComplex.isStrictlyGE_iff _ _).mpr
    fun n hn => (A).map_isZero ((CochainComplex.isStrictlyGE_iff _ _).mp h.1 n hn)⟩

theorem detect_resolved (h : Resolved K) (k : Resolved T) :
    QuasiIso ((totalFunctor R J).map ((Sep).map φ)) ↔
      IsIso ((coverDerivedLimit J R).map (Q.map (((A).mapHomologicalComplex Z).map φ))) := by
  have := injective (R := R) (J := J)
  let f : bounded K h ⟶ bounded T k :=
    ObjectProperty.homMk (((A).mapHomologicalComplex Z).map φ)
  exact (resolved_iff φ h k).trans ((enlarged_iff φ).trans (unit_iff f
    (fun n => (A).injective_obj_of_injective (h.2 n))
    (fun n => (A).injective_obj_of_injective (k.2 n))))

end Detection

end Masullo.Complete.EInfinity.Holim
