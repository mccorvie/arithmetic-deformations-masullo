module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Resolved
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Limits
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic

/-!
# Changing the module universe

Paper: Complete I.3.5.3.1, pp. 102–103. Limits of complexes of diagrams commute
with the universe inclusion. Injective diagrams stay injective.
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
theorem injective : (A).PreservesInjectiveObjects :=
  Masullo.ADIV.CoefficientReduction.whisker_injectives (U)

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ} (φ : K ⟶ T)

theorem limits_natural {X Y : J ⥤ M} (τ : X ⟶ Y) :
    (U).map (limMap τ) ≫ (preservesLimitIso (U) Y).hom =
      (preservesLimitIso (U) X).hom ≫ limMap (Functor.whiskerRight τ (U)) := by
  apply limit.hom_ext
  intro j
  rw [Category.assoc, Category.assoc, limMap_π, preservesLimitIso_hom_π,
    preservesLimitIso_hom_π_assoc, ← Functor.map_comp, limMap_π]
  rfl

/-- The comparison for the limit in each degree. -/
@[expose] def enlargement (E : CochainComplex (J ⥤ M) ℤ) :
    ((U).mapHomologicalComplex Z).obj (((L).mapHomologicalComplex Z).obj E) ≅
    ((F).mapHomologicalComplex Z).obj (((A).mapHomologicalComplex Z).obj E) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => preservesLimitIso (U) (E.X i))
    (fun i j _ => (limits_natural (E.d i j)).symm)

theorem change_natural :
    ((U).mapHomologicalComplex Z).map (((L).mapHomologicalComplex Z).map φ) ≫ (enlargement T).hom =
    (enlargement K).hom ≫ ((F).mapHomologicalComplex Z).map (((A).mapHomologicalComplex Z).map φ) := by
  ext i : 1
  exact limits_natural (φ.f i)

theorem enlarged_iff :
    QuasiIso (((L).mapHomologicalComplex Z).map φ) ↔
      QuasiIso (((F).mapHomologicalComplex Z).map (((A).mapHomologicalComplex Z).map φ)) := by
  rw [← quasiIso_map_iff_of_preservesHomology _ (U),
    ← quasiIso_iff_comp_right _ (enlargement T).hom, change_natural, quasiIso_iff_comp_left]

end Detection

end Masullo.Complete.EInfinity.Holim
