module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_FactorialReduction

/-!
# Reduction equivalences and power limits

Paper: Complete I.3.5.5.1, p. 107. Pass from regular reduction at a single parameter to all
quotient algebras and to the entire tower.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.HabiroRelativeComplex
open RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] RelativeTotal.cyclotomic_additive
open scoped TensorProduct


open RelativeTower PrincipalTower

variable {T : Type} [CommRing T] (r : T)
  {A B : CommAlgCat.{0} T} (f : A ⟶ B)
local notation "L" => algebraModules T
local notation "g" => PrincipalTower.change r (le_refl 1) f

private theorem apply_change (x : A) :
    (g).hom ((project r 1 A).hom x) = (project r 1 B).hom (f.hom x) :=
  ConcreteCategory.congr_hom (project_change r (le_refl 1) f) x

theorem quotient_iso (e : Reduction r ((L).map f)) : IsIso g := by
  have en := e.power 1
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (g).hom
  constructor
  · suffices h : ∀ z, (g).hom z = 0 → z = 0 from
      fun x y eq => sub_eq_zero.mp (h (x-y) (by rw [map_sub, eq, sub_self]))
    intro z hz
    obtain ⟨x, rfl⟩ := project_surj r 1 A z
    rw [apply_change, project_zero] at hz
    obtain ⟨y, hy⟩ := hz
    obtain ⟨w, hw⟩ := en.kernel x y hy.symm
    exact (project_zero r 1 A x).mpr ⟨w, hw.symm⟩
  · intro z
    obtain ⟨y, rfl⟩ := project_surj r 1 B z
    obtain ⟨x, a, hx⟩ := en.lift y
    refine ⟨(project r 1 A).hom x, ?_⟩
    erw [apply_change r f x]
    symm
    rw [← sub_eq_zero, ← map_sub, project_zero]
    exact ⟨a, hx.symm⟩

variable {X Y : SimplexCategory ⥤ CommAlgCat.{0} T} (u : X ⟶ Y)

theorem mapStages_iso (e : ∀ a, Reduction r ((L).map (u.app a))) :
    IsIso (mapStages (powerPrecision r) u) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro n
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro a
  exact quotient_iso _ (u.app a) ((e a).power n.unop)

theorem mapComplete_iso (e : ∀ a, Reduction r ((L).map (u.app a))) :
    IsIso ((RelativeTower.complete (powerPrecision r)).map u) := by
  have := mapStages_iso r u e
  exact lim.map_isIso (mapStages (powerPrecision r) u)

end Masullo.Complete.EInfinity.RelativeTaylor
