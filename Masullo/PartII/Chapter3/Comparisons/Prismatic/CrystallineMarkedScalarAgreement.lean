module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedScalar

/-!
# Scalar extension of the integral comparison
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.SmallModel
open Masullo.ADIV.Interpolation.HodgeTateSpectral Masullo.ADIV.CompletedSupplements
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic CrystallineTower CrystallineTower.Marked CrystallineCoefficientAlgebras
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra
attribute [local instance] HasDerivedCategory.standard diagram_injectives

variable {A : Type} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "π₀" => crystallineProjection p N
local notation "V" => M.algebras ⋙ forgetMod B

theorem integral_sections (J : InjectiveResolution (V)) :
    (integralRow M).hom ≫ (stringsUnderlying M.algebras J).hom =
      (raise B).map (Fibre.resolution J).hom := by
  change ((roosTotal M.algebras).hom ≫ (underlying M.algebras).inv) ≫
    (underlying M.algebras).hom ≫ (totalSections M.algebras J).hom = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, roosTotal_sections]

/-- The comparison of the underlying derived scalar extensions of the two
algebra limits agrees with the named comparison in every fibre resolution. -/
theorem marked_scalar (K : InjectiveResolution M.fibreModules) :
    (ext π₀).map (integralRow M).hom ≫ (markedTensor M).hom ≫
      (markedUnderlying M K).hom = (Fibre.sectionsIso M K).hom := by
  let J := InjectiveResolution.of (V)
  let i := (raise B).mapIso (Fibre.resolution J)
  erw [← scalar_resolved M J K, ← Functor.map_comp_assoc, integral_sections]
  change (ext π₀).map i.hom ≫ (ext π₀).map i.inv ≫ (Fibre.sectionsIso M K).hom = _
  erw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
