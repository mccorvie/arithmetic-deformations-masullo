module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineScalarAlgebra_Presentation

/-!
# The marked tensor comparison on the named resolutions
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.SmallModel
open Masullo.ADIV.Interpolation.HodgeTateSpectral Masullo.ADIV.CompletedSupplements
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic CrystallineTower CrystallineTower.Marked CrystallineCoefficientAlgebras
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra Fibre.Transpose
attribute [local instance] HasDerivedCategory.standard

section
variable {I : Type} [SmallCategory I] {R : Type} [CommRing R]
  (D : I ⥤ CommAlgCat.{0} R) (J : InjectiveResolution (D ⋙ forgetMod R))

private theorem total_realize :
    (totalSections D J).hom = (raise R).map (realize J) := by
  change (raise R).map ((Fibre.roosIso _).inv ≫ (Fibre.resolution J).hom) = _
  apply congrArg (raise R).map
  erw [← Iso.eq_comp_inv, Fibre.resolution_inv, Fibre.roosIso_inv]
  exact (realize_unit J).symm
end

variable {A : Type} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "q" => Ideal.Quotient.mk IB
local notation "π₀" => crystallineProjection p N
local notation "V" => M.algebras ⋙ forgetMod B

private theorem scalar_total (J : InjectiveResolution (V)) (K : InjectiveResolution M.fibreModules) :
    (ext π₀).map (totalSections M.algebras J).hom ≫ (Fibre.resolvedSectionsIso M J K).hom =
      (totalIso IB M.algebras (marked_kernel M)).hom ≫ (totalSections M.fibre K).hom := by
  erw [total_realize M.algebras J, total_realize M.fibre K]
  apply (resolvedSections_iff M J K).mpr
  erw [Fibre.resolvedSectionsIso_transpose, largeProjection, liftRestrictIso_def]
  rfl

/-- The scalar extension of the genuine limit algebra realizes the named
map from any integral resolution to any resolution of the fibre. -/
theorem scalar_resolved (J : InjectiveResolution (V)) (K : InjectiveResolution M.fibreModules) :
    (ext π₀).map (stringsUnderlying M.algebras J).hom ≫ (Fibre.resolvedSectionsIso M J K).hom =
      (markedTensor M).hom ≫ (markedUnderlying M K).hom := by
  change (ext π₀).map ((underlying M.algebras).hom ≫ (totalSections M.algebras J).hom) ≫ _ =
    ((ext π₀).map (underlying M.algebras).hom ≫
      (totalIso IB M.algebras (marked_kernel M)).hom ≫ (underlying M.fibre).inv) ≫
      (underlying M.fibre).hom ≫ (totalSections M.fibre K).hom
  erw [(ext π₀).map_comp, Category.assoc, scalar_total, Category.assoc _ _ ((underlying M.fibre).hom ≫ _),
    Category.assoc (totalIso IB M.algebras _).hom, Iso.inv_hom_id_assoc (underlying M.fibre)]
  rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
