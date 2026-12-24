module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Geometry
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Change
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodFlat.Taylor

/-! # Taylor expansion of the geometric comparison -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex MonoidalCategory
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "RH" => CommRingCat.of Habiro
local notation "ιD" => DerivedCategory.Plus.ι

open SiteMultiplication

/-- Taylor expansion in the power series coordinate sending h to the variable. -/
@[expose] def taylorSeries : Habiro →+* PowerSeries ℤ :=
  periodTaylorEquiv.toRingHom.comp taylor

/-- The functor of underlying complexes after derived Taylor extension. -/
@[expose] def globalBETaylor : SmSchᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (PowerSeries ℤ)) ℤ :=
  globalBEFunctor ⋙ BEAlgebra.change taylorSeries

section
variable {S : Type} [CommRing S] (φ : Habiro →+* S) (Y : SmSch)
local notation "G" => TotalDerivedExtensionScalars.functor (scalarExtension φ)
local notation "BC" => BEAlgebra.change (R := RH) φ
local notation "cmp" => BEAlgebra.changeComparison (R := RH) φ

/-- The strict zigzag identifies the derived extension of the global
complex with the derived extension of crystalline cohomology. -/
theorem globalBE_change_site :
    Nonempty (Q.obj ((BC).obj (globalBEFunctor.obj (op Y))) ≅ (G).obj ((ιD).obj (cohomology Y))) :=
  ⟨((globalBE_site Y).change φ).some ≪≫ (cmp).app (siteBEAlgebra Y) ≪≫ (G).mapIso (siteBEDerived Y)⟩

variable (M : HyperModel ⊥ (chartRule Y))

/-- Read the extended strict arrow in the coordinates of the site and charts. -/
def geometricChange : (G).obj ((ιD).obj (cohomology Y)) ⟶ (G).obj M.sections :=
  (G).map (siteBEDerived Y).inv ≫ (cmp).inv.app (siteBEAlgebra Y) ≫
    Q.map ((BC).map (geometricBEMap Y)) ≫
      (cmp).hom.app (chartBEAlgebra Y) ≫ (G).map (chartBEDerived Y M).hom

theorem geometricChange_eq :
    geometricChange φ Y M =
      (G).map ((siteBEDerived Y).inv ≫ Q.map (geometricBEMap Y).map ≫ (chartBEDerived Y M).hom) := by
  have h := (cmp).hom.naturality (geometricBEMap Y)
  dsimp only [Functor.comp_map] at h
  erw [geometricChange, ← Category.assoc (Q.map _), h, Category.assoc, Iso.inv_hom_id_app_assoc,
    Functor.map_comp, Functor.map_comp]
  rfl

theorem geometricChange_raw :
    geometricChange φ Y M =
      (G).map ((rawIso Y).hom ≫ rawBarChange.hom.app (op Y) ≫ (allAffineSectionsIso Y M).hom) := by
  rw [geometricChange_eq, geometricBEMap_raw]

theorem geometricChange_respects :
    Respects (geometricChange φ Y M) (baseCup φ (μsite Y)) ((G).map (ηsite Y))
      (baseCup φ (μcharts Y M)) ((G).map (ηcharts Y M)) := by
  rw [geometricChange_eq]
  exact Respects.baseChange φ (geometricBEMap_respects Y M)

end

section
variable (Y : SmSch) (M : HyperModel ⊥ (chartRule Y))
local notation "G" => TotalDerivedExtensionScalars.functor (scalarExtension taylor)
local notation "PS" => TotalDerivedExtensionScalars.functor (scalarExtension taylorSeries)

/-- The additive comparison of the Taylor pilot appears in the composite.
The proof of compatibility with cup and unit uses the geometric arrow. -/
theorem geometricChange_pilot :
    geometricChange taylor Y M =
      (G).map (siteToGlobal Y).hom ≫ DerivedComparison.toSections Y M := by
  rw [geometricChange_raw, rawIso_sections, DerivedComparison.toSections_eq,
    ← Functor.map_comp, siteToGlobal_sections]

theorem geometricChange_taylor :
    Respects (geometricChange taylorSeries Y M)
      (baseCup taylorSeries (μsite Y)) ((PS).map (ηsite Y))
      (baseCup taylorSeries (μcharts Y M)) ((PS).map (ηcharts Y M)) :=
  geometricChange_respects taylorSeries Y M

end
end Masullo.Complete.EInfinity
