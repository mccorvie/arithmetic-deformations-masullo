module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodTaylorCoefficients

/-!
# Identifying the original Taylor restriction on the derived category
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory HomologicalComplex AlgebraicTopology
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze.RelativeTotal
open Masullo.Complete.EInfinity.AbsoluteTaylor
open Masullo.ADIV.PrimeComparison Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "SN" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "AH" => affineCochains Habiro
local notation "AT" => affineCochains Sh
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras taylor)
local notation "F" => ModuleCat.restrictScalars taylor
local notation "RC" => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "QH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q
variable (Y : SN)

/-- The concrete restriction formula has the same values as the
Taylor comparison after precomposing with normalized cochains. -/
theorem read_on_normalized :
    TaylorNatural.normalizedInclusion.app Y ≫ (taylorCoefficients Y).hom ≫
      read_coefficients Y = (RC).map (Descent.normalizationInclusion.app Y) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have e := TaylorNatural.normalizedInclusion_apply Y n x
  have h := Descent.normalizationInclusion_apply Y n x
  exact (read_coefficients_apply Y n _).trans
    ((taylorCoefficients_apply Y n _).trans (e.trans h.symm))

theorem restricted_inclusion_iso :
    IsIso ((QH).map ((RC).map (Descent.normalizationInclusion.app Y))) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  apply (quasiIso_extendMap_iff _ _).mpr
  exact (quasiIso_map_iff_of_preservesHomology _ (F)).mpr
    (Descent.quasiIso_normalizationInclusion Y)

/-- The explicit coefficient map realizes the inverse of the
book's restriction marking after localization. -/
theorem read_derived :
    (QH).map (read_coefficients Y) = (QH).map (restrictAlternating.inv.app Y) := by
  let i := (RC).map (Descent.normalizationInclusion.app Y)
  have : IsIso ((QH).map i) := restricted_inclusion_iso Y
  have h := (QH).map_isIso (restrictAlternating.app Y).hom
  apply (cancel_epi ((QH).map (restrictAlternating.app Y).hom)).mp
  apply (cancel_epi ((QH).map i)).mp
  erw [Iso.app_hom, ← Category.assoc, ← Category.assoc]
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg
  erw [Category.assoc _ _ (restrictAlternating.inv.app Y), Iso.hom_inv_id_app, Category.comp_id]
  dsimp only [i]
  erw [← normalization_restrict, Category.assoc, read_on_normalized]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
