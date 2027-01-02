module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Kummer

/-!
# Naturality of the paths to divided cochains

Paper: Complete I.3.5.3.1, pp. 102–103. The isomorphism of ordinary cochains with the alternating complex and the singleton of the divided positive model commute with simultaneous base and chart maps.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
open Masullo.ADII.Scholze Masullo.ADI.Scholze BEDecalage BEDecalage.Residue
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite.AOmega
open AlgebraicTopology BEPeriods

local notation "pt" => FintypeCat.of (Fin 1)
local notation "e" => ComplexShape.embeddingUpNat

theorem targetPath_natural {R : CommRingCat.{0}} (μ : R) {A B : ChainAlgebra R}
    (h : Ready μ A) (k : Ready μ B) (f : A ⟶ B) :
    (etaMap μ h k f).app pt ≫ targetPath μ k =
      targetPath μ h ≫ (etaComplex μ).map (((realizationBEFunctor R).map f).map) := by
  have h₁ : RealizationBE.singleton A ≫ ((realizationBEFunctor R).map f).map =
      f.app pt ≫ RealizationBE.singleton B := RealizationBE.singleton_natural A f
  erw [targetPath, targetPath, ← Category.assoc, ← unscale_natural, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h₁]
  rfl

variable {R : Type} [CommRing R]
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)

theorem fromCochains_natural {X Y : SimplexCategory ⥤ CommAlgCat.{0} R}
    {K L : CochainComplex (ModuleCat.{0} R) ℕ}
    (a : (Alt).obj (levelModules X) ⟶ K) [IsIso a]
    (b : (Alt).obj (levelModules Y) ⟶ L) [IsIso b]
    (f : X ⟶ Y) (g : K ⟶ L)
    (h : a ≫ g = (Alt).map (nerveModulesMap f) ≫ b) :
    fromCochains a ≫ ((cochainsBE R).map f).map = extendMap g e ≫ fromCochains b := by
  have h₁ : inv a ≫ (Alt).map (nerveModulesMap f) = g ≫ inv b := by
    apply (cancel_mono b).mp
    rw [Category.assoc, ← h, IsIso.inv_hom_id_assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have hn : (alternatingToBar R).app X ≫ ((cochainsBE R).map f).map =
      extendMap ((Alt).map (nerveModulesMap f)) e ≫ (alternatingToBar R).app Y :=
    ((alternatingToBar R).naturality f).symm
  unfold fromCochains
  erw [Category.assoc, hn, ← Category.assoc, ← Category.assoc,
    ← extendMap_comp, ← extendMap_comp, h₁]

end Masullo.Complete.EInfinity.Levels
