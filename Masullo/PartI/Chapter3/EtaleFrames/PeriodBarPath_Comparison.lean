module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Singleton
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods

/-!
# Comparing normalized cochains and the bar

Paper: Complete I.3.5.3.1, pp. 102–103. The cochain maps from the normalized and continuous models use the same path from the alternating complex.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Masullo.ADII.Scholze
open AlgebraicTopology

local notation "bR" => CommRingCat.of R
local notation "F" => RelativeAlgebra.functor R
local notation "U" => RelativeAlgebra.modules R
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "pt" => FintypeCat.of (Fin 1)
local notation "ev" => ChainAlgebra.evaluation (CommRingCat.of R)
local notation "Tot" => InjectionBar.realization (CommRingCat.of R)


open Masullo.Foundations.ChartSite NormalizedLimit BEPeriods
local notation "e" => ComplexShape.embeddingUpNat

/-- Path from normalized cochains through the alternating complex. -/
@[expose] def fromNormalized (X : SimplexCategory ⥤ CommAlgCat.{0} R) :
    ((normalizedNerve R).obj X).extend e ⟶ ((cochainsBE R).obj X).X :=
  extendMap (inclusion (levelModules X)) e ≫ (alternatingToBar R).app X

theorem fromNormalized_quasiIso (X : SimplexCategory ⥤ CommAlgCat.{0} R) :
    QuasiIso (fromNormalized X) :=
  quasiIso_comp _ _ (hφ := (quasiIso_extendMap_iff _ _).mpr (inclusion_quasiIso _))
    (hφ' := alternatingToBar_quasiIso X)

variable {X Y : SimplexCategory ⥤ CommAlgCat.{0} R}
  {Z : CochainComplex (ModuleCat.{0} R) ℕ}

/-- Path from an isomorphic model of the ordinary cochains. -/
@[expose] def fromCochains (g : (Alt).obj (levelModules Y) ⟶ Z) [IsIso g] :
    Z.extend e ⟶ ((cochainsBE R).obj Y).X :=
  extendMap (inv g) e ≫ (alternatingToBar R).app Y

theorem fromCochains_quasiIso (g : (Alt).obj (levelModules Y) ⟶ Z) [IsIso g] :
    QuasiIso (fromCochains g) :=
  quasiIso_comp _ _ (hφ := (quasiIso_extendMap_iff (inv g) e).mpr (by infer_instance))
    (hφ' := alternatingToBar_quasiIso Y)

theorem comparison_square (f : X ⟶ Y) (g : (Alt).obj (levelModules Y) ⟶ Z) [IsIso g]
    (a : (normalizedNerve R).obj X ⟶ Z)
    (w : (inclusion (levelModules X) ≫ (Alt).map (nerveModulesMap f)) ≫ g = a) :
    fromNormalized X ≫ ((cochainsBE R).map f).map =
      extendMap a e ≫ fromCochains g := by
  have ha : a ≫ inv g = inclusion (levelModules X) ≫ (Alt).map (nerveModulesMap f) :=
    by
      rw [← w]
      exact (Category.assoc _ g (inv g)).trans (by erw [IsIso.hom_inv_id, Category.comp_id])
  have hn : (alternatingToBar R).app X ≫ ((cochainsBE R).map f).map =
      extendMap ((Alt).map (nerveModulesMap f)) e ≫ (alternatingToBar R).app Y :=
    ((alternatingToBar R).naturality f).symm
  unfold fromNormalized fromCochains
  erw [Category.assoc, hn, ← Category.assoc, ← Category.assoc,
    ← extendMap_comp, ← extendMap_comp, ha]
  rfl

end Masullo.Complete.EInfinity.BEDecalage.Residue
