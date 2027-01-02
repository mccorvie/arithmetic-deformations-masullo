module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SingletonComparison
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Cochains
public import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonDiscrete

/-!
# Alternating cochains under semilinear maps
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

open AlgebraicTopology Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
open scoped Simplicial

local notation "Res" t:max => ModuleCat.restrictScalars t
local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
local notation "Alt" T:max => alternatingCofaceMapComplex (ModuleCat T : Type 1)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "pt" => FintypeCat.of (Fin 1)
local notation "σ" T:max => single (ModuleCat T : Type 1) (ComplexShape.up ℤ) 0
local notation "Δ" => SimplexCategory

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X : Δ ⥤ ModuleCat.{0} R} {Y : Δ ⥤ ModuleCat.{0} S} (u : X ⟶ Y ⋙ Res φ)

/-- Alternating cochains of the given semilinear maps, with extension
by zero in negative degrees and the ordinary restriction comparison. -/
@[expose] def alternating :
    ((Alt R).obj X).extend ι ⟶ (UC φ).obj (((Alt S).obj Y).extend ι) :=
  extendMap ((Alt R).map u) ι ≫ (CoverRows.mapChains (Res φ) Y).hom

theorem alternating_f (n : ℕ) :
    (alternating φ u).f n =
      (((Alt R).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom ≫
        u.app ⦋n⦌ ≫ (Res φ).map
          (((Alt S).obj Y).extendXIso ι (ComplexShape.embeddingUpNat_f n)).inv := by
  rw [alternating, comp_f, extendMap_f _ ι (i := n) (i' := (n : ℤ)) rfl, CoverRows.mapChains_f]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem alternating_apply (n : ℕ) (z : (((Alt R).obj X).extend ι).X n) :
    (((Alt S).obj Y).extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom
        ((alternating φ u).f n z) =
      u.app ⦋n⦌ ((((Alt R).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom z) := by
  rw [alternating_f]
  exact ConcreteCategory.congr_hom
    ((((Alt S).obj Y).extendXIso ι (ComplexShape.embeddingUpNat_f n)).inv_hom_id)
    (u.app ⦋n⦌ ((((Alt R).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom z))

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
