module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Acyclic
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.OrdinalContractions

/-!
# Both directions of the ordinal sum

Paper: Complete I.3.5.5.1, pp. 107–108. The augmented rows give quasi-isomorphisms
and every column is acyclic for the derived limit.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Masullo.Foundations.ChartSite Masullo.ADII.Scholze
open Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "Alt" => alternatingCofaceMapComplex M
open Masullo.ADII.Higher
variable (F : CosimplicialObject (ModuleCat.{0} R))

theorem constant_exact (X : M) (n : ℕ) :
    ((Alt).obj ((Functor.const Δ).obj X)).ExactAt (n+1) := by
  apply (normalized_exact _ _).mpr
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z _
  have hz : z = 0 := by
    apply Subtype.ext
    exact (mem_cosimplicialNormSubmodule_succ ((Functor.const Δ).obj X) n z.val).mp
      z.property 0
  exact ⟨0, (map_zero _).trans hz.symm⟩

theorem front_quasi (m : Δ) : QuasiIso ((Alt).map (frontRow F m)) :=
  (HomotopyEquiv.mk _ _ (Homotopy.ofEq (frontRow_retraction_alternating F m))
    (frontRowHomotopy F m)).quasiIso_hom

theorem back_quasi (m : Δ) : QuasiIso ((Alt).map (backColumn F m)) :=
  (HomotopyEquiv.mk _ _ (Homotopy.ofEq (backColumn_retraction_alternating F m))
    (backColumnHomotopy F m)).quasiIso_hom

theorem row_acyclic (m : Δ) : RoAcyclic (ordinalSum.obj m ⋙ F) := by
  have := front_quasi F m
  exact roos_of_alternating _ (fun n =>
    (exactAt_iff_of_quasiIsoAt ((Alt).map (frontRow F m)) _).mp (constant_exact _ n))

theorem column_acyclic (m : Δ) : RoAcyclic (ordinalSum.flip.obj m ⋙ F) := by
  have := back_quasi F m
  exact roos_of_alternating _ (fun n =>
    (exactAt_iff_of_quasiIsoAt ((Alt).map (backColumn F m)) _).mp (constant_exact _ n))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
