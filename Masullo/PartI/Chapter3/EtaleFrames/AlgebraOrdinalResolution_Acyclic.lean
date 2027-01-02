module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Kernel

/-!
# Roos acyclicity from alternating acyclicity

Paper: Complete I.3.5.5.1, pp. 107–108. Acyclicity in the positive degrees of the
alternating complex suffices. The comparison uses the map of last vertices.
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
variable (F : CosimplicialObject (ModuleCat.{0} R))

theorem normalization_extended (n : ℕ) (h : (moduleNormalization F).ExactAt (n+1)) :
    (moduleTotalization F).ExactAt ((n+1 : ℕ) : ℤ) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  rw [HomologicalComplex.exactAt_iff' _ (n : ℤ) _ ((n+2 : ℕ) : ℤ)
    (by simp) (by simp; omega), ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (moduleCochain F (n+1)).surjective x
  have hy : ((moduleNormalization F).d (n+1) (n+2)).hom y = 0 := by
    apply (moduleCochain F (n+2)).injective
    erw [map_zero, moduleNormalization_d F (n+1)]
    exact (moduleCochain_d F (n+1) y).symm.trans hx
  obtain ⟨z, hz⟩ := h y hy
  refine ⟨moduleCochain F n z, (moduleCochain_d F n z).trans ?_⟩
  change ((moduleNormalization F).d n (n+1)).hom z = y at hz
  rw [moduleNormalization_d] at hz
  exact congrArg (moduleCochain F (n+1)) hz

theorem strings_exact (n : ℕ)
    (h : (zeroSystem F).lim.ExactAt ((n+1 : ℕ) : ℤ)) :
    (moduleNormalization (strings F)).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n : ℤ) _ ((n+2 : ℕ) : ℤ)
    (by simp) (by simp; omega), ShortComplex.moduleCat_exact_iff] at h
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  change ∀ x : cosimplicialNormSubmodule (strings F) (n+1),
    ((moduleNormalization (strings F)).d (n+1) (n+1+1)).hom x = 0 →
    ∃ z : cosimplicialNormSubmodule (strings F) n,
      ((moduleNormalization (strings F)).d n (n+1)).hom z = x
  rw [moduleNormalization_d _ (n+1), moduleNormalization_d _ n]
  intro x hx
  have hy : ((zeroSystem F).lim.d ((n+1 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ)).hom
      (stringsTotal F (n+1) x) = 0 := by
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((zeroSystem F).lim_d ((n+1 : ℕ) : ℤ))) _).trans ?_
    exact (diffHom_stringsTotal F (n+1) x).trans
      ((congrArg (stringsTotal F (n+2)) hx).trans (map_zero _))
  obtain ⟨z, hz⟩ := h _ hy
  obtain ⟨w, rfl⟩ := (stringsTotal F n).surjective z
  refine ⟨w, (stringsTotal F (n+1)).injective ?_⟩
  exact (diffHom_stringsTotal F n w).symm.trans
    ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((zeroSystem F).lim_d n)) _).symm.trans hz)

theorem roos_of_alternating (h : ∀ n : ℕ, ((Alt).obj F).ExactAt (n+1)) :
    RoAcyclic F := by
  refine roos_of_strings F fun n => strings_exact F n ?_
  have := quasiIso_normalizedToLim F
  exact (exactAt_iff_of_quasiIsoAt (normalizedToLim F) _).mp
    (normalization_extended F n ((normalized_exact F _).mp (h n)))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
