module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ChartMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Completion
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Maps to finite étale objects after completing the plus ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

universe u
variable (p : ℕ) {A R U : Type u} [CommRing A] [CommRing R] [CommRing U]
local notation "V" => AdicCompletion (Ideal.span {(p : A)}) A

theorem completion_henselian (A : Type u) [CommRing A] :
    HenselianPair (AdicCompletion (Ideal.span {(p : A)}) A)
      (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)}) := by
  let I := Ideal.span {(p : A)}
  let T := AdicCompletion I A
  have h : IsAdicComplete (I.map (algebraMap A T)) T :=
    (IsAdicComplete.map_algebraMap_iff I T).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  unfold I at h
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact henselianPair_of_henselianRing T (Ideal.span {(p : T)})

variable [Algebra A R] [Algebra (AdicCompletion (Ideal.span {(p : A)}) A) U] [Algebra R U] [Algebra A U]
    [IsScalarTower A R U] [IsScalarTower A (AdicCompletion (Ideal.span {(p : A)}) A) U]
    [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : AdicCompletion (Ideal.span {(p : A)}) A) U]

/-- Completing the integral elements of a p-adic pair does not change
maps over the base into a finite étale generic chart. -/
theorem chart_maps_completion (hA : HenselianPair A (Ideal.span {(p : A)}))
    (ha : IsRegular (p : A)) (D B : Type u) [CommRing D] [CommRing B]
    [Algebra D R] [Algebra D U] [IsScalarTower D R U] [Algebra D B]
    [Module.Finite D B] [Algebra.Etale D B] :
    Function.Bijective (fun s : B →ₐ[D] R => ((Algebra.ofId R U).restrictScalars D).comp s) := by
  have hv : IsRegular (p : V) := by simpa only [map_natCast] using ha.adicCompletion
  exact chart_maps p hA (completion_henselian p A) hv
    (completion_dense p A) (completion_reflects p A) D B

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
