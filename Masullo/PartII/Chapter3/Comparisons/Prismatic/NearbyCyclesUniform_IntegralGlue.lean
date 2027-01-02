module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_IntegralExt
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicEtaleNormal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicBoundsCompletion

/-!
# The normalization has the required extension property for integral maps
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.TensorProduct

universe u
variable {R U B : Type u} [CommRing R] [CommRing U] [CommRing B]
    [Algebra R U] [Algebra R B]
variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]
    [Algebra A R] [Algebra A B] [IsScalarTower A R B] [Algebra V U]
    [Algebra A U] [IsScalarTower A R U] [IsScalarTower A V U]
local notation "C₀" => (integralClosure A B)
local notation "E₀" => U ⊗[R] B
local notation "D₀" => (integralClosure V E₀)
open AdicConstants
variable (p : ℕ) [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]
    [IsLocalization.Away (p : integralClosure A B) B]

variable (R U) in
include p in
/-- Every compatible pair into a plus ring extends over the normalized
base change, even without p-adic separatedness of either original ring. -/
theorem integral_glue {T : Type u} [CommRing T] (ht : PlusRing p T)
    (k : V →+* T) (g : C₀ →+* T)
    (h : k.comp (algebraMap A V) = g.comp (algebraMap A C₀)) :
    ∃ f : D₀ →+* T, f.comp (algebraMap V D₀) = k ∧
      f.comp (integral_map (A := A) (B := B) R U V) = g := by
  let Ω := Localization.Away (p : T)
  let i := algebraMap T Ω
  have : IsIntegrallyClosedIn T Ω := ht.2.2
  have hinj : Function.Injective i := IsIntegralClosure.algebraMap_injective T T Ω
  obtain ⟨F, hF, hF'⟩ := generic_glue R U B Ω p k g h
  have hv : F.comp (algebraMap V E₀) = i.comp k := hF
  obtain ⟨f, hf, -⟩ := integralClosure_lift (A := V) (W := T) F
    (fun a => ⟨k a, DFunLike.congr_fun hv.symm a⟩)
  refine ⟨f, RingHom.ext fun a => hinj ?_, RingHom.ext fun b => hinj ?_⟩
  · exact (DFunLike.congr_fun hf (algebraMap V D₀ a)).trans (DFunLike.congr_fun hv a)
  · exact (DFunLike.congr_fun hf (integral_map R U V b)).trans (DFunLike.congr_fun hF' b)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
