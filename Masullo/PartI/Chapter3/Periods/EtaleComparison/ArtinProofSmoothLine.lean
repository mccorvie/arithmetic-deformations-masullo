module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofChart
public import Mathlib.RingTheory.RingHom.Locally
public import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.Topology.Algebra.PointTopology.Localization

/-!
# The classical space of a smooth integral affine curve
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Polynomial Filter Topology Set
open scoped TauCeti.PointTopology

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.FiniteType ℂ A]

section
private theorem localization_cover
    (h : ∀ x : A →ₐ[ℂ] ℂ, ∃ f : A, x f ≠ 0 ∧
      PreconnectedSpace (Localization.Away f →ₐ[ℂ] ℂ)) :
    PreconnectedSpace (A →ₐ[ℂ] ℂ) := by
  have piece (x : A →ₐ[ℂ] ℂ) :
      ∃ f : A, x f ≠ 0 ∧ IsPreconnected {y : A →ₐ[ℂ] ℂ | IsUnit (y f)} := by
    obtain ⟨f, hf, hp⟩ := h x
    refine ⟨f, hf, ?_⟩
    rw [← IsLocalization.Away.range_comp_toAlgHom (B := Localization.Away f) f]
    apply isPreconnected_range
    apply TauCeti.PointTopology.continuous_iff.mpr
    intro a
    exact TauCeti.PointTopology.continuous_eval _
  apply preconnectedSpace_iff_clopen.mpr
  intro U hu
  by_cases hU : U = ∅
  · exact Or.inl hU
  right
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hU
  obtain ⟨f, hf, hpf⟩ := piece x
  apply Set.eq_univ_iff_forall.mpr
  intro y
  obtain ⟨g, hg, hpg⟩ := piece y
  have hf₀ : f ≠ 0 := fun e => hf (by rw [e, map_zero])
  have hg₀ : g ≠ 0 := fun e => hg (by rw [e, map_zero])
  obtain ⟨z, hz⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := ℂ) (K := ℂ)
    (mul_ne_zero hf₀ hg₀)
  rw [map_mul, mul_ne_zero_iff] at hz
  have hzU := hpf.subset_isClopen hu ⟨x, isUnit_iff_ne_zero.mpr hf, hx⟩
    (show IsUnit (z f) from isUnit_iff_ne_zero.mpr hz.1)
  exact hpg.subset_isClopen hu ⟨z, isUnit_iff_ne_zero.mpr hz.2, hzU⟩
    (isUnit_iff_ne_zero.mpr hg)

private theorem etale_line [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A] [Algebra.Etale ℂ[X] A] :
    PreconnectedSpace (A →ₐ[ℂ] ℂ) := by
  apply localization_cover
  intro x
  have := RingHom.ker_isPrime x
  obtain ⟨f, hf, hs⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := ℂ[X]) (RingHom.ker x)
  have hx : x f ≠ 0 := hf
  have : IsDomain (Localization.Away f) :=
    Localization.Away.isDomain (show f ≠ 0 from fun e => hx (by rw [e, map_zero]))
  exact ⟨f, hx, standard_chart (Classical.arbitrary
    (StandardEtalePresentation ℂ[X] (Localization.Away f)))⟩

private theorem standard_smooth_line
    (h : RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap ℂ A)) :
    PreconnectedSpace (A →ₐ[ℂ] ℂ) := by
  obtain ⟨g, hg, he⟩ := h.exists_etale_mvPolynomial
  let e := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
  let φ := g.comp e.toRingEquiv.toRingHom
  have ht : φ.Etale := RingHom.Etale.stableUnderComposition e.toRingEquiv.toRingHom g
    (RingHom.Etale.of_bijective e.bijective) he
  let := φ.toAlgebra
  have : IsScalarTower ℂ ℂ[X] A := IsScalarTower.of_algebraMap_eq fun c =>
    (congrArg g (e.commutes c)).trans (DFunLike.congr_fun hg c) |>.symm
  have : Algebra.Etale ℂ[X] A := ht.toAlgebra
  exact etale_line
end

/-- The space of complex points of an integral smooth affine curve is
preconnected, with the evaluation topology. -/
theorem smooth_line
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap ℂ A)) :
    PreconnectedSpace (A →ₐ[ℂ] ℂ) := by
  obtain ⟨s, hs, he⟩ := h
  apply localization_cover
  intro x
  obtain ⟨f, hf, hx⟩ : ∃ f ∈ s, x f ≠ 0 := by
    by_contra! hn
    have hle : Ideal.span s ≤ RingHom.ker x := Ideal.span_le.mpr hn
    have h1 : (1 : A) ∈ RingHom.ker x := hle (hs ▸ Submodule.mem_top)
    simp at h1
  have : IsDomain (Localization.Away f) :=
    Localization.Away.isDomain (show f ≠ 0 from fun e => hx (by rw [e, map_zero]))
  exact ⟨f, hx, standard_smooth_line (he f hf)⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
