module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Action

/-!
# Testing restrictions over a point of the affine test

Every point over the local spectrum maps to a generalization of the
given point. If an intersection contains the part of the original
open over a neighbourhood, its map on forms is thus a local isomorphism.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory AlgebraicGeometry

universe u

variable {B A C : Type u} [CommRing B] [CommRing A] [CommRing C]

local notation "sp(" r ")" => Spec.map (CommRingCat.ofHom r)

/-- Base change to the local spectrum lands in every neighbourhood of its point. -/
theorem range_localization (r : B →+* A) (P : Ideal B) [P.IsPrime]
    (U : Set (PrimeSpectrum B)) (hU : IsOpen U) (hP : ⟨P, inferInstance⟩ ∈ U) :
    Set.range (sp(algebraMap A (Localization (P.primeCompl.map r)))) ⊆ sp(r) ⁻¹' U := by
  rintro _ ⟨x, rfl⟩
  let q := PrimeSpectrum.comap r (PrimeSpectrum.comap
    (algebraMap A (Localization (P.primeCompl.map r))) x)
  have h : q ≤ (⟨P, inferInstance⟩ : PrimeSpectrum B) := by
    intro b hb
    by_contra hn
    let s : P.primeCompl.map r := ⟨r b, b, hn, rfl⟩
    let y : PrimeSpectrum (Localization (P.primeCompl.map r)) := x
    exact y.asIdeal.notMem_of_isUnit (IsLocalization.map_units _ s) hb
  exact ((PrimeSpectrum.le_iff_specializes _ _).mp h).mem_open hU hP

variable (D : Type u) [CommRing D] [Algebra D A] [Algebra D C]

/-- If the image of the smaller open contains the intersection with a
neighbourhood of P, its map of relative forms is an isomorphism at P. -/
theorem overMap_at_point (r : B →+* A) (t : B →+* C) (f : A →+* C)
    (h : f.comp (algebraMap D A) = algebraMap D C) (e : f.comp r = t)
    [IsOpenImmersion (sp(r))] [IsOpenImmersion (sp(t))]
    (P : Ideal B) [P.IsPrime] (U : Set (PrimeSpectrum B))
    (hU : IsOpen U) (hP : ⟨P, inferInstance⟩ ∈ U)
    (hs : Set.range (sp(r)) ∩ U ⊆ Set.range (sp(t))) (k : ℕ) :
    IsIso ((ModuleCat.localizedModuleFunctor P.primeCompl).map (overMap D r t f h e k)) := by
  have eq : sp(f) ≫ sp(r) = sp(t) :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext e))
  have : IsOpenImmersion (sp(f) ≫ sp(r)) := eq.symm ▸ ‹IsOpenImmersion (sp(t))›
  have := IsOpenImmersion.of_comp (sp(f)) (sp(r))
  refine overMap_open D r t f h e _ ?_ k
  intro x hx
  obtain ⟨y, hy⟩ := hs ⟨⟨x, rfl⟩, range_localization r P U hU hP hx⟩
  refine ⟨y, (sp(r)).isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun a : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B) ↦ a y) eq).trans hy

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
