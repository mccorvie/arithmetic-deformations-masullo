module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartIntersection

/-!
# A common localization on an open subscheme

If an affine open contains the image of a localization, that localization
is also the localization of the open at the image of the same denominators.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory AlgebraicGeometry

universe u

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]

private theorem cancel_open (T : Type u) [CommRing T]
    [Mono (Spec.map (CommRingCat.ofHom (algebraMap A C)))]
    (f g : C →+* T) (h : f.comp (algebraMap A C) = g.comp (algebraMap A C)) : f = g := by
  have e : CommRingCat.ofHom f = CommRingCat.ofHom g := by
    apply Spec.map_injective
    apply (cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap A C)))).mp
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext h)
  exact congrArg CommRingCat.Hom.hom e

/-- The universal property of the original localization over the open algebra. -/
theorem localize_open (S : Submonoid A) (C T : Type u) [CommRing C] [CommRing T]
    [Algebra A C] [Algebra A T] [Algebra C T] [IsScalarTower A C T]
    [Mono (Spec.map (CommRingCat.ofHom (algebraMap A C)))] [IsLocalization S T] :
    IsLocalization (Algebra.algebraMapSubmonoid C S) T := by
  let N := Algebra.algebraMapSubmonoid C S
  let U := Localization N
  have hc : ∀ x : N, IsUnit (algebraMap C T x) := by
    rintro ⟨_, a, ha, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact IsLocalization.map_units T (⟨a, ha⟩ : S)
  have ha : ∀ x : S, IsUnit (((algebraMap C U).comp (algebraMap A C)) x) :=
    fun x ↦ IsLocalization.map_units U (⟨_, Algebra.mem_algebraMapSubmonoid_of_mem x⟩ : N)
  let f : U →+* T := IsLocalization.lift hc
  let g : T →+* U := IsLocalization.lift ha
  have hf : f.comp (algebraMap C U) = algebraMap C T := IsLocalization.lift_comp hc
  have hg : g.comp (algebraMap A T) = (algebraMap C U).comp (algebraMap A C) :=
    IsLocalization.lift_comp ha
  have e : g.comp f = RingHom.id U := by
    apply IsLocalization.ringHom_ext N
    apply cancel_open (A := A) U
    rw [RingHom.comp_assoc (algebraMap C U) f g, hf, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hg,
      RingHom.id_comp]
  have d : f.comp g = RingHom.id T := by
    apply IsLocalization.ringHom_ext S
    rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hf,
      ← IsScalarTower.algebraMap_eq, RingHom.id_comp]
  let a : U →ₐ[C] T := { f with commutes' := fun x ↦ RingHom.congr_fun hf x }
  have b : Function.Bijective a :=
    ⟨Function.LeftInverse.injective (g := g) (fun x ↦ RingHom.congr_fun e x),
      Function.RightInverse.surjective (g := g) (fun x ↦ RingHom.congr_fun d x)⟩
  exact IsLocalization.isLocalization_of_algEquiv N (AlgEquiv.ofBijective a b)

/-- Obtain the factorization of the localization from containment of its image. -/
theorem open_factor (S : Submonoid A) (C : Type u) [CommRing C] [Algebra A C]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C)))]
    (h : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization S)))) ⊆
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap A C)))) :
    ∃ f : C →+* Localization S, f.comp (algebraMap A C) = algebraMap A (Localization S) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (Localization S)))
  let k := Spec.preimage (IsOpenImmersion.lift i j h)
  have e : CommRingCat.ofHom (algebraMap A C) ≫ k =
      CommRingCat.ofHom (algebraMap A (Localization S)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map k = _ from Spec.map_preimage _]
    exact IsOpenImmersion.lift_fac _ _ _
  exact ⟨k.hom, congrArg CommRingCat.Hom.hom e⟩

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
