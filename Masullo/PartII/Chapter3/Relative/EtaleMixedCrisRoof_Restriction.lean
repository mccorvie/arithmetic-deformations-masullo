module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Basis

/-!
# Restriction to an affine crystalline open
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}

namespace Window

variable (W : Window g U) (P : Object g U)

/-- An object whose closed part lies in W has the required structure map
as an algebra over the PD ring. -/
theorem exists_inclusion (h : Set.range P.window.j ⊆ Set.range W.j) :
    ∃ j : W.base.R →ₐ[A] P.window.base.R,
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫ W.j = P.window.j := by
  let d := IsOpenImmersion.lift W.j P.window.j h
  let k := (Spec.preimage d).hom
  have e : Spec.map (CommRingCat.ofHom k) ≫ W.j = P.window.j := by
    change Spec.map (Spec.preimage d) ≫ _ = _
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have hk : k.comp (algebraMap A W.base.R) = algebraMap A P.window.base.R := by
    suffices h : CommRingCat.ofHom (k.comp (algebraMap A W.base.R)) =
        CommRingCat.ofHom (algebraMap A P.window.base.R) from congrArg CommRingCat.Hom.hom h
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← W.over, ← Category.assoc, e, P.window.over]
  exact ⟨{ __ := k, commutes' := RingHom.congr_fun hk }, e⟩

/-- The same thickening viewed in the small site over W. -/
@[expose] def restrict (h : Set.range P.window.j ⊆ Set.range W.j) : AffineCris W.base where
  openBase := P.window.base
  inclusion := (W.exists_inclusion P h).choose
  thickening := P.thickening
  isOpen _ := by
    let k := Spec.map (CommRingCat.ofHom (W.exists_inclusion P h).choose.toRingHom)
    have : IsOpenImmersion (k ≫ W.j) := (W.exists_inclusion P h).choose_spec.symm ▸ P.window.isOpen
    exact IsOpenImmersion.of_comp k W.j

theorem restrict_over (h : Set.range P.window.j ⊆ Set.range W.j) : (W.embed.obj (W.restrict P h)).window.j = P.window.j :=
  (W.exists_inclusion P h).choose_spec

/-- Restriction followed by inclusion changes only the description of the open. -/
@[expose] def restrictionIso (h : Set.range P.window.j ⊆ Set.range W.j) : W.embed.obj (W.restrict P h) ≅ P where
  hom := ⟨AlgHom.id _ _, AlgHom.id _ _, (DividedPowers.DPMorphism.id _).isDPMorphism,
    rfl, by
      change Spec.map (𝟙 _) ≫ P.window.j = _
      rw [Spec.map_id, Category.id_comp]
      exact (W.restrict_over P h).symm⟩
  inv := ⟨AlgHom.id _ _, AlgHom.id _ _, (DividedPowers.DPMorphism.id _).isDPMorphism,
    rfl, by
      change Spec.map (𝟙 _) ≫ (W.embed.obj (W.restrict P h)).window.j = _
      rw [Spec.map_id, Category.id_comp]
      exact W.restrict_over P h⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem inside (T : AffineCris W.base) : Set.range (W.embed.obj T).window.j ⊆ Set.range W.j := by
  rintro _ ⟨x, rfl⟩
  exact ⟨Spec.map (CommRingCat.ofHom T.inclusion.toRingHom) x, rfl⟩

variable {P} {T : AffineCris W.base}

/-- The image of the small site is closed under arrows with this target. -/
theorem down (f : P ⟶ W.embed.obj T) : Set.range P.window.j ⊆ Set.range W.j :=
  (range_le f).trans (W.inside T)

/-- The lifted arrow of the affine site. -/
@[expose] def lift (f : P ⟶ W.embed.obj T) : W.restrict P (W.down f) ⟶ T :=
  W.embed.preimage ((W.restrictionIso P (W.down f)).hom ≫ f)

theorem lift_fac (f : P ⟶ W.embed.obj T) :
    W.embed.map (W.lift f) = (W.restrictionIso P (W.down f)).hom ≫ f :=
  W.embed.map_preimage _

theorem lift_ring (f : P ⟶ W.embed.obj T) : (W.lift f).ring = f.ring :=
  congrArg (fun z : W.embed.obj (W.restrict P (W.down f)) ⟶ W.embed.obj T ↦ z.ring)
    (W.lift_fac f)

end Window

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
