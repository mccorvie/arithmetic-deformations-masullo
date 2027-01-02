module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientChange

/-!
# Ring identifications for ordinary differential forms
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite AlgebraicGeometry
open AmbientForms KaehlerDifferential
open KaehlerDifferential (deRhamComplex)

universe u

variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra S C] (σ : R ≃+* S) (f : B ≃+* C)

section

private theorem inverse_square
    (h : f.toRingHom.comp (algebraMap R B) = (algebraMap S C).comp σ.toRingHom) :
    f.symm.toRingHom.comp (algebraMap S C) = (algebraMap R B).comp σ.symm.toRingHom := by
  ext x
  apply f.injective
  change f (f.symm _) = _
  rw [f.apply_symm_apply]
  exact (congrArg (algebraMap S C) (σ.apply_symm_apply x).symm).trans
    (RingHom.congr_fun h (σ.symm x)).symm

private theorem inverse_apply
    (h : f.toRingHom.comp (algebraMap R B) = (algebraMap S C).comp σ.toRingHom)
    (g : f.symm.toRingHom.comp (algebraMap S C) = (algebraMap R B).comp σ.symm.toRingHom)
    {k : ℕ} (x : (deRhamComplex R B).X k) :
    (pull _ _ g).f k ((pull _ _ h).f k x) = x := by
  have hs : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id R :=
    RingHom.ext σ.symm_apply_apply
  have hf : f.symm.toRingHom.comp f.toRingHom = RingHom.id B :=
    RingHom.ext f.symm_apply_apply
  have hi : (RingHom.id B).comp (algebraMap R B) = (algebraMap R B).comp (RingHom.id R) := rfl
  exact (AmbientChange.pull_comp _ _ _ _ _ _ h g hi hs hf x).trans
    (AmbientChange.pull_id _ _ hi rfl rfl x)

end

/-- Compatible isomorphisms of coefficient and coordinate rings induce
an isomorphism via the specified ordinary pullback. -/
theorem pull_isIso (h : f.toRingHom.comp (algebraMap R B) =
    (algebraMap S C).comp σ.toRingHom) :
    IsIso (pull σ.toRingHom f.toRingHom h) := by
  have g := inverse_square σ f h
  suffices ∀ k, IsIso ((pull _ _ h).f k) from HomologicalComplex.Hom.isIso_of_components _
  intro k
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨Function.LeftInverse.injective (g := fun y ↦ (pull _ _ g).f k y)
      (fun x ↦ inverse_apply σ f h g x),
      fun y ↦ ⟨(pull _ _ g).f k y, inverse_apply σ.symm f.symm g h y⟩⟩

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
