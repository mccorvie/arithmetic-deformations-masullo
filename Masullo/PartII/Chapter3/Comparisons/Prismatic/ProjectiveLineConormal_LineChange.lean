module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# The projective line over isomorphic rings

Complete, §II.3.8.1, p. 206 (setup). An isomorphism `e : T ≅ T'` of rings gives an isomorphism of the
projective lines over `T'` and `T`, compatible with the structure maps.
-/

public section
noncomputable section

namespace Masullo.ADIV.LineConormal

open CategoryTheory AlgebraicGeometry HomogeneousIdeal
open Masullo.ADIV.PrimeComparison

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {T T' : Type u} [CommRing T] [CommRing T']

local notation "gr(" R ")" => MvPolynomial.homogeneousSubmodule (Fin 2) R

/-- The change of coefficients of the homogeneous coordinate ring. -/
private def coordMap (φ : T →+* T') : gr(T) →+*ᵍ gr(T') where
  __ := MvPolynomial.map φ
  map_mem h := MvPolynomial.IsHomogeneous.map h φ

private theorem coordMap_apply (φ : T →+* T') (x : MvPolynomial (Fin 2) T) :
    coordMap φ x = MvPolynomial.map φ x := by rfl

private theorem coordMap_irrelevant (e : T ≃+* T') :
    irrelevant gr(T') ≤ (irrelevant gr(T)).map (coordMap e.toRingHom) := by
  refine toIdeal_le_toIdeal_iff.mp ((toIdeal_irrelevant_le _).mpr fun i hi x hx => ?_)
  have h : coordMap e.toRingHom (MvPolynomial.map e.symm.toRingHom x) = x := by
    rw [coordMap_apply, MvPolynomial.map_map]
    exact (congrArg (fun φ => MvPolynomial.map φ x) (RingEquiv.toRingHom_comp_symm_toRingHom e)).trans
      (MvPolynomial.map_id x)
  rw [← h]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem _ hi (MvPolynomial.IsHomogeneous.map hx _))

private theorem coordMap_comp_symm (e : T ≃+* T') :
    (coordMap e.toRingHom).comp (coordMap e.symm.toRingHom) = .id gr(T') := by
  refine DFunLike.ext _ _ fun x => ?_
  change MvPolynomial.map e.toRingHom (MvPolynomial.map e.symm.toRingHom x) = x
  rw [MvPolynomial.map_map]
  exact (congrArg (fun φ => MvPolynomial.map φ x) (RingEquiv.toRingHom_comp_symm_toRingHom e)).trans
    (MvPolynomial.map_id x)

private theorem map_eq_id (f : gr(T) →+*ᵍ gr(T)) (hf : irrelevant gr(T) ≤ (irrelevant gr(T)).map f)
    (h : f = .id _) : Proj.map f hf = 𝟙 _ := by
  subst h
  exact Proj.map_id

private theorem map_symm (e : T ≃+* T') :
    Proj.map (coordMap e.toRingHom) (coordMap_irrelevant e) ≫
      Proj.map (coordMap e.symm.toRingHom) (coordMap_irrelevant e.symm) = 𝟙 _ :=
  (Proj.map_comp _ _ _ _).symm.trans (map_eq_id _ _ (coordMap_comp_symm e))

/-- Paper: Complete, §II.3.8.1, p. 206 (setup). The isomorphism of projective lines given by an
isomorphism of rings. -/
def lineIso (e : T ≃+* T') : Proj gr(T') ≅ Proj gr(T) where
  hom := Proj.map (coordMap e.toRingHom) (coordMap_irrelevant e)
  inv := Proj.map (coordMap e.symm.toRingHom) (coordMap_irrelevant e.symm)
  hom_inv_id := map_symm e
  inv_hom_id := map_symm e.symm

private theorem chart_structure {i : ℕ} (f : MvPolynomial (Fin 2) T) (hf : f ∈ gr(T) i) (hi : 0 < i) :
    Proj.awayι gr(T) f hf hi ≫ projectiveLineMap T = Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom gr(T) (.powers f)).comp (algebraMap T (gr(T) 0)))) := by
  refine (Proj.awayι_toSpecZero_assoc gr(T) f hf hi _).trans ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem chart_scalars (e : T ≃+* T') (f : MvPolynomial (Fin 2) T) :
    (HomogeneousLocalization.Away.map (coordMap e.toRingHom) f).comp
        ((HomogeneousLocalization.fromZeroRingHom gr(T) (.powers f)).comp (algebraMap T (gr(T) 0))) =
      ((HomogeneousLocalization.fromZeroRingHom gr(T') (.powers (coordMap e.toRingHom f))).comp
        (algebraMap T' (gr(T') 0))).comp e.toRingHom := by
  refine RingHom.ext fun t => HomogeneousLocalization.val_injective _ ?_
  have h : coordMap e.toRingHom (MvPolynomial.C t) = MvPolynomial.C (e t) := MvPolynomial.map_C _ _
  have h₁ : coordMap e.toRingHom 1 = 1 := map_one (MvPolynomial.map e.toRingHom)
  change Localization.mk (coordMap e.toRingHom (MvPolynomial.C t))
      ⟨coordMap e.toRingHom 1, _⟩ = Localization.mk (MvPolynomial.C (e t)) ⟨1, _⟩
  exact congrArg₂ Localization.mk h (Subtype.ext h₁)

/-- The isomorphism of projective lines is compatible with the structure maps. -/
theorem lineIso_structure (e : T ≃+* T') : (lineIso e).hom ≫ projectiveLineMap T =
    projectiveLineMap T' ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
  refine (Proj.mapAffineOpenCover _ (coordMap_irrelevant e)).openCover.hom_ext _ _ fun s => ?_
  have h₁ := chart_structure s.2.val s.2.property s.1.property
  have h₂ := chart_structure _ (GradedFunLike.map_mem (coordMap e.toRingHom) s.2.property) s.1.property
  refine (Proj.awayι_comp_map_assoc _ (coordMap_irrelevant e) s.1.property _ s.2.property _).trans ?_
  refine (congrArg (_ ≫ ·) h₁).trans (Eq.trans ?_ ((congrArg (· ≫ Spec.map _) h₂).symm.trans
    (Category.assoc _ _ _)))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    chart_scalars]

/-- The isomorphism of projective lines is given by the change of coefficients. -/
theorem lineIso_hom (e : T ≃+* T') : ∃ (φ : gr(T) →+*ᵍ gr(T'))
    (_ : ∀ x : MvPolynomial (Fin 2) T, φ x = MvPolynomial.map e.toRingHom x)
    (h : irrelevant gr(T') ≤ (irrelevant gr(T)).map φ), (lineIso e).hom = Proj.map φ h :=
  ⟨coordMap e.toRingHom, coordMap_apply _, coordMap_irrelevant e, rfl⟩

end Masullo.ADIV.LineConormal
