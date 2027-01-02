module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Affine neighbourhoods of a local point in an étale pullback
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open TensorProduct

universe u

open AlgebraicGeometry CategoryTheory Category Limits

variable {A W : Type u} [CommRing A] [CommRing W] [IsLocalRing W]
    {X Y : Scheme.{u}}

/-- Map from a local spectrum into an affine open containing its centre. -/
theorem point_affine (y : Spec (CommRingCat.of W) ⟶ Y) :
    ∃ (B : CommRingCat.{u}) (g : Spec B ⟶ Y) (_ : IsOpenImmersion g)
      (t : Spec (CommRingCat.of W) ⟶ Spec B), t ≫ g = y := by
  let U := Y.affineOpenCover
  obtain ⟨i, z, hz⟩ := U.openCover.exists_eq (y (IsLocalRing.closedPoint W))
  have : IsOpenImmersion (U.f i) := U.map_prop i
  have h : Set.range y ⊆ Set.range (U.f i) := by
    rintro _ ⟨x, rfl⟩
    exact (IsLocalRing.specializes_closedPoint (show PrimeSpectrum W from x)).mem_open
      ((IsOpenImmersion.isOpen_range (U.f i)).preimage y.continuous) ⟨z, hz⟩
  exact ⟨U.X i, U.f i, inferInstance, _, IsOpenImmersion.lift_fac _ _ h⟩

/-- A pointed étale chart after pulling back to the specified affine. -/
theorem pointed_etale (v : Y ⟶ X) [Etale v] (j : Spec (CommRingCat.of A) ⟶ X)
    (x : A →+* W) (y : Spec (CommRingCat.of W) ⟶ Y)
    (h : y ≫ v = Spec.map (CommRingCat.ofHom x) ≫ j) :
    ∃ (B : CommRingCat.{u}) (i : A →+* B) (t : B →+* W) (g : Spec B ⟶ Y),
      i.Etale ∧ t.comp i = x ∧ g ≫ v = Spec.map (CommRingCat.ofHom i) ≫ j ∧
      Spec.map (CommRingCat.ofHom t) ≫ g = y := by
  let l := pullback.lift (Spec.map (CommRingCat.ofHom x)) y h.symm
  obtain ⟨B, a, ha, b, hb⟩ := point_affine l
  have he : Etale (a ≫ pullback.fst j v) := inferInstance
  obtain ⟨i, hi⟩ := Spec.map_surjective (a ≫ pullback.fst j v)
  obtain ⟨t, ht⟩ := Spec.map_surjective b
  rw [← hi] at he
  refine ⟨B, i.hom, t.hom, a ≫ pullback.snd j v, ?_, ?_, ?_, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Etale.{u})).mp he
  · have e : Spec.map (i ≫ t) = Spec.map (CommRingCat.ofHom x) := by
      rw [Spec.map_comp, ht, hi, ← assoc, hb]
      exact pullback.lift_fst _ _ _
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  · change _ = Spec.map i ≫ j
    rw [hi, assoc, assoc, pullback.condition]
  · change Spec.map t ≫ _ = _
    rw [ht, ← assoc, hb]
    exact pullback.lift_snd _ _ _

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
