module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PointTest
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points

/-!
# A common separated valuation test for points over a Tate base
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [IsHuberRing K]
    {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {P : Huber.Pair R} {Q : Huber.Pair K} {T : Huber.Pair B}

/-- Amalgamate over a Tate pair in the completed pushout first.
Taking the completed residue valuation of its common point then
retains both prescribed valuations and gives separation for p. -/
theorem point_amalgam (p : ℕ) (hp : IsPseudoUniformizer (p : R))
    (f : P.Hom Q) (g : P.Hom T) (x : spa Q.plus) (y : spa T.plus)
    (he : f.spaComap x = g.spaComap y) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (i : Q.plus →+* W) (j : T.plus →+* W),
      IsHausdorff (Ideal.span {(p : W)}) W ∧ i.comp (onPlus f) = j.comp (onPlus g) ∧
      (∀ a b : Q.plus, x.val.toValuativeRel.vle (a : K) (b : K) ↔ i b ∣ i a) ∧
      (∀ a b : T.plus, y.val.toValuativeRel.vle (a : B) (b : B) ↔ j b ∣ j a) := by
  have : IsTateRing R := { exists_isPseudoUniformizer := ⟨p, hp⟩ }
  have : IsAdicHom f.toRingHom := IsAdicHom.of_isTateRing f.continuous_toRingHom
  have : IsAdicHom g.toRingHom := IsAdicHom.of_isTateRing g.continuous_toRingHom
  obtain ⟨E, _, _, _, _, _, _, _, L, u, v, h, -⟩ := exists_isCompletedPushout f g
  obtain ⟨z, hu, hv⟩ := exists_spaPoint_of_isCompletedPushout h x y he
  have hE : IsPseudoUniformizer (p : E) := by
    simpa only [map_natCast] using hp.map (u.comp f).continuous_toRingHom
  obtain ⟨W, _, _, _, t, _, _, hw, ht⟩ := exists_point_test p (P := L) hE z
  refine ⟨W, inferInstance, inferInstance, inferInstance,
    t.comp (onPlus u), t.comp (onPlus v), hw, ?_, ?_, ?_⟩
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← onPlus_comp, ← onPlus_comp, h.condition]
  · intro a b
    rw [← hu, Huber.Pair.Hom.spaComap_val, comap_vle]
    exact ht (onPlus u a) (onPlus u b)
  · intro a b
    rw [← hv, Huber.Pair.Hom.spaComap_val, comap_vle]
    exact ht (onPlus v a) (onPlus v b)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
