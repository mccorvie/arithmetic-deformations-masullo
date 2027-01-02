module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PointAmalgam
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TestRealization

/-!
# Point lifting is equivalent to extending the specified valuation test
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum

variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {P : Huber.Pair R}
variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    (p : ℕ) [IsHausdorff (Ideal.span {(p : V)}) V]
variable {B : Type u} [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {T : Huber.Pair B}

/-- Test lifting the given point along one chart map. In the forward
direction the extension contains the original test ring, even if the
point was initially represented using a proper valued field extension. -/
theorem point_lift_iff (hp : IsPseudoUniformizer (p : R)) (h0 : (p : V) ≠ 0)
    (hn : ¬ IsUnit (p : V)) (t : P.plus →+* V)
    (x : spa P.plus) (hx : TestPoint (P := P) x t) (f : P.Hom T) :
    (∃ y : spa T.plus, f.spaComap y = x) ↔
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (e : V →+* W) (s : T.plus →+* W), Function.Injective e ∧
      IsLocalHom e ∧ IsHausdorff (Ideal.span {(p : W)}) W ∧ s.comp (onPlus f) = e.comp t := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨K, _, _, _, _, Q, w, d, g, hg, hw, ht⟩ :=
      test_realization p (P := P) hp h0 hn t
    have he := (ht.unique p hp hx).trans hy.symm
    obtain ⟨W, _, _, _, i, j, hs, hj, hi, -⟩ := point_amalgam p hp g f w y he
    obtain ⟨hinj, hl⟩ := local_injection (i.comp d) fun a b =>
      (hi (d b) (d a)).symm.trans (hw b a)
    refine ⟨W, inferInstance, inferInstance, inferInstance, i.comp d, j, hinj, hl, hs, ?_⟩
    rw [← hj, hg, RingHom.comp_assoc]
  · rintro ⟨W, _, _, _, e, s, hi, hl, hw, hs⟩
    have hp' : IsPseudoUniformizer (p : B) := by
      simpa only [map_natCast] using hp.map f.continuous_toRingHom
    have he : (p : W) ≠ 0 := fun h => h0 (hi (by rw [map_natCast, map_zero, h]))
    have hne : ¬ IsUnit (p : W) := fun h =>
      hn (hl.map_nonunit _ (by rw [map_natCast]; exact h))
    obtain ⟨y, hy⟩ := exists_test_point p (P := T) hp' he hne s
    have hy' := hy.comap f
    rw [hs] at hy'
    exact ⟨y, hy'.unique p hp (hx.extend e hi hl)⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
