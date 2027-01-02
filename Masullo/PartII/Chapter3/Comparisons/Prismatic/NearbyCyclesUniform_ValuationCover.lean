module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PointLift

/-!
# Joint surjectivity and the valuation tests of the generic fibre
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum

variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {P : Huber.Pair R}

/-- The separated test used for the precoverage of the analytic basis
is equivalent to joint surjectivity on continuous valuations of all ranks.
The family may have an arbitrary index universe, and may be empty. -/
theorem joint_iff_tests (p : ℕ) (hp : IsPseudoUniformizer (p : R))
    {ι : Type*} {B : ι → Type u} [∀ i, CommRing (B i)]
    [∀ i, UniformSpace (B i)] [∀ i, IsTopologicalRing (B i)] [∀ i, IsHuberRing (B i)]
    {T : ∀ i, Huber.Pair (B i)} (f : ∀ i, P.Hom (T i)) :
    (∀ x : spa P.plus, ∃ i, ∃ y : spa (T i).plus, (f i).spaComap y = x) ↔
    (∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V],
      (p : V) ≠ 0 → ¬ IsUnit (p : V) → IsHausdorff (Ideal.span {(p : V)}) V →
        ∀ t : P.plus →+* V, ∃ i, ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W)
          (_ : ValuationRing W) (e : V →+* W) (s : (T i).plus →+* W),
          Function.Injective e ∧ IsLocalHom e ∧ IsHausdorff (Ideal.span {(p : W)}) W ∧
            s.comp (onPlus (f i)) = e.comp t) := by
  constructor
  · intro h V _ _ _ h0 hn hv t
    obtain ⟨x, hx⟩ := exists_test_point p (P := P) hp h0 hn t
    obtain ⟨i, hi⟩ := h x
    exact ⟨i, (point_lift_iff p hp h0 hn t x hx (f i)).mp hi⟩
  · intro h x
    obtain ⟨V, _, _, _, t, h0, hn, hv, hx⟩ := exists_point_test p (P := P) hp x
    obtain ⟨i, hi⟩ := h V h0 hn hv t
    exact ⟨i, (point_lift_iff p hp h0 hn t x hx (f i)).mpr hi⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
