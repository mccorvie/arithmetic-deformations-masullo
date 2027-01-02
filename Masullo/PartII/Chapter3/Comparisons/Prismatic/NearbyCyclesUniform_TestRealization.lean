module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TestPoint
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ValuedTest

/-!
# Valuation tests give actual continuous adic points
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

/-- Realize the specified integral test inside a valued field with
a distinguished point. This retains the original map on test rings
for amalgamation with a second chart. -/
theorem test_realization (hp : IsPseudoUniformizer (p : R))
    (h0 : (p : V) ≠ 0) (hn : ¬ IsUnit (p : V)) (t : P.plus →+* V) :
    ∃ (K : Type u) (_ : Field K) (_ : TopologicalSpace K) (_ : IsTopologicalRing K)
      (_ : IsHuberRing K) (Q : Huber.Pair K) (w : spa Q.plus) (d : V →+* Q.plus)
      (g : P.Hom Q), onPlus g = d.comp t ∧
      (∀ a b : V, w.val.toValuativeRel.vle (d a : K) (d b : K) ↔ b ∣ a) ∧
      TestPoint (P := P) (g.spaComap w) t := by
  obtain ⟨K, _, _, _, _, Q, w, d, hu, hb, hw⟩ := test_field p h0 hn
  obtain ⟨g, hg⟩ := (onPlus_bijective p P Q hp hu hb).2 (d.comp t)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, Q, w, d, g, hg, hw, ?_⟩
  intro a b
  rw [Huber.Pair.Hom.spaComap_val, comap_vle]
  change w.val.toValuativeRel.vle (onPlus g a : K) (onPlus g b : K) ↔ _
  rw [hg]
  exact hw _ _

theorem exists_test_point (hp : IsPseudoUniformizer (p : R))
    (h0 : (p : V) ≠ 0) (hn : ¬ IsUnit (p : V)) (t : P.plus →+* V) :
    ∃ v : spa P.plus, TestPoint (P := P) v t := by
  obtain ⟨_, _, _, _, _, _, w, _, g, _, _, h⟩ := test_realization p (P := P) hp h0 hn t
  exact ⟨g.spaComap w, h⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
