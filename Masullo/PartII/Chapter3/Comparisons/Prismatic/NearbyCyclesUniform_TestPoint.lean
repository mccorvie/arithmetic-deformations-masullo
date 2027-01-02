module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PlusMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TestDivisibility
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompletePlus

/-!
# Recovering a point of the adic spectrum from an integral valuation test
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum

variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {P : Huber.Pair R} {V : Type u} [CommRing V]

/-- On integral elements the entire valuative relation of the point
is read off from divisibility in the given test. -/
@[expose] def TestPoint (v : spa P.plus) (t : P.plus →+* V) : Prop :=
  ∀ a b : P.plus, v.val.toValuativeRel.vle (a : R) (b : R) ↔ t b ∣ t a

theorem TestPoint.unique (p : ℕ) (hp : IsPseudoUniformizer (p : R))
    {v w : spa P.plus} {t : P.plus →+* V} (h : TestPoint (P := P) v t)
    (h' : TestPoint (P := P) w t) : v = w := by
  have := plus_away p P hp
  apply Subtype.ext
  apply localization_comap_injective (Submonoid.powers (p : P.plus)) R
  refine ValuationSpectrum.ext' fun a b => ?_
  rw [comap_vle, comap_vle]
  exact (h a b).trans (h' a b).symm

theorem TestPoint.comap {A : Type u} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {S : Huber.Pair A} {v : spa P.plus} {t : P.plus →+* V}
    (h : TestPoint (P := P) v t) (a : S.Hom P) :
    TestPoint (P := S) (a.spaComap v) (t.comp (onPlus a)) := by
  intro x y
  rw [Huber.Pair.Hom.spaComap_val, ValuationSpectrum.comap_vle]
  exact h (onPlus a x) (onPlus a y)

theorem TestPoint.extend [IsDomain V] [ValuationRing V]
    {W : Type u} [CommRing W] [IsDomain W] {v : spa P.plus} {t : P.plus →+* V}
    (h : TestPoint (P := P) v t) (e : V →+* W) (hi : Function.Injective e) (hl : IsLocalHom e) :
    TestPoint (P := P) v (e.comp t) :=
  fun a b => (h a b).trans (test_divisibility e hi hl _ _).symm

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
