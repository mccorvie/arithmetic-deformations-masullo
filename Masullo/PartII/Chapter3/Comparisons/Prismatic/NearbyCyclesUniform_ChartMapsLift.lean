module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_RationalLifting
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_HuberMaps

/-!
# Unique lifting of morphisms to standard étale charts
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsHuberRing R]
    [CompleteSpace R] [T0Space R]
    {U : Type u} [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U] [IsHuberRing U]
    [CompleteSpace U] [T0Space U]
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    {D : Type u} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
    (p : ℕ) (P : Huber.Pair R) {Q : Huber.Pair U}
    {S : Huber.Pair A} {T : Huber.Pair B} {W : Huber.Pair C} {X : Huber.Pair D}

local notation "V" => AdicCompletion (Ideal.span {(p : P.plus)}) P.plus

/-- A map into a rational–finite étale–rational chart lifts uniquely
over its original base map along the completion of integral elements.
Only surjectivity on points is needed on the two rational legs. -/
theorem lift_chart (hp : IsPseudoUniformizer (p : R))
    [Algebra (V) U] [IsLocalization.Away (p : V) U]
    (j : P.Hom Q) (hj : ∀ x : P.plus, j.toRingHom x =
      algebraMap (V) U (algebraMap P.plus (V) x))
    (hs : Function.Surjective j.spaComap)
    {a : S.Hom T} {b : T.Hom W} {c : W.Hom X}
    (ha : RationalLeg a) (hb : b.IsFiniteEtale) (hc : RationalLeg c)
    (f : S.Hom P) (g : X.Hom Q) (h : g.comp (c.comp (b.comp a)) = j.comp f) :
    ∃! k : X.Hom P, k.comp (c.comp (b.comp a)) = f ∧ j.comp k = g := by
  have he : LiftsAgainst j b := lift_finite_etale p P hp j hj hb
  exact ((hc.lifts hs).comp (he.comp (ha.lifts hs))) f g h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
