module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_LiftCompleted
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ChartMapsLift
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Comparison of chart maps with maps on the completed plus rings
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
    {A : Type u} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    {D : Type u} [CommRing D] [UniformSpace D] [IsTopologicalRing D] [IsHuberRing D]
    (p : ℕ) (P : Huber.Pair R) {Q : Huber.Pair U}
    {S : Huber.Pair A} {T : Huber.Pair B} {W : Huber.Pair C} {X : Huber.Pair D}

local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

/-- For a native standard étale chart, completing the plus rings gives
exactly the maps over the completed base. The comparison holds over a
specified base map, with no finite generation assumption on integral rings. -/
theorem chart_full (hp : IsPseudoUniformizer (p : R))
    (hs : IsPseudoUniformizer (p : A)) (hx : IsPseudoUniformizer (p : D))
    (hu : IsPseudoUniformizer (p : U)) (hb : IsBounded (Q.plus : Set U))
    [Algebra Cₚ(P.plus) U] [IsLocalization.Away (p : Cₚ(P.plus)) U]
    (hq : ∀ y : Cₚ(P.plus), algebraMap Cₚ(P.plus) U y ∈ Q.plus)
    (j : P.Hom Q) (hj : ∀ x : P.plus, j.toRingHom x =
      algebraMap Cₚ(P.plus) U (algebraMap P.plus _ x))
    (hj' : Function.Surjective j.spaComap)
    {a : S.Hom T} {b : T.Hom W} {c : W.Hom X}
    (ha : RationalLeg a) (he : b.IsFiniteEtale) (hc : RationalLeg c)
    (f : S.Hom P) (ψ : Cₚ(X.plus) →+* Cₚ(P.plus))
    (hw : ψ.comp (completed p (onPlus (c.comp (b.comp a)))) = completed p (onPlus f)) :
    ∃! k : X.Hom P, k.comp (c.comp (b.comp a)) = f ∧ completed p (onPlus k) = ψ := by
  let d := (algebraMap Cₚ(P.plus) U).codRestrict Q.plus hq
  have hreg : IsRegular (p : Cₚ(P.plus)) := by
    simpa only [map_natCast] using (plus_regular p P hp).adicCompletion
  have hi := (IsLocalization.Away.injective_iff_isRegular (S := U) (p : Cₚ(P.plus))).mpr hreg
  have hd : Function.Injective d := fun _ _ h => hi (congrArg Subtype.val h)
  have hdj : onPlus j = d.comp (algebraMap P.plus _) :=
    RingHom.ext fun x => Subtype.ext (hj x)
  have hl : LiftsAgainst j (c.comp (b.comp a)) := lift_chart p P hp j hj hj' ha he hc
  exact hl.completed_lift p hs hx hu hb d hd hdj f ψ hw

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
