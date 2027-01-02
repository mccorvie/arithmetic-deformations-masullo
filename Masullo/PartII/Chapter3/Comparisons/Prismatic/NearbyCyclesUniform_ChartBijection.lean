module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_OverMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ChartFull
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_UniformMap

/-!
# The completed integral Hom set for a standard étale target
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

/-- Over one fixed base, uniformization induces a bijection on morphisms
into any standard étale chart. It suffices to realize the generic fibre
of the completed plus ring of the source with its usual bounded plus
ring. Neither a lifting hypothesis nor a comparison of spectra is needed. -/
theorem chart_bijective (hp : IsPseudoUniformizer (p : R))
    (hs : IsPseudoUniformizer (p : A)) (hx : IsPseudoUniformizer (p : D))
    (hu : IsPseudoUniformizer (p : U)) (hb : IsBounded (Q.plus : Set U))
    [Algebra Cₚ(P.plus) U] [IsLocalization.Away (p : Cₚ(P.plus)) U]
    (hq : Q.plus = (algebraMap Cₚ(P.plus) U).range)
    {a : S.Hom T} {b : T.Hom W} {c : W.Hom X}
    (ha : RationalLeg a) (he : b.IsFiniteEtale) (hc : RationalLeg c)
    (f : S.Hom P) : Function.Bijective (overMap p f (c.comp (b.comp a))) := by
  obtain ⟨j, hj, hm⟩ := uniform_map p (P := P) hp hu hb hq
  have hq' (x : Cₚ(P.plus)) : algebraMap Cₚ(P.plus) U x ∈ Q.plus :=
    hq.symm ▸ RingHom.mem_range_self _ x
  apply overMap_bijective
  exact chart_full p P hp hs hx hu hb hq' j hj hm.surjective ha he hc f

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
