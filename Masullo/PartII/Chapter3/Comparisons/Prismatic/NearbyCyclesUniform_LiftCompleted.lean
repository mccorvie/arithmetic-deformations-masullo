module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PlusMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompleteHom
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ChartLifting

/-!
# Full faithfulness over a fixed chart base from the diagonal property
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [TopologicalSpace U] [IsTopologicalRing U] [IsHuberRing U]
    {A : Type u} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {B : Type u} [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {P : Huber.Pair R} {Q : Huber.Pair U} {S : Huber.Pair A} {T : Huber.Pair B}
    (p : ℕ)

local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

/-- A diagonal filler at the level of pairs gives a map of native
charts with prescribed completed map, and equality can be tested there. -/
theorem LiftsAgainst.completed_lift (hs : IsPseudoUniformizer (p : A))
    (ht : IsPseudoUniformizer (p : B)) (hu : IsPseudoUniformizer (p : U))
    (hb : IsBounded (Q.plus : Set U))
    {j : P.Hom Q} (d : Cₚ(P.plus) →+* Q.plus) (hd : Function.Injective d)
    (hj : onPlus j = d.comp (algebraMap P.plus _))
    {a : S.Hom T} (ha : LiftsAgainst j a)
    (f : S.Hom P) (ψ : Cₚ(T.plus) →+* Cₚ(P.plus))
    (he : ψ.comp (completed p (onPlus a)) = completed p (onPlus f)) :
    ∃! k : T.Hom P, k.comp a = f ∧ completed p (onPlus k) = ψ := by
  obtain ⟨g, hg⟩ := (onPlus_bijective p T Q ht hu hb).2
    (d.comp (ψ.comp (algebraMap T.plus _)))
  have h : g.comp a = j.comp f := by
    apply onPlus_injective p S Q hs
    rw [onPlus_comp, onPlus_comp, hg, hj]
    refine RingHom.ext fun x => ?_
    have hx := DFunLike.congr_fun he (algebraMap S.plus _ x)
    simp only [RingHom.comp_apply, completed_apply] at hx
    simp only [RingHom.comp_apply, hx]
  have hiff (k : T.Hom P) : j.comp k = g ↔ completed p (onPlus k) = ψ := by
    rw [(onPlus_injective p T Q ht).eq_iff.symm, onPlus_comp, hj, hg]
    constructor
    · intro h₀
      apply completed_ext
      intro t
      rw [completed_apply]
      exact hd (DFunLike.congr_fun h₀ t)
    · intro h₀
      apply RingHom.ext
      intro t
      simp only [RingHom.comp_apply, ← h₀, completed_apply]
  obtain ⟨k, ⟨hk, hk'⟩, hku⟩ := ha f g h
  exact ⟨k, ⟨hk, (hiff k).mp hk'⟩, fun l hl => hku l ⟨hl.1, (hiff l).mpr hl.2⟩⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
