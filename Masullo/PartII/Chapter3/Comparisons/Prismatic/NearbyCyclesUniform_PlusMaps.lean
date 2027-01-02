module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Continuous
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompletePlus

/-!
# Maps of integral elements determine maps into a bounded plus ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
section
variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [TopologicalSpace U] [IsTopologicalRing U] [IsHuberRing U]
    {P : Huber.Pair R} {Q : Huber.Pair U}

/-- The map on integral elements of a morphism of Huber pairs. -/
@[expose] def onPlus (f : P.Hom Q) : P.plus →+* Q.plus :=
  (f.toRingHom.comp P.plus.subtype).codRestrict Q.plus fun x => f.map_mem_plus x x.property

theorem onPlus_comp {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] {S : Huber.Pair A}
    (g : Q.Hom S) (f : P.Hom Q) : onPlus (g.comp f) = (onPlus g).comp (onPlus f) := by
  refine RingHom.ext fun x => Subtype.ext ?_
  exact DFunLike.congr_fun (Huber.Pair.Hom.toRingHom_comp g f) (x : R)

end

variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [TopologicalSpace U] [IsTopologicalRing U] [IsHuberRing U]
    (p : ℕ) (P : Huber.Pair R) (Q : Huber.Pair U)

theorem onPlus_injective (hp : IsPseudoUniformizer (p : R)) :
    Function.Injective (onPlus (P := P) (Q := Q)) := by
  have := plus_away p P hp
  intro f g h
  apply Huber.Pair.Hom.ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : P.plus))
  exact RingHom.ext fun x => congrArg (fun u : Q.plus => (u : U)) (DFunLike.congr_fun h x)

/-- For a target with bounded integral elements, every map of integral
rings determines a unique continuous map of Huber pairs. -/
theorem onPlus_bijective (hp : IsPseudoUniformizer (p : R)) (hu : IsPseudoUniformizer (p : U))
    (hb : IsBounded (Q.plus : Set U)) :
    Function.Bijective (onPlus (P := P) (Q := Q)) := by
  have := plus_away p P hp
  refine ⟨onPlus_injective p P Q hp, ?_⟩
  intro d
  let g := Q.plus.subtype.comp d
  have hg : IsUnit (g (p : P.plus)) := by rw [map_natCast]; exact hu.isUnit
  let f : R →+* U := IsLocalization.Away.lift (p : P.plus) hg
  have hf (x : P.plus) : f x = d x := IsLocalization.Away.lift_eq _ hg x
  have hc (x) (hx : x ∈ P.plus) : f x ∈ Q.plus := by
    change f (⟨x, hx⟩ : P.plus) ∈ Q.plus
    rw [hf]
    exact Subtype.property _
  refine ⟨⟨f, continuous_of_plus p P Q hp hu hb f hc, hc⟩, ?_⟩
  exact RingHom.ext fun x => Subtype.ext (hf x)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
