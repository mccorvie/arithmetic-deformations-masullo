module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PlusMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompleteHom

/-!
# The universal mapping property of uniformization
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [UniformSpace U] [IsTopologicalRing U] [IsHuberRing U]
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsHuberRing A]
    [CompleteSpace A] [T0Space A]
    {P : Huber.Pair R} {Q : Huber.Pair U} {T : Huber.Pair A}
    (p : ℕ)
local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

/-- The map into a bounded pair is specified on the original
integral elements by the completion map. -/
theorem exists_completion_map (hp : IsPseudoUniformizer (p : R))
    (hu : IsPseudoUniformizer (p : U)) (hb : IsBounded (Q.plus : Set U))
    (e : Cₚ(P.plus) ≃+* Q.plus) :
    ∃! j : P.Hom Q, onPlus j = e.toRingHom.comp (algebraMap P.plus _) := by
  obtain ⟨hj, hs⟩ := onPlus_bijective p P Q hp hu hb
  obtain ⟨j, he⟩ := hs (e.toRingHom.comp (algebraMap P.plus _))
  exact ⟨j, he, fun _ ht => hj (ht.trans he.symm)⟩

/-- The completion map is initial for maps to complete Tate pairs
with bounded integral elements, including completed residue fields. -/
theorem extend_uniform (hp : IsPseudoUniformizer (p : R))
    (hu : IsPseudoUniformizer (p : U)) (e : Cₚ(P.plus) ≃+* Q.plus)
    (j : P.Hom Q) (hj : onPlus j = e.toRingHom.comp (algebraMap P.plus _))
    (hb : IsBounded (T.plus : Set A)) (f : P.Hom T) :
    ∃! k : Q.Hom T, k.comp j = f := by
  have ht : IsPseudoUniformizer (p : A) := by
    simpa only [map_natCast] using hp.map f.continuous_toRingHom
  have hplus : IsPseudoUniformizer ((p : T.plus) : A) := by
    simpa only [Subring.coe_natCast] using ht
  have := T.plus.isAdicComplete_span_singleton T.isRingOfIntegralElements.isOpen hb _ hplus
  have hi : (Ideal.span {(p : P.plus)}).map (onPlus f) ≤ Ideal.span {(p : T.plus)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let l := AdicCompletion.liftOfComplete _ hi
  obtain ⟨k, hk⟩ := (onPlus_bijective p Q T hu ht hb).2 (l.comp e.symm.toRingHom)
  have hf (m : Q.Hom T) : m.comp j = f ↔ (onPlus m).comp e.toRingHom = l := by
    rw [(onPlus_injective p P T hp).eq_iff.symm, onPlus_comp, hj, ← RingHom.comp_assoc]
    constructor
    · intro h
      apply AdicCompletion.liftOfComplete_unique (Submodule.fg_span_singleton _) _ hi _ h
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, h]
      exact hi
    · intro h
      rw [h]
      exact RingHom.ext (AdicCompletion.liftOfComplete_algebraMap _ hi)
  have hke : (onPlus k).comp e.toRingHom = l := by
    rw [hk]
    exact RingHom.ext fun x => congrArg l (e.symm_apply_apply x)
  refine ⟨k, (hf k).mpr hke, fun m hm => onPlus_injective p Q T hu ?_⟩
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun (((hf m).mp hm).trans hke.symm) y

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
