module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_SpaHomeomorph
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompletePlus
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# The canonical continuous map to the generic fibre of the completed plus ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [UniformSpace U] [IsTopologicalRing U] [IsHuberRing U]
    {P : Huber.Pair R} {Q : Huber.Pair U}
    (p : ℕ)
local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

/-- If the target is the generic fibre of the p-adic completion
of the integral elements, the map of pairs exists, has the prescribed
restriction, and induces a homeomorphism on adic spectra. -/
theorem uniform_map (hp : IsPseudoUniformizer (p : R))
    (hu : IsPseudoUniformizer (p : U)) (hb : IsBounded (Q.plus : Set U))
    [Algebra Cₚ(P.plus) U] [IsLocalization.Away (p : Cₚ(P.plus)) U]
    (hq : Q.plus = (algebraMap Cₚ(P.plus) U).range) :
    ∃ j : P.Hom Q, (∀ x : P.plus, j.toRingHom x =
      algebraMap Cₚ(P.plus) U (algebraMap P.plus _ x)) ∧ IsHomeomorph j.spaComap := by
  have hreg : IsRegular (p : Cₚ(P.plus)) := by
    simpa only [map_natCast] using (plus_regular p P hp).adicCompletion
  have hi := (IsLocalization.Away.injective_iff_isRegular (S := U) (p : Cₚ(P.plus))).mpr hreg
  let d := (algebraMap Cₚ(P.plus) U).codRestrict Q.plus
    (fun x => hq.symm ▸ RingHom.mem_range_self _ x)
  have hd : Function.Bijective d := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
    intro y
    have hy : (y : U) ∈ (algebraMap Cₚ(P.plus) U).range :=
      (show Q.plus ≤ (algebraMap Cₚ(P.plus) U).range from hq.le) y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let e := RingEquiv.ofBijective d hd
  obtain ⟨j, hj, -⟩ := exists_completion_map p hp hu hb e
  exact ⟨j, fun x => congrArg Subtype.val (DFunLike.congr_fun hj x),
    spa_homeomorph p hp hu e j hj hb⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
