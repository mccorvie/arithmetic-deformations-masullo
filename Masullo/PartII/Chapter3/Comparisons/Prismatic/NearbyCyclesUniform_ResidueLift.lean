module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ExtendUniform
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
import TauCeti.RingTheory.Huber.ValuedField

/-!
# Valuations of all ranks lift to the uniformization
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum

variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [UniformSpace U] [IsTopologicalRing U] [IsHuberRing U]
    {P : Huber.Pair R} {Q : Huber.Pair U}
    (p : ℕ)
local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

/-- Lift the given valuation using its completed residue field, with
its full valuation subring. There is no restriction to rank one. -/
theorem spa_surjective (hp : IsPseudoUniformizer (p : R))
    (hu : IsPseudoUniformizer (p : U)) (e : Cₚ(P.plus) ≃+* Q.plus)
    (j : P.Hom Q) (hj : onPlus j = e.toRingHom.comp (algebraMap P.plus _)) :
    Function.Surjective j.spaComap := by
  have : IsTateRing R := { exists_isPseudoUniformizer := ⟨p, hp⟩ }
  intro x
  have hv := ((mem_spa_iff _ _).mp x.property).1
  have := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion hv
  have hb : IsBounded ((residueFieldCompletionPair x.val).plus :
      Set (residueFieldValuation x.val).Completion) := by
    rw [residueFieldCompletionPair_plus]
    exact isBounded_valuationSubring _
  obtain ⟨k, hk, -⟩ := extend_uniform p hp hu e j hj hb (residueFieldCompletionHom P x)
  refine ⟨k.spaComap (residueFieldCompletionPoint x.val), ?_⟩
  rw [← Function.comp_apply (f := j.spaComap), ← Huber.Pair.Hom.spaComap_comp, hk]
  exact residueFieldCompletionHom_spaComap_point P x

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
