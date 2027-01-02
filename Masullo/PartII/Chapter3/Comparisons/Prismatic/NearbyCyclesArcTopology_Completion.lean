module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCompletion
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Families
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_RankOne
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The completion map is a punctured arc cover

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

Each rank-one test extends to a complete one, and a map to a complete ring extends over the
completion of its source. So `R → R^` is a cover at `p`, and the members of a covering family may be
replaced by their completions (`JointArc.complete`).
-/

public section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Masullo.ADIV.Interpolation.NearbyCycles.Completed

universe u

variable (p : ℕ)

/-- A ring map to a `p`-adically complete ring extends over the completion of the source. -/
theorem exists_completion_lift {A V : Type u} [CommRing A] [CommRing V]
    (hV : IsAdicComplete (Ideal.span {(p : V)}) V) (φ : A →+* V) :
    ∃ ψ : AdicCompletion (Ideal.span {(p : A)}) A →+* V, ψ.comp (algebraMap A _) = φ := by
  let e := (AdicCompletion.ofAlgEquiv (Ideal.span {(p : V)})).toRingEquiv
  refine ⟨e.symm.toRingHom.comp (adicHom φ (map_natCast φ p)), RingHom.ext fun x ↦ ?_⟩
  change e.symm (adicHom φ (map_natCast φ p) (algebraMap A _ x)) = φ x
  rw [adicHom_of]
  exact e.symm_apply_apply (φ x)

/-- The map to the `p`-adic completion is a cover at `p`. -/
theorem completion_isArcAt (A : Type u) [CommRing A] :
    IsArcAt p (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A)) := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨O, _, _, _, _, a, ha, hal, -, -, hc⟩ := exists_complete p hn hu
  obtain ⟨ψ, hψ⟩ := exists_completion_lift p hc (a.comp φ)
  exact ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, a, ψ, ha, hal, hψ⟩

variable {p}

/-- The members of a joint cover may be completed. -/
theorem JointArc.complete {R : Type u} [CommRing R] {ι : Type*} {S : ι → Type u}
    [∀ i, CommRing (S i)] {f : ∀ i, R →+* S i} (hf : JointArc p f) :
    JointArc p fun i ↦ (algebraMap (S i) (AdicCompletion (Ideal.span {(p : S i)}) (S i))).comp
      (f i) := by
  refine (hf.bind (κ := fun _ ↦ Unit) (g := fun i _ ↦ algebraMap (S i) _)
    fun i ↦ (jointArc_single _).mpr (completion_isArcAt p (S i))).of_factor fun x ↦ ?_
  exact ⟨x.1, RingHom.id _, rfl⟩

end Masullo.Foundations.PrismaticSite.ArcTopology
