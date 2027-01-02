module

public import Mathlib.RingTheory.AdjoinRoot
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CloseGenerator
import Mathlib.RingTheory.OrzechProperty

/-!
# The algebra map arising from a nearby monogenic presentation
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial AdjoinRoot

variable {V : Type u} [CommRing V] (p : ℕ) {P Q : V[X]}

/-- A root near the old generator presents the same integral algebra.
The equal-degree condition makes the surjection bijective even with
zero divisors, without any nonzero rank assumption. -/
theorem close_presentation (hp : (p : V) ∈ Ring.jacobson V)
    (hP : P.Monic) (hQ : Q.Monic) (hn : Q.natDegree = P.natDegree)
    (b : AdjoinRoot P) (hb : aeval b Q = 0) (he : (p : AdjoinRoot P) ∣ b - root P) :
    ∃ e : AdjoinRoot Q ≃ₐ[V] AdjoinRoot P, e (root Q) = b := by
  have : Module.Finite V (AdjoinRoot P) := hP.finite_adjoinRoot
  let f := liftAlgHom Q (Algebra.ofId V (AdjoinRoot P)) b hb
  have h : f (root Q) = b := liftAlgHom_root _ _ _ _
  have ha : Function.Surjective (aeval (R := V) (root P)) := by
    intro x
    obtain ⟨G, rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨G, by rw [aeval_eq]⟩
  have hs := surjective_of_close_generator p hp f (root P) ha (root Q) (by rwa [h])
  let L := (powerBasis' hQ).basis.equiv (powerBasis' hP).basis (finCongr hn)
  have hi := OrzechProperty.injective_of_surjective_of_injective
    L.toLinearMap f.toLinearMap L.injective hs
  exact ⟨AlgEquiv.ofBijective f ⟨hi, hs⟩, h⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
