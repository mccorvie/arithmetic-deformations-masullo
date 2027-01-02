module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateEtaleReduction_Sections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceThickening

/-!
# Étale maps lift through each formal step

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. A reduction of the source is a surjective closed immersion. Apply topological invariance to the target at the next precision.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry
open TauCeti Masullo.Foundations.PrismaticSite ContinuousForms

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  {V W : FormalEt Y}

theorem universal_step (X : PadicFormalTarget P) (n : ℕ) :
    UniversalHomeomorphism (X.step n) := by
  have h : IsClosedImmersion (baseStep P n) := by
    unfold baseStep
    apply IsClosedImmersion.spec_of_surjective
    let I := Ideal.span {(p : P.obj.carrier ⧸ P.obj.prism.ideal)}
    exact Ideal.Quotient.factor_surjective
      (show I ^ (n + 1 + 1) ≤ I ^ (n + 1) from Ideal.pow_le_pow_right (Nat.le_succ _))
  have : IsClosedImmersion (X.step n) := MorphismProperty.of_isPullback (X.cartesian n).flip h
  exact Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective _ (step_surjective X n)

/-- Lift uniquely over the base while retaining the given restriction. -/
theorem lift_precision (n : ℕ) (g : V.obj.level n ⟶ W.obj.level n)
    (hg : g ≫ W.hom.app n = V.hom.app n) :
    ∃! k : V.obj.level (n+1) ⟶ W.obj.level (n+1),
      k ≫ W.hom.app (n+1) = V.hom.app (n+1) ∧ V.obj.step n ≫ k = g ≫ W.obj.step n := by
  have := universal_step V.obj n
  have : Etale (W.hom.app (n+1)) := W.etale _
  apply etaleLift_unique
  rw [Category.assoc, W.hom.naturality n, ← Category.assoc, hg, V.hom.naturality n]

end Masullo.ADIV.PrimeComparison.HodgeTateChart
