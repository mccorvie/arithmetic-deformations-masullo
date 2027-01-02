module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProof
import Masullo.ForMathlib.AlgebraicGeometry.Curves.CurveProjection_Polynomial
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveSmoothConnected

/-!
# The Artin comparison for the fibres of the book

The finite affine projection has the required deficit bound by
Riemann–Hurwitz on the given compactification. Its punctures are
counted by the original finite étale boundary.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof

open CategoryTheory AlgebraicGeometry
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)

/-- The algebraic projections exist with the numerical bound computed using
the very compactification witnessing the rank. -/
theorem algebraic_projections : AlgebraicProjections := by
  intro U s n h
  obtain ⟨hc, _, _⟩ := h.affine
  have : IsIntegral U := IsCurve.toIsVariety.toIsIntegral (k := ℂ) (f := s)
  obtain ⟨D, Z, j, p, i, hj, e, hp, hpj, hg, hi, _, he, hf, ht, hb, hn⟩ := h
  have : IsProper p := isProper_of_isProjectiveMorphism p hpj
  have : IrreducibleSpace D := GeometricallyIrreducible.irreducibleSpace_of_subsingleton p
  have : ConnectedSpace D := IrreducibleSpace.connectedSpace D
  have := isCurve_of_smoothOfRelativeDimension_one_of_connectedSpace p
  have := SmoothOfRelativeDimension.smooth 1 p
  have : IsNormal pt := isNormal_spec_of_isIntegrallyClosed ℂ
  have : IsNormal D := isNormal_of_smooth p
  have hnempty : ¬ Function.Surjective j := by
    obtain ⟨z, -⟩ := (i ≫ p).surjective (default : pt)
    have hz : i z ∈ Set.range i.base := ⟨z, rfl⟩
    rw [he] at hz
    exact fun hsurj => hz (hsurj _)
  rw [boundary_card p i j he] at hn
  obtain ⟨Y, q, a, g, f, S, W, d, hq, sq, eg, ef, ea, hfin, hsurj, hclosed, hw, het, hd, hc⟩ :=
    Masullo.CurveProjection.for_open p j hnempty hn
  exact ⟨D, Y, p, q, j, a, g, f, S, W, d, inferInstance, hq, hj, sq, eg.trans e,
    ef, ea, hfin, hsurj, hclosed, hw, het, hd, hc⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The actual comparison on
complex fibres is bijective in every degree at exponent one. -/
theorem onFibres (p : Nat.Primes) : PrimePowerArtin.OnFibres p :=
  onFibres_of_algebraic p algebraic_projections

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
