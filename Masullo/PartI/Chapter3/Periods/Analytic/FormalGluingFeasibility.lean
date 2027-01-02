module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Line
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Rigidity
public import Masullo.PartI.Chapter3.Periods.PeriodRing

/-!
# Formal gluing on the projective line

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. This tests one route to the finite
algebraic–analytic comparison on an actual affine intersection.

* `line_excision` proves étale excision for cochains with support on the overlap of the two
  charts of `ℙ¹` over the valuation ring of `ℂ_p`, for a neighbourhood that is not everything.
* `line_rigidity` compares the completion of the overlap with its special fibre.
* `line_comparison` reduces the comparison for `ℙ¹` over `ℂ_p` to the two charts and the
  overlap. The three comparisons are hypotheses and are not proved here.

The invariance of cochains with support under completion, and the comparison of the
completed affines with the analytic étale site, are not treated.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Stacks.AlgebraicGeometry.ProjPolyChart Masullo.ADII.Scholze
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
open ProperBeta IntegralEtale
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] MvPolynomial.gradedAlgebra

variable (p : ℕ) [Fact p.Prime]
local notation "𝒪p" => valuationRing ℂ_[p]
local notation "ℙ(" O ")" => AlgebraicGeometry.Proj (polyGrading O 1)
local notation "U₀(" O ")" => Proj.basicOpen (polyGrading O 1) (MvPolynomial.X (0 : Fin 2))
local notation "U₁(" O ")" => Proj.basicOpen (polyGrading O 1) (MvPolynomial.X (1 : Fin 2))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Let `t` be the coordinate on the overlap of the
two charts of `ℙ¹` over the valuation ring of `ℂ_p`. Then `1 + p t` is not a unit there, and
inverting it gives an étale neighbourhood of the special fibre with the same torsion étale
cochains supported on that fibre. -/
public theorem line_excision :
    ∃ (l : Polynomial 𝒪p ≃+* Γ(ℙ(𝒪p), U₀(𝒪p))) (r : Polynomial 𝒪p ≃+* Γ(ℙ(𝒪p), U₁(𝒪p)))
      (t : Γ(ℙ(𝒪p), U₀(𝒪p) ⊓ U₁(𝒪p))),
      t = (ℙ(𝒪p)).presheaf.map (homOfLE inf_le_left).op (l Polynomial.X) ∧
      t * (ℙ(𝒪p)).presheaf.map (homOfLE inf_le_right).op (r Polynomial.X) = 1 ∧
      ¬ IsUnit (1 + (p : Γ(ℙ(𝒪p), U₀(𝒪p) ⊓ U₁(𝒪p))) * t) ∧
      SpecialNeighbourhood p (neighbourhood p Γ(ℙ(𝒪p), U₀(𝒪p) ⊓ U₁(𝒪p)) t) ∧
      ∀ m, IsIso ((supported p (etale.{0} m)).map
        (neighbourhood p Γ(ℙ(𝒪p), U₀(𝒪p) ⊓ U₁(𝒪p)) t)) :=
  line_excision_over 𝒪p (valuationRing ℂ_[p]).subtype p
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The `p`-adic completion of the overlap of the two
charts of `ℙ¹` over the valuation ring of `ℂ_p` has the same étale cohomology as its special
fibre, with coefficients in `ℤ/pᵏ`. -/
public theorem line_rigidity (k q : ℕ) :
    SpecialFibreComparison Γ(ℙ(𝒪p), U₀(𝒪p) ⊓ U₁(𝒪p)) p k q :=
  completion_rigidity _ p k q

variable {p} {s : ℙ(ℂ_[p]) ⟶ Spec (CommRingCat.of ℂ_[p])} (D : SchemeCover s)
  (t : IsTerminal (Scheme.Etale.mk (𝟙 ℙ(ℂ_[p]))))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. For the projective line over `ℂ_p` with
coefficients in `ℤ/pᵏ`, the algebraic–analytic comparison is an isomorphism if it is bijective in
all degrees over each of the two standard charts and over their overlap. -/
public theorem line_comparison (k : ℕ)
    (h₀ : ∀ n, Function.Bijective
      (chartComparison D t U₀(ℂ_[p]) n (coefficients ⟨p, Fact.out⟩ k)))
    (h₁ : ∀ n, Function.Bijective
      (chartComparison D t U₁(ℂ_[p]) n (coefficients ⟨p, Fact.out⟩ k)))
    (h₀₁ : ∀ n, Function.Bijective
      (chartComparison D t (U₀(ℂ_[p]) ⊓ U₁(ℂ_[p])) n (coefficients ⟨p, Fact.out⟩ k))) (n : ℕ) :
    IsIso ((siteMap (Scheme.smallEtaleTopology ℙ(ℂ_[p])) (AnalyticEtale.topology D.space)
      (anEtale D) t (AnalyticEtale.baseIsTerminal (locallyNoetherian D)) n).app
        (coefficients ⟨p, Fact.out⟩ k)) :=
  comparison_of_charts D t _ _ (line_cover _) _ h₀ h₁ h₀₁ n

end Masullo.Complete.BettiLattices.FormalGluing
