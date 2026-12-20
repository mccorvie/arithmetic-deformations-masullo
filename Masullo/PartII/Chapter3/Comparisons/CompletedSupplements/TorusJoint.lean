module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Cyclotomic
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChain

/-!
# A joint witness for the multiplicative chain

Paper: Complete Corollary II.3.3.3.3, p. 180, and Complete Theorem II.3.7.1.4, p. 205,
Equation (II.3.7.1.10). On the multiplicative group over the cyclotomic base the hypotheses of the
corollary, the nonvanishing of the prismatic cohomology and the multiplicativity of the chain for
the actual algebras hold together.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (non-vacuity). Joint witness. On the multiplicative
group over the cyclotomic base `ℤ⟦q−1⟧`, for every prime `p`, the base is cyclotomic, the torus is
smooth over `A₀ = ℤ`, the prismatic cohomology is nonzero, and there are simultaneous diagrams
`F, E, P` with identifications `iF, iE, iP` for which the chain is multiplicative both for the ideal
`(p,I)` and for `(p,J_p)`. The diagrams are those of `modeledChain`, the actual algebra limits. -/
theorem torusJoint (p : Nat.Primes) :
    ∃ (G : GlobalPrism (PowerSeries ℤ)) (N : Normalization G)
      (e : (PowerSeries ℤ ⧸ G.I) ≃+* ℤ),
      IsCyclotomicBase G N ∧ Smooth (torusMap e) ∧
      ¬ IsZero ((prismaticSections (torusMap e) N p).obj (wholeSpace _)) ∧
      ∃ F E P iF iE iP, ChainIsMultiplicativePrime N p F E P iF iE iP ∧
        ∃ jF jE, ChainIsMultiplicativeCartier N p F E P jF jE iP := by
  obtain ⟨G, N, e, hG, -, hs, -⟩ := cyclotomicTorus_witness
  obtain ⟨_, F, E, P, iF, iE, iP, h, h', _⟩ := modeledChain N p
  exact ⟨G, N, e, hG, hs, (prismTest_witness G N e hG p).2, F, E, P, iF, iE, iP, h, h'⟩

end Masullo.ADIV.CompletedSupplements
