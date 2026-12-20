module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.DerivedSections
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Charts
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Prismatic
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.MainTheorem
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Multiplicative
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Adams
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Cyclotomic
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalChart
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalComparison
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChain
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.TorusJoint
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements_Imports

/-!
# Supplements on completed coefficients: the cyclotomic case and prisms at one prime

Paper: Complete Corollary II.3.3.3.3, p. 180, and Complete Theorem II.3.7.1.4, p. 205.

Let (A,I,J_p) be a normalized global prism and X smooth over A₀ = A/I. The first half of the file
defines the cohomology C_A^fac(Y) with prime-power factorial coefficients, the étale cohomology
C_A^et(Y) and the prismatic cohomology RΓ_Δ(Y_p^(1)/B) over B = A^∧_(p,I), as functors of Y étale
over X, and states the chain LΛ_(p,I) C_A^fac(X) ≃ LΛ_(p,I) C_A^et(X) ≃ RΓ_Δ(X_p^(1)/B).
The second half treats the cyclotomic base. It defines C_(H_A)(R) by the prime-power Adams algebras
and states C_(H_A)(R) ≃ C_ℋ(R), and C_A(Spec(R)) ≃ qΩ_R after completion at q−1.

Paper notation and Lean names:
* C_(H_A,V)(Γ(U)), C_A^fac, C_A^et : `chartComplex`, `factorialSections`, `etaleSections`.
* Relative prisms, RΓ_Δ(Y_p^(1)/B) : `PrismTest`, `prismaticSections`.
* The chain of Theorem II.3.7.1.4 : `isIso_factorialToEtale_prime`, `prismaticComparison_exists`,
  with (p,J_p) in `isIso_factorialToEtale_cartier`, `prismaticComparison_cartier_exists`.
* H_A = ℋ, C_(H_A)(R) ≃ C_ℋ(R) : `cyclotomicBase_existsUnique`, `cyclotomicComparison`.
* C_A(Spec(R)) ≃ qΩ_R ≃ q-Ω_(R,g) : `cyclotomicSections`, `framedSections`, with the polynomial
  diagram over ℤ[q] in `polynomialBridge`.
* Orders on an incomplete base : `AllOrders.Normalized`, `JointCompletion`.
* Multiplicativity of the chain : `lifts`, `smoothChain`, `ChainIsMultiplicativePrime`.
* The chain over the original, uncompleted base : `chartD`, `chartDMap`, `OEtaleChart`,
  `factorialSectionsO`, `etaleSectionsO`, `factorialToEtaleO_exists`, with the choice of fractions
  `c` made once outside the chain, and its comparison with the jointly completed chain in
  `jointComparison_exists`, `jointCompletion_base`, `prismaticComparisonO_exists`.
* Multiplicativity for the actual algebras : `algWE`, `computes`, `completedLimit`, `modeledChain`,
  `modeledChainOriginal`, and the joint witness `torusJoint`.
-/

-- TODO(restate): Definitions II.1.2.1.1 and II.1.2.1.2 allow a base A which is not I-complete, such
--   as ℤ[q]. `GlobalPrism` requires completeness, so the declarations of `Charts`, `MainTheorem`,
--   `Multiplicative` are for a complete base. The chain over the original base, built from the
--   uncompleted `AllOrders.Prism`, is in `OriginalChart` and `OriginalComparison`, and is compared
--   with the jointly completed chain there. The cyclotomic C_A is stated over ℤ⟦q−1⟧.
-- TODO(later): needs §II.2.1, the site of factorial presentations. `factorialSections` uses the
--   derived limit of Lemma II.2.1.2.1 as its definition.
-- TODO(later): needs Equations (II.3.7.1.12)–(II.3.7.1.14), the steps in the proof of the theorem.

-- The declarations live in the submodules above, in `Masullo.ADIV.CompletedSupplements`:
-- * `DerivedSections`: derived sections of complexes of diagrams and Kan extensions.
-- * `Charts`: labelled charts, `factorialSections`, `etaleSections`.
-- * `Prismatic`: test prisms, `prismaticSections`, root marks and evaluations.
-- * `MainTheorem`: `siteCompletion`, `factorialToEtale`, `prismaticComparison_exists`.
-- * `GeneralBase`: the joint completion of `AllOrders.Normalized G`.
-- * `Multiplicative`: `lifts`, `smoothChain`, `ChainIsMultiplicative`.
-- * `Adams`: the prime-power Adams algebra and `cyclotomicComparison`.
-- * `Cyclotomic`: `cyclotomicSections`, `polynomialBridge`, `framedSections` and the witnesses.
-- * `OriginalChart`: `chartD`, `chartDMap`, the labelled charts and the chain on the original base.
-- * `OriginalComparison`: the comparison with the joint completion, `B` and `σₚ`.
-- * `ModeledChain`: `completedLimit`, `modeledChain`, `modeledChainOriginal`.
-- * `TorusJoint`: `torusJoint`.
