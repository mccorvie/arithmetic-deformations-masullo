module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure

/-!
# The unit-preserving primewise comparison

Paper: Complete Theorem II.3.7.1.2, p. 202, clause c1. The map is evaluation on the marked
diagonals of (II.3.7.1.7), as in (II.3.7.1.8). Its construction in
`PrimewiseComparisonStructure` uses `Kp` and `KpUnit` from the parent module.
-/

public section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements PrimeComparison

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c1 (the equivalence `α_X`).

For every smooth `A₀`-scheme `X` there is an equivalence `α_X : RΓ_Δ(X_p^(1)/B) ≃ K_p(X)`. Here
`RΓ_Δ(X_p^(1)/B)` is the prismatic cohomology of the Adams pullback over the completed base
`B = LΛ_(p,I) A` of a joint completion `J` of `(G, N)`, evaluated on `X` itself, and
`K_p(X) = LΛ_(p) C_A(X)` is the derived `p`-completion of the cohomology
`C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)` of the `I`-completed structure sheaf of the uncompleted site
(II.3.7.1.4). The equivalence is pinned by the units: it carries the unit `B → RΓ_Δ(X_p^(1)/B)` of
`prismaticUnit`, read over `Â` through the coefficient map `Â → B`, to the unit class
`Â[0] → K_p(X)` of `KpUnit`, which is the section `1` of `𝒪̂_P` followed by the unit of the
completion at `p`. No `I`-crystalline assumption is made.

Deviation: the two sides are compared as complexes of `Â`-modules in the universe of the prismatic
site, that is after restriction of scalars along `Â → B` and the universe lift `raise`. The printed
equivalence is one of derived algebras over `B`; `K_p(X)` carries no `B`-module structure in Lean,
and the prismatic cohomology of the Adams pullback lives one universe above the site. This is the
shape in which the second equivalence of Theorem II.3.7.1.4 is already formalized
(`prismaticComparisonO_exists`).

Deviation: the completed base `B` and the Adams pullback `X_p^(1)` are those of a joint completion
`J : JointCompletion N` of the normalized all-orders prism, which exists for every normalized `N`
(`exists_jointCompletion`). The identification of the printed `B = LΛ_(p,I) A` with its ring is
`comparison_base_eq`.

This statement retains the underlying equivalence and the unit equation of the multiplicative
comparison. -/
theorem primewise_comparison_exists [Smooth f] (J : JointCompletion N) :
    letI : Smooth (J.structureMap f) := (J.smooth_structureMap_iff f).mpr (by assumption)
    ∃ α : (restrictBase J.prism p).obj
        ((prismaticSections (J.structureMap f) J.normalization p).obj (wholeSpace X)) ≅
          (raise (AdicCompletion G.I A)).obj (Kp f N k p),
      degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
          (restrictBase J.prism p).map
            (prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X)) ≫ α.hom =
        (raise (AdicCompletion G.I A)).map (KpUnit f N k p) := by
  obtain ⟨_, hα, _, _, _, hu⟩ := alpha_multiplicative f N k p J
  exact ⟨asIso (alpha f N k p J), hu⟩

end Masullo.ADIV.PrimewiseComparisonUncompleted
