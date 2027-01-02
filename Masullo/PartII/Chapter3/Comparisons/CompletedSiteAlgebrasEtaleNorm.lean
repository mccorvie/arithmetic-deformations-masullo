module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_AffineRestriction

/-!
# The étale algebra and the affine complexes

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206, and Equation
(II.2.3.1.1), p. 164.

* Before completion, the normalized cochains of the étale rings `etalePresheaf` are the affine
  complex `C_{H_A}(R)`, by the Kan extension map (`affineToNormalized_isIso`). This map is given by
  `etaleUnit` on every presentation and commutes with étale restriction.
* After completion, there is one isomorphism between the completion of `C_A^et(X)` and the
  underlying complex of the étale algebra which is compatible with the two maps from the affine
  complexes (`etaleAffineIso`). One of these maps uses the inverse of `etaleToPresentations`, and
  the other one uses strings of étale rings. The isomorphism commutes with étale restriction.
* The isomorphism `etaleAlgebraIso` is normalized on `C_A^fac(X)`, where the map to `C_A^et(X)`
  contains the isomorphism chosen in `comparison_natural`. The two isomorphisms agree if and only if
  the automorphism `siteDefect` of `C_A^fac(X)` has no effect on the map `etaleFromSite`
  (`etaleAffineIso_eq_iff`). This equation is not proved here.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 StringCobar CompletedSupplements PrimeComparison
open UncompletedSiteCompletion UncompletedProper Masullo.PartII.Chapter3.EtaleRestriction
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. For all smooth `X` over
`A/I` at once, there is exactly one family of isomorphisms between the derived completion of
`C_A^et(X)` and the underlying complex of the étale algebra which is compatible with the maps from
the affine complexes `C_{H_A}(R)`. This family commutes with restriction along étale maps. At each
`X` it is equal to `etaleAlgebraIso` if and only if the automorphism `siteDefect` of `C_A^fac(X)`
has no effect on the map to the étale algebra. -/
theorem etale_affine_comparison {A : Type u} [CommRing A] {G : AllOrders.Prism A}
    (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N) :
    ∃ e : ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
        (raise A).obj ((completeAtPrime G p).obj (etaleCohomology f N k)) ≅
          (restrictAdicRaised G).obj ((restrictBase J.prism p).obj
            ((total (CompletedBase J.prism p)).obj (etaleSiteAlgebra f N k p J))),
      (∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
        affineToCompletion f N k p ≫ (e f).hom = affineToAlgebra f N k p J ∧
        (∀ t, affineToCompletion f N k p ≫ t = affineToAlgebra f N k p J → t = (e f).hom) ∧
        (e f = etaleAlgebraIso f N k p J ↔
          (raise A).map (DerivedCategory.Plus.ι.map (siteDefect f N k).hom) ≫
            etaleFromSite f N k p J = etaleFromSite f N k p J)) ∧
      ∀ {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
        (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
        completionRestriction π f N k p ≫ (e (π ≫ f)).hom =
          (e f).hom ≫ etaleTotalRestriction π f N k p J :=
  ⟨fun f _ => etaleAffineIso f N k p J,
    fun f _ => ⟨etaleAffineIso_affine f N k p J, etaleAffineIso_unique f N k p J,
      etaleAffineIso_eq_iff f N k p J⟩,
    fun π _ f _ => etaleAffineIso_restrict π f N k p J⟩

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
