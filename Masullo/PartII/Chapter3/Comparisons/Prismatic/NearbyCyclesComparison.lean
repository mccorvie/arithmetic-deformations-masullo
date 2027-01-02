module

public import Masullo.PartII.Chapter3.Comparisons.EtaleComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_DirectImage
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Laurent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Maps

/-!
# Nearby cycles and Frobenius fixed points on sheaves

Complete, Theorem II.3.8.4.1, c1 and c2, pp. 211–212; BS, arXiv:1905.08229v4, Theorem 9.1.

Let `P` be a bounded oriented prism with bijective Frobenius. Nothing is assumed about the
characteristic. There are two maps of sheaves.

* `analyticUnit` goes from the constant sheaf on the analytic étale site of the generic fibre to
  the realization of the fixed points, which are first made to satisfy arc descent.
* `fixedDescent` goes from the fixed points on the formal étale site to the direct image of that
  realization.

We prove two statements. `nonempty_affine_etale` computes the values of the fixed points: on a
smooth affine model they are the étale cohomology of the generic fibre with coefficients
`ℤ/p^r`. `bsNearbyMap_isIso_of_parts` shows that the comparison of sheaves is invertible once four
maps are. These are the arc comparison for constants, the fixed-point calculation on the arc site,
arc descent on formal étale charts, and the passage from arc sections to the generic fibre.

The four maps are hypotheses of the second statement. The first gives an isomorphism of values and
does not identify it with the canonical maps, so it does not discharge any of them.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open NearbyLaurent
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u

section Values

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
  {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Let `P` be a bounded oriented prism with bijective
Frobenius, in any characteristic, and let `R` be smooth over its residue ring. For every map from
the formal target of `R` to `X`, the value there of the derived fixed points modulo `p^r` is the
étale cohomology of `Spec (R^[1/p])` with coefficients `ℤ/p^r`, where `R^` is the `p`-completion.
This is an isomorphism of values and no compatibility with restriction is asserted. -/
theorem nonempty_affine_etale (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (o : P.obj.prism.Orientation) (x : target P R ⟶ X)
    (hR : Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R) (r : ℕ+) :
    let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
    let Y := Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
    let Z := AddCommGrpCat.of (ULift.{u+1} (ZMod (p.val ^ r.val)))
    let constant := constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}
    ∃ (I : InjectiveResolution (constant.obj Z)) (O : Y.Etale), Nonempty (IsTerminal O) ∧
      let sections := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
        (evaluation _ _).obj (op O)
      Nonempty (((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).obj
          (op (affineModel x))).mapDerivedCategory.obj
            (DerivedCategory.Q.obj (fixedPresheaf P X r)) ≅
        (sections.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).obj
          (I.cocomplex.extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s.succPNat := ⟨r.natPred, (PNat.succPNat_natPred r).symm⟩
  obtain ⟨⟨D, ⟨E⟩⟩, h⟩ := nearbyCycles_affineBasis p P.obj.prism P.property
    (DeltaRing.isPerfect_iff.mp hp) o.gen o.ideal_eq R hR
  obtain ⟨I, O, hO, cmp, hc, -⟩ := h D E
  obtain ⟨a⟩ := nonempty_affine_value x E hp s.succPNat
  obtain ⟨c⟩ := hc s
  exact ⟨I s, O, hO, ⟨a ≪≫ c.symm ≪≫ (cmp s).symm⟩⟩

end Values

section Comparison

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The comparison of sheaves for an arbitrary perfect
target, reduced to four maps. The hypotheses `hc` and `hf` concern the map from constants on the
analytic site, and `ha` and `hg` concern the descent of fixed points to the formal étale site. -/
theorem bsNearbyMap_isIso_of_parts (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (X : PadicFormalTarget P) (hs : SmoothPadic P X) (r : ℕ+)
    (hc : IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app
      ((DerivedCategory.singleFunctor _ 0).obj
        ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ r.val))))))))
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r)))
    (ha : IsIso ((formalSheaf X).mapDerivedCategory.map
      ((arcUnit X).app (DerivedCategory.Q.obj (fixedPresheaf P X r)))))
    (hg : IsIso ((formalSheaf X).mapDerivedCategory.map ((genericUnit X).app
      ((arcSections X).obj (DerivedCategory.Q.obj (fixedPresheaf P X r)))))) :
    ∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r) := by
  have h := fixedDescent_isIso_of P X hs r o ha hg
  have := analyticUnit_isIso_of P X r hc hf
  exact ⟨h, (bsNearbyMap_isIso_iff P hp hR o X hs r).mpr inferInstance⟩

end Comparison

end Masullo.Foundations.PrismaticSite
