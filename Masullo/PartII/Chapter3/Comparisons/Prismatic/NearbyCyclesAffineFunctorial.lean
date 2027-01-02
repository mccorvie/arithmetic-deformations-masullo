module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_AffineUnit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Coverage
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Integral
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Maps
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Existence

/-!
# The functorial affine comparison for the sheaf-level fixed points

Complete, Theorem II.3.8.4.1, c1 and c2, pp. 210–211; BS, arXiv:1905.08229v4, Theorem 9.1.

Let `P` be a bounded oriented prism with bijective Frobenius and let `X` be a formal target over its
residue ring. The value of the derived fixed points on an affine chart is compared with the finite fixed
points of the Laurent Čech–Alexander complex by an explicit roof.

* `affineComparisonNat` is an isomorphism of functors on affine charts over `X`. Here
  `affineComparisonNat_step` shows that it commutes with reduction of the coefficients, as
  transformations of functors.
* `affineComparison_unit` computes the image of `fixedUnit`. It is the element `1` of the Laurent ring.
* `etaleCharts_coverDense` shows that the étale charts with this formula cover the formal étale site of a
  smooth `X`. The smooth algebras are constructed from the reduction modulo `p`. Hence
  `fixedDescent_isIso_iff_charts` tests the map `fixedDescent` on these charts only.
* `exists_common_markedComparison` records the étale side as far as the maps from the constants are kept.

The comparison of the affine formula with étale cochains of the generic fibre is not made natural here.
Its first step that forgets the maps from the constants is `GenericZero.presentation`. We do not prove
that the comparison of sheaves in the theorem is an isomorphism.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAffine

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti
open NearbyRoof NearbyLaurent NearbyCoverage
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u

section Presheaf

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

/-- Reduction of the coefficients of the presheaf of fixed points commutes with restriction. -/
theorem presheafRestriction_step {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V) (r : ℕ+) :
    presheafRestriction P X f (r + 1) ≫ presheafStep P X V' r =
      presheafStep P X V r ≫ presheafRestriction P X f r :=
  ((NatTrans.mapHomologicalComplex ((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ
    AddCommGrpCat.{u+1}).map f.op) (.up ℤ)).naturality (fixedPresheafStep P X r)).symm

/-- Reduction of the coefficients, as a transformation of the functors of values. -/
@[expose] def presheafValuesStep (r : ℕ+) : presheafValues P X (r + 1) ⟶ presheafValues P X r where
  app V := DerivedCategory.Q.map (presheafStep P X V.unop r)
  naturality _ _ f := (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (presheafRestriction_step P X f.unop r)).trans
      (DerivedCategory.Q.map_comp _ _))

end Presheaf

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} (X : PadicFormalTarget P)
  (o : P.obj.prism.Orientation)

/-- Reduction of the coefficients, as a transformation of the functors given by the affine formula. -/
@[expose] def affineValuesStep (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    affineValues X o hp (r + 1) ⟶ affineValues X o hp r where
  app V := DerivedCategory.Q.map (affineStep V.unop.laurent r)
  naturality V W g := by
    refine (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map ?_).trans
      (DerivedCategory.Q.map_comp _ _))
    let U := AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)
    exact (U.map_comp _ _).symm.trans ((congrArg U.map
      (fibreSquare_fibreStep _ _ _ p.val _ _ (pow_succ p.val r.val))).trans (U.map_comp _ _))

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The isomorphism of functors between the values of the
fixed points and the affine formula commutes with reduction of the coefficients from `pʳ⁺¹` to `pʳ`. -/
theorem affineComparisonNat_step (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    Functor.whiskerLeft (laurentCharts X o ⋙ chartModels P X).op (presheafValuesStep P X r) ≫
        (affineComparisonNat X o hp r).hom =
      (affineComparisonNat X o hp (r + 1)).hom ≫ affineValuesStep X o hp r :=
  NatTrans.ext (funext fun V => affineComparison_step V.unop.toTarget V.unop.laurent hp r)

variable {X} in
/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Every map to `X` from the formal target of a smooth
algebra underlies a chart with the affine formula. -/
theorem exists_laurentChart {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (hR : Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R) (x : target P R ⟶ X) :
    ∃ (D : RelativeCech p R) (E : RelativeLaurent D o.gen),
      (laurentCharts X o ⋙ chartModels P X).obj ⟨R, x, D, E⟩ = affineModel x := by
  obtain ⟨D, ⟨E⟩⟩ := nearbyCycles_affineBasis_exists p P.obj.prism P.property o.gen o.ideal_eq R hR
  exact ⟨D, E, rfl⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The étale charts with the affine formula cover every
object of the formal étale site of a smooth formal target. -/
theorem etaleCharts_coverDense (hs : SmoothPadic P X) :
    (etaleCharts X o).IsCoverDense (JEt X) :=
  etaleCharts_dense hs.1 o

/-- The étale charts with the affine formula form a dense family, in the form used by the local criteria
for maps of sheaves. -/
theorem etaleCharts_isDense (hs : SmoothPadic P X) :
    NearbyCriterion.IsDense (JEt X) fun V => ∃ E : EtaleLaurentChart X o, E.toEt = V := by
  intro U
  have := etaleCharts_coverDense X o hs
  refine ⟨_, (etaleCharts X o).is_cover_of_isCoverDense (JEt X) U, fun V f hf => ?_⟩
  obtain ⟨⟨E, a, b, h⟩⟩ := hf
  exact ⟨E.toEt, a, b, ⟨E, rfl⟩, h⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The map from the fixed points to the direct image of their
analytic realization is an isomorphism exactly when it is locally bijective on cohomology on the étale
charts given by completions of smooth algebras. No such bijectivity is asserted. -/
theorem fixedDescent_isIso_iff_charts (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso (fixedDescent P X hs r o) ↔ ∀ n : ℤ, NearbyCriterion.LocallyBijectiveOn (JEt X)
      (fun V => ∃ E : EtaleLaurentChart X o, E.toEt = V) (Functor.whiskerLeft (formalModel X).op
        ((DerivedCategory.homologyFunctor _ n).map
          (descentPremap P X (DerivedCategory.Q.obj (fixedPresheaf P X r))))) :=
  fixedDescent_isIso_iff P X (etaleCharts_isDense X o hs) hs r o

end Masullo.Foundations.PrismaticSite.NearbyAffine
