module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateAdamsImage_Projection

/-!
# The induced charts at level zero

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The actual reductions are pullbacks of the affine étale charts. The projection formulas also specify all restrictions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti Masullo.Foundations.PrismaticSite Prismatic

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  [Fact p.val.Prime] (N : Normalization G)

local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "L" => (Ideal.span {(p.val : C)}) ^ (0 + 1)

open Masullo.Foundations.PrismaticSite.ContinuousForms
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "Y" => adamsOver p N f

local notation "Z" => adamsCharts p N f

theorem adamsProjection_chart (U : X.AffineEtale) :
    IsPullback (adamsProjection p N (chartHom U ≫ f))
      (((Z).obj U).hom.app 0) (chartHom U) (adamsProjection p N f) := by
  let := adamsAlgebra p N
  exact (completionHom_cartesian (completedBP p N) (g := f) (chartHom U) rfl 0).flip

theorem adamsProjection_natural {U V : X.AffineEtale} (r : U ⟶ V) :
    ((Z).map r).left.app 0 ≫ adamsProjection p N (chartHom V ≫ f) =
      adamsProjection p N (chartHom U ≫ f) ≫ chartSpec r := by
  let := adamsAlgebra p N
  have h : chartSpec r ≫ chartHom V ≫ f = chartHom U ≫ f := by
    rw [← Category.assoc, chartSpec_hom]
  exact completionHom_proj (completedBP p N) (chartSpec r) h 0

/-- The isomorphism to the base change of a given affine étale chart. -/
@[expose] def adamsProjection_iso (U : X.AffineEtale) :
    ((Z).obj U).obj.level 0 ≅ pullback (chartHom U) (adamsProjection p N f) :=
  (adamsProjection_chart p N f U).isoPullback

theorem adamsProjection_iso_fst (U : X.AffineEtale) :
    (adamsProjection_iso p N f U).hom ≫ pullback.fst _ _ =
      adamsProjection p N (chartHom U ≫ f) :=
  (adamsProjection_chart p N f U).isoPullback_hom_fst

theorem adamsProjection_iso_snd (U : X.AffineEtale) :
    (adamsProjection_iso p N f U).hom ≫ pullback.snd _ _ = ((Z).obj U).hom.app 0 :=
  (adamsProjection_chart p N f U).isoPullback_hom_snd

end Masullo.ADIV.PrimeComparison.HodgeTateChart
