module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_GraphExtension
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Recognition

/-!
# Local representation of maps of formal étale charts

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The graph of the given map on the special fibre extends to an étale span, so that an affine refinement supplies actual morphisms over X.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti Masullo.Foundations.PrismaticSite Prismatic

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  [Fact p.val.Prime] (N : Normalization G)

open Masullo.Foundations.PrismaticSite.ContinuousForms
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "Y" => adamsOver p N f
local notation "Z" => adamsCharts p N f
local notation "π" => adamsProjection p N f

/-- Each point lies under an induced arrow on which the prescribed map
is the pullback of a morphism of affine étale charts. -/
theorem graph_at {U V : X.AffineEtale} (h : (Z).obj U ⟶ (Z).obj V)
    (x : ((Z).obj U).obj.level 0) :
    ∃ (W : X.AffineEtale) (i : W ⟶ U) (j : W ⟶ V),
      (Z).map j = (Z).map i ≫ h ∧ ∃ y, ((Z).map i).left.app 0 y = x := by
  have := chartHom_etale U
  have := chartHom_etale V
  let q : ((Z).obj U).obj.level 0 ⟶ Spec U.left.unop := adamsProjection p N (chartHom U ≫ f)
  let q' : ((Z).obj V).obj.level 0 ⟶ Spec V.left.unop := adamsProjection p N (chartHom V ≫ f)
  have : IsIntegralHom q := adamsProjection_integral p N (chartHom U ≫ f)
  have : UniversallyInjective q := adamsProjection_universallyInjective p N (chartHom U ≫ f)
  have he : q ≫ chartHom U = (h.left.app 0 ≫ q') ≫ chartHom V := by
    refine (adamsProjection_chart p N f U).w.trans (Eq.symm ?_)
    erw [Category.assoc, (adamsProjection_chart p N f V).w, ← Category.assoc, formal_over]
    rfl
  obtain ⟨L,l,r,b,hl,hlr,hbr,hpb⟩ :=
    extend_graph (chartHom U) (chartHom V) q (h.left.app 0 ≫ q') he
  have H := hpb.paste_vert (adamsProjection_chart p N f U)
  erw [Category.id_comp] at H
  obtain ⟨W,a,t,ha,ht,ht',y,hy⟩ := affine_refinement p N f H x
  obtain ⟨i,hi⟩ := chart_preimage (U := W) (V := U) (a ≫ l) (by rw [Category.assoc, ha])
  obtain ⟨j,hj⟩ := chart_preimage (U := W) (V := V) (a ≫ r)
    (by rw [Category.assoc, ← hlr, ha])
  have hc : ((Z).map i).left.app 0 = t := by
    apply (adamsProjection_chart p N f U).hom_ext
    · erw [adamsProjection_natural, hi, ← Category.assoc, ← ht, Category.assoc,
        hpb.w, Category.id_comp]
      rfl
    · exact (formal_over _ _).trans ht'.symm
  refine ⟨W,i,j,?_,y,by rw [hc, hy]⟩
  apply induced_ext
  erw [reduce_comp p N f, hc, adamsProjection_natural, hj, ← Category.assoc, ← ht,
    Category.assoc, hbr, Category.assoc]
  rfl
end Masullo.ADIV.PrimeComparison.HodgeTateChart
