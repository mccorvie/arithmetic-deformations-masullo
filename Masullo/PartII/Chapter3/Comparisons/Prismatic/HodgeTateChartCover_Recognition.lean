module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Affine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateEtaleReduction_Faithful

/-!
# Recognition of morphisms on induced charts

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Maps into the induced chart are determined by their projection to the original scheme on the special fibre.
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

theorem chart_preimage {U V : X.AffineEtale} (g : Spec U.left.unop ⟶ Spec V.left.unop)
    (hg : g ≫ chartHom V = chartHom U) : ∃ r : U ⟶ V, chartSpec r = g :=
  ⟨MorphismProperty.CostructuredArrow.homMk (Spec.preimage g).op trivial
    ((congrArg (· ≫ chartHom V) (Spec.map_preimage g)).trans hg),Spec.map_preimage _⟩

theorem induced_ext {U V : X.AffineEtale} {a b : (Z).obj U ⟶ (Z).obj V}
    (h : a.left.app 0 ≫ adamsProjection p N (chartHom V ≫ f) =
      b.left.app 0 ≫ adamsProjection p N (chartHom V ≫ f)) : a = b := by
  apply formal_ext
  exact (adamsProjection_chart p N f V).hom_ext h
    ((formal_over a 0).trans (formal_over b 0).symm)

theorem reduce_comp {W U V : FormalEt (Y)} (i : W ⟶ U) (h : U ⟶ V) :
    (i ≫ h).left.app 0 = i.left.app 0 ≫ h.left.app 0 := rfl
end Masullo.ADIV.PrimeComparison.HodgeTateChart
