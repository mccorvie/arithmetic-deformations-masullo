module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Affine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateEtaleReduction_Faithful
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Descent.PropertyC

/-!
# Cover density of induced Adams charts

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Étale domination on the special fibre and unique lifting through the tower give a cover of every formal étale object.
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

/-- Every point on a formal étale object is hit by an induced Adams chart. -/
theorem induced_point (W : FormalEt (Y)) (x : W.obj.level 0) :
    ∃ (U : X.AffineEtale) (a : (Z).obj U ⟶ W), ∃ y, a.left.app 0 y = x := by
  have := adamsProjection_integral p N f
  obtain ⟨V,g,hg,k,hk,hgk⟩ :=
    Stacks.EtaleCohomology.hasPropertyC_of_isIntegralHom_of_isClosedEmbedding
      (π) (adamsProjection_closedEmbedding p N f) (W.hom.app 0) (W.etale 0)
  obtain ⟨z,hz⟩ := k.surjective x
  obtain ⟨U,r,t,_,_,hb,y,hy⟩ :=
    affine_refinement p N f (IsPullback.of_hasPullback (π) g).flip z
  obtain ⟨a,ha⟩ := lift_reduction (V := (Z).obj U) (W := W) (t ≫ k)
    (by rw [Category.assoc, hgk, hb])
  exact ⟨U,a,y,by rw [ha, Scheme.Hom.comp_apply, hy, hz]⟩

theorem adamsCharts_coverDense : Functor.IsCoverDense (Z) (JEt (Y)) := by
  constructor
  intro W
  apply (mem_JEt_iff _ _ _).mpr
  intro x
  obtain ⟨U,a,y,hy⟩ := induced_point p N f W x
  exact ⟨_,a,Presieve.in_coverByImage (Z) a,y,hy⟩
end Masullo.ADIV.PrimeComparison.HodgeTateChart
