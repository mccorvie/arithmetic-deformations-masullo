module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateAdamsImage_Embedded

/-!
# Refinement by affine étale charts

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Refine a pullback of an arbitrary étale scheme through a given point by a chart in the actual index category.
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

theorem affine_chart_at {V : Scheme.{u}} (g : V ⟶ X) [Etale g] (x : V) :
    ∃ (U : X.AffineEtale) (a : Spec U.left.unop ⟶ V),
      a ≫ g = chartHom U ∧ ∃ y, a y = x := by
  obtain ⟨y,hy⟩ := V.affineCover.covers x
  let W := V.affineCover.X (V.affineCover.idx x)
  let j := V.affineCover.f (V.affineCover.idx x)
  let a := W.isoSpec.inv ≫ j
  have : Etale (a ≫ g) := by unfold a j; infer_instance
  refine ⟨Scheme.AffineEtale.mk (a ≫ g),a,rfl,W.isoSpec.hom y,?_⟩
  change (W.isoSpec.hom ≫ a) y = x
  unfold a
  rw [Iso.hom_inv_id_assoc]
  exact hy

/-- A point of an étale pullback is in the image of an induced chart
mapping to it, compatibly with both projections. -/
theorem affine_refinement {V T : Scheme.{u}} {a : T ⟶ V} {b : T ⟶ (Y).level 0}
    {g : V ⟶ X} [Etale g] (sq : IsPullback a b g (π)) (x : T) :
    ∃ (U : X.AffineEtale) (r : Spec U.left.unop ⟶ V)
      (t : ((Z).obj U).obj.level 0 ⟶ T), r ≫ g = chartHom U ∧
      t ≫ a = adamsProjection p N (chartHom U ≫ f) ≫ r ∧
      t ≫ b = ((Z).obj U).hom.app 0 ∧ ∃ y, t y = x := by
  obtain ⟨U,r,hr,w,hw⟩ := affine_chart_at g (a x)
  let q := adamsProjection p N (chartHom U ≫ f)
  let h := ((Z).obj U).hom.app 0
  have hq : (q ≫ r) ≫ g = h ≫ (π) := by
    rw [Category.assoc, hr]
    exact (adamsProjection_chart p N f U).w
  let t := sq.lift (q ≫ r) h hq
  have ha : t ≫ a = q ≫ r := sq.lift_fst _ _ _
  have hb : t ≫ b = h := sq.lift_snd _ _ _
  refine ⟨U,r,t,hr,ha,hb,?_⟩
  have hp : IsPullback q t r a := by
    apply IsPullback.of_bot _ ha.symm sq
    rw [hb, hr]
    exact adamsProjection_chart p N f U
  obtain ⟨y,_,hy⟩ := Scheme.exists_preimage_of_isPullback hp w x hw
  exact ⟨y,hy⟩

end Masullo.ADIV.PrimeComparison.HodgeTateChart
