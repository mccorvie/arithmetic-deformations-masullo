module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalRestriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalUnit

/-!
# Naturality of the formal nearby-cycles comparison

Complete II.3.8.4.1, p. 211. Restriction commutes with the comparison
for all formal arrows. The lift of a site map is identified on the
unlocalized Čech rings before passing to the Laurent coefficients.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {X : PadicFormalTarget P} {o : P.obj.prism.Orientation}

section Arrows

variable (V W : EtaleLaurentChart X o)

/-- Paper: Complete II.3.8.4.1, p. 211. The map on the completed
Laurent complexes works for every lift of the formal arrow. -/
theorem formalLaurent_natural (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ) (g : target P W.chart.ring ⟶ target P V.chart.ring)
    (a : Coherent.chart V.chart.cech ⟶ Coherent.chart W.chart.cech ⋙ pullTests g) :
    formalMap g r ≫ (etaleToValue W hp r).hom =
      (etaleToValue V hp r).hom ≫ FixedNatural.valueMap _ _ _
        (formalLaurent_comm g a V.chart.laurent W.chart.laurent) (p.val ^ r) :=
  (formalMarked_iff V W hp r g a).mpr
    (formalMarked_square o hp g V.chart.cech W.chart.cech r)

/-- Paper: Complete II.3.8.4.1, p. 211. Compare any two compatible
lifts, retaining the equality on integral rings as part of the input. -/
theorem comparisonFormal_lifts (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+)
    (g : affineModel W.chart.toTarget ⟶ affineModel V.chart.toTarget)
    (α : siteNerve V.chart.toTarget V.chart.cech ⟶
      siteNerve W.chart.toTarget W.chart.cech ⋙ (siteMap g.down.left).op)
    (a : Coherent.chart V.chart.cech ⟶ Coherent.chart W.chart.cech ⋙ pullTests g.down.left)
    (hl : ∀ i z, ((formalLaurent g.down.left a V.chart.laurent W.chart.laurent).app i).hom
        (V.chart.laurent.loc i z) = W.chart.laurent.loc i (ringChange α i z)) :
    Q.map (presheafRestriction P X g r) ≫ (comparison W hp r).hom =
      (comparison V hp r).hom ≫ formalMap (R := V.chart.ring) (S := W.chart.ring) g.down.left r.val :=
  (comparisonFormal_iff V W hp r g α a hl).mpr
    (formalMarked_square o hp g.down.left V.chart.cech W.chart.cech r.val)

/-- Naturality on a map of formal models, with the lift coming from any
map of their site nerves. -/
theorem comparisonFormal (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+)
    (g : affineModel W.chart.toTarget ⟶ affineModel V.chart.toTarget)
    (α : siteNerve V.chart.toTarget V.chart.cech ⟶
      siteNerve W.chart.toTarget W.chart.cech ⋙ (siteMap g.down.left).op) :
    Q.map (presheafRestriction P X g r) ≫ (comparison W hp r).hom =
      (comparison V hp r).hom ≫ formalMap (R := V.chart.ring) (S := W.chart.ring) g.down.left r.val :=
  comparisonFormal_lifts V W hp r g α (siteLift α)
    (siteLift_loc V W g α (fun U => Global.orbitIso_loc U.chart.laurent))

end Arrows

variable (X o)

/-- Paper: Complete II.3.8.4.1, p. 211. The specified comparisons form
an isomorphism of functors on formal étale Laurent charts. -/
@[expose] def formalComparisonNat (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    (etaleCharts X o ⋙ formalModel X).op ⋙ presheafValues P X r ≅ etaleValues X o r.val :=
  comparisonNat X o hp r (fun V => Global.orbitIso_loc V.chart.laurent)
    (fun V W g => formalMarked_square o hp g.down.left V.chart.cech W.chart.cech r.val)

/-- All components are the original roof comparisons. -/
theorem formalComparisonNat_app (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+)
    (V : EtaleLaurentChart X o) :
    (formalComparisonNat X o hp r).hom.app (op V) = (comparison V hp r).hom := by
  rfl

/-- The comparison commutes with quotient reduction at every positive level. -/
theorem formalComparisonNat_step (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    Functor.whiskerLeft (etaleCharts X o ⋙ formalModel X).op
        (NearbyAffine.presheafValuesStep P X r) ≫ (formalComparisonNat X o hp r).hom =
      (formalComparisonNat X o hp (r + 1)).hom ≫ etaleStep X o hp r.val :=
  NatTrans.ext (funext fun V => by
    erw [NatTrans.comp_app, NatTrans.comp_app _ (etaleStep X o hp r.val), etaleStep_app]
    exact comparison_step V.unop hp r)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
