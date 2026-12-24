module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Local
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Charts

/-! # Evaluating a crystal over a principal open of a test -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.Piece

open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.Foundations.ChartSite
open TestPull Presented
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable {Y : SmSch} {U : Test Y} {r : U.pres.ring.obj} (D : Piece U r)

/-- Index of the chosen open of the target in its small étale site. -/
@[expose] def index : CrystallineSite.PairedSite.Chart Y :=
  (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).functor.obj (op D.chart)

/-- Include the change of representative into the substitution on rings. -/
@[expose] def substitution : (etaleRings Y).obj D.index ⟶ away U r :=
  (Descent.chartRings Y).map
    ((equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).unitIso.app (op D.chart)).inv ≫ D.base

theorem substitution_over :
    Spec.map D.substitution.hom ≫ ((chartScheme Y).obj D.index).unop.hom =
      Spec.map (loc U r).hom ≫ U.into := by
  let t := ((equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).unitIso.app (op D.chart)).inv.unop
  change Spec.map (t.left.unop ≫ D.base.hom) ≫ _ = _
  erw [Spec.map_comp, Category.assoc, EtaleChart.affineEtale_w t]
  exact D.over

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Evaluate the given
crystal on an affine open of the target via the identity chart of
that affine, then pull back to the prescribed list of the principal open. -/
@[expose] def evaluate (V : generatingSets ((etaleRings Y).obj D.index).obj) (W : generatingSets (away U r).obj) :
    HatCrys Y ⥤ Strat (forgetAlg (DV (away U r) W)) :=
  onAffine (etaleRings Y) D.index V ⋙ localEval ⟨(etaleRings Y).obj D.index, V⟩ ⟨away U r, W⟩ D.substitution

/-- Pullback after enlargement on the test. -/
def evaluate_enlarge (V : generatingSets ((etaleRings Y).obj D.index).obj)
    {W W' : generatingSets (away U r).obj} (h : W ≤ W') :
    D.evaluate V W ⋙ bc (u (enlargeMap (away U r) h)) ≅ D.evaluate V W' :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (onAffine (etaleRings Y) D.index V)
    (localEval_enlarge ⟨(etaleRings Y).obj D.index, V⟩ ⟨away U r, W⟩ D.substitution h)

/-- Pullback after enlargement on the target. -/
def evaluate_source {V V' : generatingSets ((etaleRings Y).obj D.index).obj} (h : V ≤ V')
    (W : generatingSets (away U r).obj) : D.evaluate V' W ≅ D.evaluate V W :=
  Functor.isoWhiskerRight (onAffine_enlarge (etaleRings Y) D.index h).symm
    (localEval ⟨(etaleRings Y).obj D.index, V'⟩ ⟨away U r, W⟩ D.substitution) ≪≫
  Functor.isoWhiskerLeft (onAffine (etaleRings Y) D.index V)
    (localEval_source ⟨(etaleRings Y).obj D.index, V⟩ ⟨away U r, W⟩ D.substitution h)

/-- Further pullback along any refinement agrees with direct evaluation
along the composite ring map. -/
def evaluate_comp (V : generatingSets ((etaleRings Y).obj D.index).obj) (W : generatingSets (away U r).obj)
    (T : Presented) (g : away U r ⟶ T.ring) :
    D.evaluate V W ⋙ pullLists ⟨away U r, W⟩ T g ≅
      onAffine (etaleRings Y) D.index V ⋙ localEval ⟨(etaleRings Y).obj D.index, V⟩ T (D.substitution ≫ g) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (onAffine (etaleRings Y) D.index V)
    (localEval_comp ⟨(etaleRings Y).obj D.index, V⟩ ⟨away U r, W⟩ D.substitution T g)

end Masullo.Complete.Crystals.EtaleDescent.Piece
