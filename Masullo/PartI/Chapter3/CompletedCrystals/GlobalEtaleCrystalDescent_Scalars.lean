module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Common

/-! # Scalar extensions from the étale site to a common test -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
open scoped CategoryTheory.Prod
variable {Y : SmSch} {U V W : Test Y} {L K N : Label (etaleRings Y)}

@[expose] def levelsAt (U : Test Y) : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0} :=
  (opOpEquivalence Shape).functor ⋙ U.pres.levels

@[expose] def applyTest (f : U ⟶ V) : levelsAt U ⟶ levelsAt V :=
  Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod f.val)

theorem applyTest_comp (f : U ⟶ V) (g : V ⟶ W) :
    applyTest (f ≫ g) = applyTest f ≫ applyTest g := by
  exact congrArg (Functor.whiskerLeft (opOpEquivalence Shape).functor)
    (substMod_comp f.val g.val)

@[expose] def labelLevels (Y : SmSch) : Label (etaleRings Y) × Shape ⥤ CommRingCat.{0} :=
  chartIndices (etaleRings Y) ⋙ (charts Y).op ⋙ rings Y

local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y

/-- The original crystal, reindexed by the labelled small charts and the
two precision variables. -/
@[expose] def readLabels (Y : SmSch) : HatCrys Y ⥤ Cart (overLabels Y) :=
  along (modRings (etaleRings Y)) (chartIndices (etaleRings Y)).leftOp
    (congrArg (fun A => (chartIndices (etaleRings Y)).leftOp.op ⋙ A) (charts_rings Y).symm)

theorem asTest_id (L : Label (etaleRings Y)) : asTest (𝟙 L) = 𝟙 (chartTest L) :=
  Test.Hom.ext (Presented.Hom.ext ((etaleRings Y).map_id _))

theorem asTest_comp (a : L ⟶ K) (b : K ⟶ N) : asTest (a ≫ b) = asTest a ≫ asTest b :=
  Test.Hom.ext (Presented.Hom.ext ((etaleRings Y).map_comp _ _))

theorem label_map (L : Label (etaleRings Y)) {i j : Shapeᵒᵖᵒᵖ} (g : i ⟶ j) :
    ((rows (labelLevels Y)).obj L).map g = (levelsAt (chartTest L)).map g := by
  have h : ((rows (labelLevels Y)).obj L).map g =
      (rings Y).map (asTest (𝟙 L) ×ₘ g.unop.unop).op.op := rfl
  rw [h, asTest_id]
  rfl

/-- Substitution out of one small chart into a test, over the whole
ring diagram including both quotient orders. -/
@[expose] def leg (f : chartTest L ⟶ V) :
    (rows (labelLevels Y)).obj L ⟶ levelsAt V where
  app i := (applyTest f).app i
  naturality _ _ g := by
    rw [label_map]
    exact (applyTest f).naturality g

theorem leg_comp (a : L ⟶ K) (f : chartTest K ⟶ V) :
    (rows (labelLevels Y)).map a ≫ leg f = leg (asTest a ≫ f) := by
  refine NatTrans.ext (funext fun i => ?_)
  exact (NatTrans.congr_app (applyTest_comp (asTest a) f) i).symm

theorem leg_post (f : chartTest L ⟶ V) (g : V ⟶ W) :
    leg f ≫ applyTest g = leg (f ≫ g) := by
  refine NatTrans.ext (funext fun i => ?_)
  exact (NatTrans.congr_app (applyTest_comp f g) i).symm

end Rows
end Masullo.Complete.Crystals.EtaleDescent
