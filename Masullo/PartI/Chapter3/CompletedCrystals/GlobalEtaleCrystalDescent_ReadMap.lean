module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Send

/-! # Morphisms on the small étale site as systems of maps on chart tests -/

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
variable {Y : SmSch} {X Z : Cart (rings Y)} {U V W : Test Y}
local notation "HomAt" U:arg => (Functor.obj (row U) X ⟶ Functor.obj (row U) Z)

local notation "res" Y:arg => TestPull.restrict (charts Y) (rings Y)

structure ChartMap (X Z : Cart (rings Y)) where
  app (L : Label (etaleRings Y)) : ((row (chartTest L)).obj X ⟶ (row (chartTest L)).obj Z)
  nat {L K : Label (etaleRings Y)} (a : L ⟶ K) : send (asTest a) (app L) = app K

private def indexAt (L : Label (etaleRings Y)) (i : Shape) :
    (Index (etaleRings Y) × ℕ+)ᵒᵖ :=
  op (listIndex L i, i.2.1.unop)

private theorem on_pair (m : (res Y).obj X ⟶ (res Y).obj Z)
    {L K : Label (etaleRings Y)} {i j : Shape} (a : L ⟶ K) (g : i ⟶ j)
    (x : X.obj.obj (op (op (chartTest L,i)))) :
    m.hom.app (indexAt K j) (X.obj.map (asTest a ×ₘ g).op.op x) =
      Z.obj.map (asTest a ×ₘ g).op.op (m.hom.app (indexAt L i) x) :=
  PresheafOfModules.naturality_apply m.hom
    ((chartIndices (etaleRings Y)).map (a ×ₘ g)) x

private theorem on_shape (m : (res Y).obj X ⟶ (res Y).obj Z)
    (L : Label (etaleRings Y)) {i j : Shape} (g : i ⟶ j)
    (x : X.obj.obj (op (op (chartTest L,i)))) :
    m.hom.app (indexAt L j) (X.obj.map (𝟙 (chartTest L) ×ₘ g).op.op x) =
      Z.obj.map (𝟙 (chartTest L) ×ₘ g).op.op (m.hom.app (indexAt L i) x) := by
  have e := on_pair m (𝟙 L) g x
  rw [asTest_id] at e
  exact e

private def on_label (m : (res Y).obj X ⟶ (res Y).obj Z)
    (L : Label (etaleRings Y)) : HomAt (chartTest L) :=
  ObjectProperty.homMk {
    app i := m.hom.app (indexAt L i.unop.unop)
    naturality := fun g => ModuleCat.hom_ext (LinearMap.ext (on_shape m L g.unop.unop)) }

/-- Restrict a morphism to each label with both quotient indices. -/
def readMap (m : (res Y).obj X ⟶ (res Y).obj Z) : ChartMap X Z where
  app := on_label m
  nat a := send_eq _ _ _ fun i x => on_pair m a (𝟙 i.unop.unop) x

theorem readMap_ext (m : (res Y).obj X ⟶ (res Y).obj Z) (l : X ⟶ Z)
    (h : ∀ L, (row (chartTest L)).map l = (readMap m).app L) :
    (res Y).map l = m := by
  refine ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i => ?_)
  let j := op (op (i.unop.1.a,op i.unop.2,op i.unop.1.chart.r))
  exact congrArg (fun t => t.hom.app j) (h i.unop.1.chart.label)

end Rows
end Masullo.Complete.Crystals.EtaleDescent
