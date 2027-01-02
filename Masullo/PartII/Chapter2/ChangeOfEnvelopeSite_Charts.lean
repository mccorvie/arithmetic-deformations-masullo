module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionRestriction

/-!
# The site of étale charts under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "In either case the identifications are compatible
with substitutions and give the same site, crystals and comparison maps."

The sites of Chapter 2 are the sites of étale charts `(i, W → Spec D_i)` of a diagram `D` of
`A`-algebras (Definition II.2.1.1.1, p. 158). This module treats an isomorphism `e : D ≅ D'` of
diagrams on the same index category. The chart `(i, W → Spec D'_i)` goes to
`(i, W → Spec D'_i ≅ Spec D_i)`, with the same ring `Γ(W, O_W)`. This is an equivalence of
categories which identifies the coverings, the structure sheaves as sheaves of rings and of
`A`-modules, and the whole charts `T_i`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory Opposite
open Masullo.Foundations Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.ADIV.PrimewiseComparisonUncompleted

universe u

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I]
  {D D' : I ⥤ CommAlgCat.{u} A}

/-! ### The equivalence of categories -/

section Equivalence

/-- An isomorphism of diagrams, as an isomorphism after the identity change of indices. -/
@[expose] def overId (e : D ≅ D') : 𝟭 I ⋙ D ≅ D' where
  hom := { app := fun i => e.hom.app i, naturality := fun _ _ g => e.hom.naturality g }
  inv := { app := fun i => e.inv.app i, naturality := fun _ _ g => e.inv.naturality g }
  hom_inv_id := NatTrans.ext (funext fun i => e.hom_inv_id_app i)
  inv_hom_id := NatTrans.ext (funext fun i => e.inv_hom_id_app i)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the site of Definition II.2.1.1.1, p. 158. The
change of the rings of the charts along `e : D ≅ D'`: the object `(i, W → Spec D'_i)` goes to
`(i, W → Spec D'_i ≅ Spec D_i)`. -/
@[expose] def chartsMap (e : D ≅ D') : ChartSite.EtaleChart D' ⥤ ChartSite.EtaleChart D :=
  reindexCharts (𝟭 I) (overId e)

/-- The index does not change. -/
theorem chartsMap_index (e : D ≅ D') (Y : ChartSite.EtaleChart D') :
    ((chartsMap e).obj Y).index = Y.index := by rfl

/-- The ring `Γ(W, O_W)` does not change. -/
theorem chartsMap_ring (e : D ≅ D') (Y : ChartSite.EtaleChart D') :
    ((chartsMap e).obj Y).W.left = Y.W.left := by rfl

/-- The structure map of the new chart is the composite with `Spec D'_i ≅ Spec D_i`. -/
theorem chartsMap_hom (e : D ≅ D') (Y : ChartSite.EtaleChart D') :
    ((chartsMap e).obj Y).W.hom =
      Y.W.hom ≫ Spec.map (CommRingCat.ofHom (e.hom.app Y.index).hom.toRingHom) := by rfl

/-- The maps on indices do not change. -/
theorem chartsMap_map_indices (e : D ≅ D') {Y Y' : ChartSite.EtaleChart D'} (g : Y ⟶ Y') :
    ((chartsMap e).map g).indices = g.indices := by rfl

/-- The maps on the rings `Γ(W, O_W)` do not change. -/
theorem chartsMap_map_pullback (e : D ≅ D') {Y Y' : ChartSite.EtaleChart D'} (g : Y ⟶ Y') :
    ((chartsMap e).map g).pullback = g.pullback := by rfl

/-- Changing the rings along `e` and back does not change the structure map of a chart. -/
theorem chartsMap_symm_hom (e : D ≅ D') (Y : ChartSite.EtaleChart D') :
    ((chartsMap e.symm).obj ((chartsMap e).obj Y)).W.hom = Y.W.hom := by
  rw [chartsMap_hom e.symm]
  refine (congrArg (· ≫ _) (chartsMap_hom e Y)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (Y.W.hom ≫ ·) ((Spec.map_comp _ _).symm.trans ?_)).trans (Category.comp_id _)
  exact (congrArg (fun t => Spec.map (CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom))
    (e.inv_hom_id_app Y.index)).trans (Spec.map_id _)

/-- A chart, and the chart obtained from it by changing the rings along `e` and back. -/
@[expose] def chartsUnit (e : D ≅ D') (Y : ChartSite.EtaleChart D') :
    Y ≅ (chartsMap e.symm).obj ((chartsMap e).obj Y) where
  hom := ⟨𝟙 _, 𝟙 _, (congrArg (Spec.map (𝟙 _) ≫ ·) (chartsMap_symm_hom e Y)).trans
    (ChartSite.EtaleChart.id_w Y)⟩
  inv := ⟨𝟙 _, 𝟙 _, (ChartSite.EtaleChart.id_w Y).trans
    (congrArg (· ≫ ChartSite.chartSchemeMap D' (𝟙 Y.index)) (chartsMap_symm_hom e Y).symm)⟩
  hom_inv_id := ChartSite.EtaleChart.Hom.ext (Category.comp_id _) (Category.comp_id _)
  inv_hom_id := ChartSite.EtaleChart.Hom.ext (Category.comp_id _) (Category.comp_id _)

/-- The isomorphisms `chartsUnit` are natural. -/
theorem chartsUnit_natural (e : D ≅ D') {Y Y' : ChartSite.EtaleChart D'} (g : Y ⟶ Y') :
    g ≫ (chartsUnit e Y').hom =
      (chartsUnit e Y).hom ≫ (chartsMap e.symm).map ((chartsMap e).map g) :=
  ChartSite.EtaleChart.Hom.ext
    ((Category.id_comp g.indices).trans (Category.comp_id g.indices).symm)
    ((Category.id_comp g.pullback).trans (Category.comp_id g.pullback).symm)

/-- The inverses of the isomorphisms `chartsUnit` are natural. -/
theorem chartsUnit_inv_natural (e : D ≅ D') {Y Y' : ChartSite.EtaleChart D'} (g : Y ⟶ Y') :
    (chartsMap e.symm).map ((chartsMap e).map g) ≫ (chartsUnit e Y').inv =
      (chartsUnit e Y).inv ≫ g := by
  rw [Iso.comp_inv_eq, Category.assoc, chartsUnit_natural, Iso.inv_hom_id_assoc]

/-- The triangle identity for `chartsUnit`. -/
theorem chartsUnit_triangle (e : D ≅ D') (Y : ChartSite.EtaleChart D') :
    (chartsMap e).map (chartsUnit e Y).hom ≫ (chartsUnit e.symm ((chartsMap e).obj Y)).inv =
      𝟙 _ :=
  ChartSite.EtaleChart.Hom.ext (Category.id_comp (𝟙 Y.index)) (Category.id_comp (𝟙 Y.W.left.unop))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the identifications ... give the same site". The
equivalence of the categories of étale charts of isomorphic diagrams of rings. -/
@[expose] def chartsEquivalence (e : D ≅ D') :
    ChartSite.EtaleChart D' ≌ ChartSite.EtaleChart D where
  functor := chartsMap e
  inverse := chartsMap e.symm
  unitIso := NatIso.ofComponents (chartsUnit e) (chartsUnit_natural e)
  counitIso := NatIso.ofComponents (fun Y => (chartsUnit e.symm Y).symm)
    (chartsUnit_inv_natural e.symm)
  functor_unitIso_comp := chartsUnit_triangle e

/-- The change of charts is an equivalence of categories. -/
instance instIsEquivalenceChartsMap (e : D ≅ D') : (chartsMap e).IsEquivalence :=
  (chartsEquivalence e).isEquivalence_functor

end Equivalence

/-! ### The coverings -/

section Topology

/-- The change of charts is continuous. -/
instance instIsContinuousChartsMap (e : D ≅ D') : (chartsMap e).IsContinuous
    (ChartSite.EtaleChart.topology D') (ChartSite.EtaleChart.topology D) :=
  reindexCharts_isContinuous (𝟭 I) (overId e)

/-- The change of charts is cocontinuous. -/
instance instIsCocontinuousChartsMap (e : D ≅ D') : (chartsMap e).IsCocontinuous
    (ChartSite.EtaleChart.topology D') (ChartSite.EtaleChart.topology D) :=
  reindexCharts_isCocontinuous (𝟭 I) (overId e)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the same site". A sieve on the chart
`(i, W → Spec D_i)` obtained from `Y = (i, W → Spec D'_i)` is covering exactly when its restriction
to `Y` is. -/
theorem mem_topology_chartsMap (e : D ≅ D') (Y : ChartSite.EtaleChart D')
    (S : Sieve ((chartsMap e).obj Y)) :
    S ∈ ChartSite.EtaleChart.topology D ((chartsMap e).obj Y) ↔
      S.functorPullback (chartsMap e) ∈ ChartSite.EtaleChart.topology D' Y := by
  refine ⟨(chartsMap e).cover_lift _ _, fun h x => ?_⟩
  obtain ⟨W, v, hv, hx⟩ := h x
  exact ⟨_, (etaleComp (schemeIso (𝟭 I) (overId e) Y.index).hom).map v,
    (congrArg (fun g => S g) (reindexCharts_vertical (𝟭 I) (overId e) Y v)).mp hv, hx⟩

end Topology

/-! ### The structure sheaves -/

section Structure

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the presheaf of rings (II.2.1.1.1), p. 158.
The structure sheaf of `D`, restricted along the change of charts, is that of `D'`: on `(i, W)` both
rings are `Γ(W, O_W)`, and the isomorphism is the identity. -/
@[expose] def sectionsIso (e : D ≅ D') :
    (chartsMap e).op ⋙ ChartSite.EtaleChart.sections D ≅ ChartSite.EtaleChart.sections D' :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- On the ring `Γ(W, O_W)` the isomorphism of structure sheaves is the identity. -/
theorem sectionsIso_apply (e : D ≅ D') (Y : ChartSite.EtaleChart D') (x : Y.W.left.unop) :
    (sectionsIso e).hom.app (op Y) x = x := by rfl

/-- The structure maps `A → Γ(W, O_W)` agree. -/
theorem scalars_chartsMap (e : D ≅ D') (Y : ChartSite.EtaleChart D') :
    ChartSite.EtaleChart.scalars D ((chartsMap e).obj Y) = ChartSite.EtaleChart.scalars D' Y :=
  scalars_reindexCharts (𝟭 I) (overId e) Y

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The isomorphism of structure sheaves, as sheaves
of `A`-modules. -/
@[expose] def structureSheafIso (e : D ≅ D') :
    (sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.topology D')).obj (ChartSite.EtaleChart.structureSheaf D) ≅
        ChartSite.EtaleChart.structureSheaf D' where
  hom := ⟨structureSheafPullback (𝟭 I) (overId e)⟩
  inv := ⟨{
    app := fun W => ModuleCat.ofHom
      (X := (ChartSite.EtaleChart.structureSheaf D').obj.obj W)
      (Y := (ChartSite.EtaleChart.structureSheaf D).obj.obj (op ((chartsMap e).obj W.unop)))
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => congrArg (fun t : W.unop.W.left.unop =>
          t * (show W.unop.W.left.unop from x))
            (RingHom.congr_fun (scalars_chartsMap e W.unop).symm a) }
    naturality := fun _ _ _ => rfl }⟩
  hom_inv_id := by rfl
  inv_hom_id := by rfl

/-- On `Γ(W, O_W)` the isomorphism of structure sheaves is the identity. -/
theorem structureSheafIso_apply (e : D ≅ D') (Y : ChartSite.EtaleChart D') (x : Y.W.left.unop) :
    (structureSheafIso e).hom.hom.app (op Y) x = x := by rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The unit `1` of the structure sheaf goes to the
unit. -/
theorem structureSheafIso_one (e : D ≅ D') (Y : ChartSite.EtaleChart D') :
    (structureSheafIso e).hom.hom.app (op Y) (1 : Y.W.left.unop) = (1 : Y.W.left.unop) := by rfl

end Structure

/-! ### The whole charts -/

section Whole

/-- The chart `W = Spec D'_i`, regarded over `D`, is isomorphic to `Spec D_i` by `e`. -/
@[expose] def wholeIso (e : D ≅ D') (i : I) :
    (chartsMap e).obj (ChartSite.EtaleChart.whole D' i) ≅ ChartSite.EtaleChart.whole D i where
  hom := wholeReindex (𝟭 I) (overId e) i
  inv := ⟨𝟙 _, CommRingCat.ofHom (e.inv.app i).hom.toRingHom, by
    erw [ChartSite.chartSchemeMap_id, Category.comp_id]
    refine (congrArg (Spec.map _ ≫ ·) ((chartsMap_hom e (ChartSite.EtaleChart.whole D' i)).trans
      (Category.id_comp _))).trans ((Spec.map_comp _ _).symm.trans ?_)
    exact (congrArg (fun t => Spec.map (CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom))
      (e.hom_inv_id_app i)).trans (Spec.map_id _)⟩
  hom_inv_id := ChartSite.EtaleChart.Hom.ext (Category.comp_id _)
    (CommRingCat.hom_ext (RingHom.ext fun x =>
      (congrArg (fun t => (e.hom.app i).hom ((e.inv.app i).hom t)) rfl).trans
        (ConcreteCategory.congr_hom (e.inv_hom_id_app i) x)))
  inv_hom_id := ChartSite.EtaleChart.Hom.ext (Category.comp_id _)
    (CommRingCat.hom_ext (RingHom.ext fun x => ConcreteCategory.congr_hom (e.hom_inv_id_app i) x))

/-- The isomorphism of whole charts is `e` on rings. -/
theorem wholeIso_pullback (e : D ≅ D') (i : I) (x : D.obj i) :
    (wholeIso e i).hom.pullback x = (e.hom.app i).hom x := by rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147: "the identifications are compatible with
substitutions". The isomorphisms of the whole charts commute with the maps of indices. -/
theorem wholeIso_natural (e : D ≅ D') {i j : I} (g : i ⟶ j) :
    (chartsMap e).map (ChartSite.EtaleChart.wholeMap D' g) ≫ (wholeIso e i).hom =
      (wholeIso e j).hom ≫ ChartSite.EtaleChart.wholeMap D g :=
  hom_whole_ext D ((Category.id_comp g).trans (Category.comp_id g).symm)

/-- On the whole charts the isomorphism of structure sheaves is `e`: restriction of the section
`x ∈ D_i` of the structure sheaf of `D` over `Spec D_i` gives the section `e(x)` over `Spec D'_i`.
-/
theorem structureSheafIso_whole (e : D ≅ D') (i : I) (x : D.obj i) :
    (structureSheafIso e).hom.hom.app (op (ChartSite.EtaleChart.whole D' i))
      ((ChartSite.EtaleChart.structureSheaf D).obj.map (wholeIso e i).hom.op x) =
        (e.hom.app i).hom x := by rfl

end Whole

/-! ### The Zariski version -/

section Zariski

/-- The change of charts preserves the charts `W → Spec D_i` which are open immersions. -/
theorem openCharts_chartsMap (e : D ≅ D') (Y : ChartSite.EtaleChart D')
    (hY : ChartSite.openCharts D' Y) : ChartSite.openCharts D ((chartsMap e).obj Y) := by
  have h : IsOpenImmersion Y.W.hom := hY
  have h' : IsIso (schemeIso (𝟭 I) (overId e) Y.index).hom := inferInstance
  exact inferInstanceAs (IsOpenImmersion (Y.W.hom ≫ (schemeIso (𝟭 I) (overId e) Y.index).hom))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the site of Proposition II.2.1.2.2, p. 159.
The change of charts on the Zariski version of the site. -/
@[expose] def zariskiChartsMap (e : D ≅ D') :
    ChartSite.ZariskiChart D' ⥤ ChartSite.ZariskiChart D :=
  (ChartSite.openCharts D).lift (ChartSite.ZariskiChart.toEtale D' ⋙ chartsMap e)
    (fun Y => openCharts_chartsMap e Y.obj Y.property)

/-- The change of charts commutes with the inclusion of the Zariski version in the étale site. -/
theorem zariskiChartsMap_toEtale (e : D ≅ D') :
    zariskiChartsMap e ⋙ ChartSite.ZariskiChart.toEtale D =
      ChartSite.ZariskiChart.toEtale D' ⋙ chartsMap e := by rfl

/-- The equivalence of the Zariski versions of the sites. -/
@[expose] def zariskiChartsEquivalence (e : D ≅ D') :
    ChartSite.ZariskiChart D' ≌ ChartSite.ZariskiChart D where
  functor := zariskiChartsMap e
  inverse := zariskiChartsMap e.symm
  unitIso := NatIso.ofComponents
    (fun Y => (ChartSite.openCharts D').isoMk (X := Y)
      (Y := (zariskiChartsMap e.symm).obj ((zariskiChartsMap e).obj Y)) (chartsUnit e Y.obj))
    (fun g => ObjectProperty.hom_ext _ (chartsUnit_natural e g.hom))
  counitIso := NatIso.ofComponents
    (fun Y => (ChartSite.openCharts D).isoMk
      (X := (zariskiChartsMap e).obj ((zariskiChartsMap e.symm).obj Y)) (Y := Y)
        (chartsUnit e.symm Y.obj).symm)
    (fun g => ObjectProperty.hom_ext _ (chartsUnit_inv_natural e.symm g.hom))
  functor_unitIso_comp Y := ObjectProperty.hom_ext _ (chartsUnit_triangle e Y.obj)

/-- The change of Zariski charts is an equivalence of categories. -/
instance instIsEquivalenceZariskiChartsMap (e : D ≅ D') : (zariskiChartsMap e).IsEquivalence :=
  (zariskiChartsEquivalence e).isEquivalence_functor

/-- A sieve of the Zariski version is covering exactly when its restriction along the change of
charts is. -/
theorem mem_topology_zariskiChartsMap (e : D ≅ D') (Y : ChartSite.ZariskiChart D')
    (S : Sieve ((zariskiChartsMap e).obj Y)) :
    S ∈ ChartSite.ZariskiChart.topology D ((zariskiChartsMap e).obj Y) ↔
      S.functorPullback (zariskiChartsMap e) ∈ ChartSite.ZariskiChart.topology D' Y := by
  constructor
  · intro h x
    obtain ⟨W, hW, v, hv, hx⟩ := h x
    let Z : ChartSite.EtaleChart D := ⟨Y.obj.index, W⟩
    let Z' := (chartsMap e.symm).obj Z
    have hZ : ChartSite.openCharts D' Z' := openCharts_chartsMap e.symm Z hW
    have hv' : Spec.map v.left.unop ≫ Y.obj.W.hom = Z'.W.hom := by
      refine (congrArg (Spec.map v.left.unop ≫ ·) (chartsMap_symm_hom e Y.obj)).symm.trans ?_
      rw [chartsMap_hom e.symm]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (ChartSite.EtaleChart.affineEtale_w v)).trans (chartsMap_hom e.symm Z).symm)
    let v' : Z'.W ⟶ Y.obj.W := MorphismProperty.CostructuredArrow.homMk v.left trivial hv'
    refine ⟨Z'.W, hZ, v', ?_, hx⟩
    have he : (zariskiChartsMap e).map (Y.openSubchart hZ v') =
        (ChartSite.openCharts D).homMk (X := (zariskiChartsMap e).obj ⟨⟨Y.obj.index, Z'.W⟩, hZ⟩)
          (Y := ⟨Z, hW⟩) (chartsUnit e.symm Z).inv ≫
            ((zariskiChartsMap e).obj Y).openSubchart hW v :=
      ObjectProperty.hom_ext _ (ChartSite.EtaleChart.Hom.ext
        (Category.id_comp (𝟙 Y.obj.index)).symm (Category.comp_id v.left.unop).symm)
    exact (congrArg (fun g => S g) he).mpr (S.downward_closed hv _)
  · intro h x
    obtain ⟨W, hW, v, hv, hx⟩ := h x
    exact ⟨_, openCharts_chartsMap e ⟨Y.obj.index, W⟩ hW,
      (etaleComp (schemeIso (𝟭 I) (overId e) Y.obj.index).hom).map v,
      (congrArg (fun g => S g) (ObjectProperty.hom_ext _
        (reindexCharts_vertical (𝟭 I) (overId e) Y.obj v))).mp hv, hx⟩

/-- The change of Zariski charts is cocontinuous. -/
instance instIsCocontinuousZariskiChartsMap (e : D ≅ D') : (zariskiChartsMap e).IsCocontinuous
    (ChartSite.ZariskiChart.topology D') (ChartSite.ZariskiChart.topology D) where
  cover_lift {Y S} h := (mem_topology_zariskiChartsMap e Y S).mp h

/-- The change of Zariski charts is continuous. -/
instance instIsContinuousZariskiChartsMap (e : D ≅ D') : (zariskiChartsMap e).IsContinuous
    (ChartSite.ZariskiChart.topology D') (ChartSite.ZariskiChart.topology D) :=
  have : (zariskiChartsEquivalence e.symm).functor.IsCocontinuous
      (ChartSite.ZariskiChart.topology D) (ChartSite.ZariskiChart.topology D') :=
    instIsCocontinuousZariskiChartsMap e.symm
  (zariskiChartsEquivalence e.symm).toAdjunction.isContinuous_of_isCocontinuous _ _

end Zariski

end Masullo.PartII.Chapter2.ChangeOfEnvelope
