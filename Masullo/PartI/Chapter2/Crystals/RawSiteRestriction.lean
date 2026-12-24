module

public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Charts
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmallCharts
import Masullo.PartI.Chapter2.Crystals.RawSiteRestriction_Imports

/-!
# Restriction from all smooth affine sources (Complete I.2.1.2.1, pp. 55–56)

The affine étale charts sit in a small model of all maps to `X` from smooth
affines. Restriction of the raw site along this inclusion computes the
cohomology of the structure sheaf. The proof first passes to the normalized
diagram on labels. It uses nonempty Zariski descent only for the affine
rule, after the limits in precision and simplex degree.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.RawSiteRestriction

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.Complete.Globalisation PairedSite Descent.SmallCharts

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "Sp" => Functor.rightOp (smoothRings.ι.op ⋙ Scheme.Spec)
local notation "U₀" => Descent.SmallCharts.U
local notation "Sources" X => CostructuredArrow U₀ (ObjectProperty.FullSubcategory.obj X)

public section
section Tests
variable (X : SmSch)

/-- The small smooth affine representative of an étale chart, with its map to `X`. -/
@[expose] def chartSource : (Chart X)ᵒᵖ ⥤ Sources X :=
  ((etaleRings X).op ⋙ equiv.inverse).toCostructuredArrow U₀ X.obj
    (fun i => (specIso ((etaleRings X).obj i.unop)).hom ≫ ((chartScheme X).obj i.unop).unop.hom)
    (fun {i j} f => by
      erw [← Category.assoc, specIso_hom_naturality ((etaleRings X).map f.unop), Category.assoc]
      exact congrArg (_ ≫ ·) (ChartSite.EtaleChart.affineEtale_w ((chartScheme X).map f.unop).unop))

/-- All smooth affine sources, with the small étale charts also named explicitly so
that restriction preserves their actual coordinate rings and finite generating sets. -/
@[expose] def testSources : Type :=
  InducedCategory (Sources X) (Sum.elim id (chartSource X).obj)

instance instSmallCategoryTestSources : SmallCategory (testSources X) :=
  inferInstanceAs (SmallCategory (InducedCategory (Sources X) (Sum.elim id (chartSource X).obj)))

/-- Forget the extra names for the étale objects. -/
@[expose] def forgetNames : testSources X ⥤ Sources X :=
  inducedFunctor (Sum.elim id (chartSource X).obj)

/-- The extra objects give an equivalent model of the comma category. -/
instance instEquivalenceForgetNames : (forgetNames X).IsEquivalence where
  full := (fullyFaithfulInducedFunctor (Sum.elim id (chartSource X).obj)).full
  faithful := (fullyFaithfulInducedFunctor (Sum.elim id (chartSource X).obj)).faithful
  essSurj := ⟨fun j => ⟨(Sum.inl j : (Sources X) ⊕ (Chart X)ᵒᵖ), ⟨Iso.refl j⟩⟩⟩

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Reconstruction: all smooth affine
sources of maps to `X`, in the direction of ring maps. -/
@[expose] def tests : Type := (testSources X)ᵒᵖ

instance instSmallCategoryTests : SmallCategory (tests X) :=
  inferInstanceAs (SmallCategory (testSources X)ᵒᵖ)

/-- The source of a test, in the small model of smooth affines. -/
@[expose] def source : testSources X ⥤ C :=
  forgetNames X ⋙ CostructuredArrow.proj U₀ X.obj

/-- The affine étale charts, in the direction of scheme maps. -/
@[expose] def includeCharts : (Chart X)ᵒᵖ ⥤ testSources X where
  obj i := (Sum.inr i : (Sources X) ⊕ (Chart X)ᵒᵖ)
  map g := InducedCategory.homMk ((chartSource X).map g)
  map_id i := InducedCategory.hom_ext ((chartSource X).map_id i)
  map_comp g h := InducedCategory.hom_ext ((chartSource X).map_comp g h)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The inclusion of affine étale charts
among all tests over `X`, in the direction of restriction. -/
@[expose] def inc : Chart X ⥤ tests X := (includeCharts X).rightOp

/-- Coordinate rings before identifying the chosen representatives. -/
@[expose] def representativeRings : tests X ⥤ SmoothZ :=
  (source X).op ⋙ equiv.leftOp.functor

/-- The original coordinate ring for a named étale chart. -/
@[expose] def testRing (i : tests X) : SmoothZ :=
  Sum.elim (fun j : Sources X => (equiv.functor.obj j.left).unop)
    (fun c : (Chart X)ᵒᵖ => (etaleRings X).obj c.unop) i.unop

/-- Identify each representative with its test ring by the counit. -/
@[expose] def ringIso (i : tests X) : (representativeRings X).obj i ≅ testRing X i :=
  Sum.rec (motive := fun j : (Sources X) ⊕ (Chart X)ᵒᵖ =>
      (representativeRings X).obj (op j) ≅ testRing X (op j))
    (fun _ => Iso.refl _) (fun c => equiv.leftOp.counitIso.app ((etaleRings X).obj c.unop)) i.unop

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Coordinate rings and pullbacks
on the small category of tests. -/
@[expose] def R : tests X ⥤ SmoothZ :=
  (representativeRings X).copyObj (testRing X) (ringIso X)

/-- The representative rings identify naturally with the rings used for the site. -/
@[expose] def representativeIso : representativeRings X ≅ R X :=
  (representativeRings X).isoCopyObj (testRing X) (ringIso X)

/-- The restriction to named charts recovers their given coordinate rings. -/
theorem inc_rings : inc X ⋙ R X = etaleRings X := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j g
  let e := equiv.leftOp.counitIso
  have h := e.hom.naturality ((etaleRings X).map g)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrArg (e.inv.app _ ≫ ·) h).trans (e.inv_hom_id_app_assoc _ _)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Reconstruction: the same finite
presentations, simplex positions and precisions on all smooth affine sources. -/
@[expose] def testDiagram := chartAlgebras (R X)

/-- The test site uses the same chart algebras as the affine étale site. -/
theorem testDiagram_def : testDiagram X = chartAlgebras (R X) := rfl

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Reconstruction: restrict the raw
structure sheaf cohomology along the inclusion of the affine étale charts. -/
@[expose] def restrictTests : ChartSite.siteCohomology (testDiagram X) ⟶ cohomology X :=
  siteLabelRestriction (inc X) (R X) (inc_rings X)

/-- The map on raw cohomology is the labelled site restriction. -/
theorem restrictTests_def :
    restrictTests X = siteLabelRestriction (inc X) (R X) (inc_rings X) := rfl

end Tests
end

/-! ## Descent for injective nonempty-Zariski sheaves

We need the local cones and the conservative family of points used in
`Comparison_Models` before totalization. The following private arguments
are adapted from that file. They apply to the underlying diagrams of an
injective sheaf, including its value on the empty affine.
-/

section Geometry
open Comparison

private theorem exists_empty_chart : ∃ c : C, IsEmpty ((U₀).obj c) := by
  let Y : Scheme.{0} := ∅
  have he : IsEmpty Y := by infer_instance
  have h : IsOpenImmersion (specZIsTerminal.from Y) := isOpenImmersion_of_isEmpty _
  have hs : Smooth (specZIsTerminal.from Y) := inferInstance
  obtain ⟨c, ⟨e⟩⟩ := essImage_U_iff.mpr ⟨inferInstance, hs⟩
  exact ⟨c, ⟨fun x => he.false (e.hom x)⟩⟩

private theorem chartRightOre : GrothendieckTopology.RightOreCondition C := by
  intro X Y Z f g
  obtain ⟨c, hc⟩ := exists_empty_chart
  let t := isInitialOfIsEmpty (X := (U₀).obj c)
  refine ⟨c, (U₀).preimage (t.to ((U₀).obj Y)), (U₀).preimage (t.to ((U₀).obj Z)), ?_⟩
  apply (U₀).map_injective
  exact t.hom_ext _ _

private theorem open_refinement {A B T : C} (f : B ⟶ A) (g : T ⟶ A)
    (hg : IsOpenImmersion ((U₀).map g)) (x : (U₀).obj B) (y : (U₀).obj T)
    (hxy : (U₀).map f x = (U₀).map g y) :
    ∃ (E : C) (a : E ⟶ B) (b : E ⟶ T), a ≫ f = b ≫ g ∧
      IsOpenImmersion ((U₀).map a) ∧ x ∈ Set.range ((U₀).map a) := by
  obtain ⟨w, hx, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  let p := pullback.fst ((U₀).map f) ((U₀).map g)
  have hp : IsOpenImmersion p := inferInstance
  have hs : Smooth (specZIsTerminal.from (pullback ((U₀).map f) ((U₀).map g))) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from (pullback ((U₀).map f) ((U₀).map g)))
      (p ≫ specZIsTerminal.from ((U₀).obj B))]
    infer_instance
  obtain ⟨E, j, hj, ⟨z, hz⟩⟩ := exists_openImmersion_chart hs w
  let a := (U₀).preimage (j ≫ p)
  let b := (U₀).preimage (j ≫ pullback.snd ((U₀).map f) ((U₀).map g))
  have ha : (U₀).map a = j ≫ p := (U₀).map_preimage _
  have hb : (U₀).map b = j ≫ pullback.snd ((U₀).map f) ((U₀).map g) := (U₀).map_preimage _
  refine ⟨E, a, b, ?_, ?_, z, ?_⟩
  · apply (U₀).map_injective
    rw [(U₀).map_comp, (U₀).map_comp, ha, hb, Category.assoc, Category.assoc, pullback.condition]
  · rw [ha]
    infer_instance
  · rw [ha, Scheme.Hom.comp_apply, hz]
    exact hx

section

variable (X : SmSch)
local notation "V[" X "]" => Functor.unop (Descent.chartRings X ⋙ Sp)
local notation "E[" X "]" => Scheme.AffineEtale.Spec (ObjectProperty.FullSubcategory.obj X)
local notation "F[" X "]" => Scheme.Etale.forget (ObjectProperty.FullSubcategory.obj X)

private def etaleAugmentation : V[X] ⟶ (Functor.const X.obj.AffineEtale).obj X.obj where
  app c := c.hom
  naturality _ _ g := by
    change Spec.map g.left.unop ≫ _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    exact ChartSite.EtaleChart.affineEtale_w g

variable {K : Type} [SmallCategory K] [FinCategory K] (d : K ⥤ X.obj.AffineEtale)
local notation "W[" X "," d "]" => limit (d ⋙ E[X])

private def coneLeg {R : CommRingCat.{0}} (j : Spec R ⟶ (W[X,d]).left) [Etale j] (k : K) :
    (Scheme.AffineEtale.mk (j ≫ (W[X,d]).hom)) ⟶ d.obj k :=
  MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage (j ≫ (limit.π (d ⋙ E[X]) k).left)).op trivial (by
      refine (congrArg (· ≫ (d.obj k).hom) (Spec.map_preimage _)).trans ?_
      exact (Category.assoc _ _ _).trans
        (congrArg (j ≫ ·) (Over.w ((F[X]).map (limit.π (d ⋙ E[X]) k)))))

private def chartCone {R : CommRingCat.{0}} (j : Spec R ⟶ (W[X,d]).left) [Etale j] : Cone d where
  pt := Scheme.AffineEtale.mk (j ≫ (W[X,d]).hom)
  π := {
    app := coneLeg X d j
    naturality := by
      intro i k a
      erw [Functor.const_obj_map, Category.id_comp]
      symm
      apply MorphismProperty.CostructuredArrow.Hom.ext
      apply Quiver.Hom.unop_inj
      apply Spec.map_injective
      have he : (coneLeg X d j i ≫ d.map a).left.unop =
          (d.map a).left.unop ≫ (coneLeg X d j i).left.unop := rfl
      erw [he, Spec.map_comp]
      dsimp only [coneLeg]
      erw [Spec.map_preimage, Spec.map_preimage, Category.assoc]
      exact congrArg (j ≫ ·) (congrArg (fun h => h.left) (limit.w (d ⋙ E[X]) a)) }

private theorem chartCone_map {R : CommRingCat.{0}} (j : Spec R ⟶ (W[X,d]).left) [Etale j] (k : K) :
    (V[X]).map ((chartCone X d j).π.app k) = j ≫ (limit.π (d ⋙ E[X]) k).left :=
  Spec.map_preimage _

variable {A : C} (f : (U₀).obj A ⟶ X.obj)
  (l : (Functor.const K).obj ((U₀).obj A) ⟶ d ⋙ V[X])

private def sourceCone
    (hl : ∀ k, l.app k ≫ (etaleAugmentation X).app (d.obj k) = f) : Cone (d ⋙ E[X] ⋙ F[X]) where
  pt := Over.mk f
  π := {
    app k := Over.homMk (l.app k) (hl k)
    naturality := by
      intro i k a
      apply Over.OverMorphism.ext
      exact l.naturality a }

private def toLimit
    (hl : ∀ k, l.app k ≫ (etaleAugmentation X).app (d.obj k) = f) : Over.mk f ⟶ (F[X]).obj (W[X,d]) :=
  (isLimitOfPreserves F[X] (limit.isLimit (d ⋙ E[X]))).lift (sourceCone X d f l hl)

private theorem toLimit_fac
    (hl : ∀ k, l.app k ≫ (etaleAugmentation X).app (d.obj k) = f) (k : K) :
    (toLimit X d f l hl).left ≫ (limit.π (d ⋙ E[X]) k).left = l.app k :=
  congrArg Over.Hom.left ((isLimitOfPreserves F[X] (limit.isLimit (d ⋙ E[X]))).fac
    (sourceCone X d f l hl) k)

/-- A finite diagram of affine étale factorizations has a limit in the
étale category. Cover that limit by affine opens and pull back to the source
chart, retaining the empty affine to obtain a nonempty sieve. -/
private theorem covers_localCones (f : (U₀).obj A ⟶ X.obj)
    (l : (Functor.const K).obj ((U₀).obj A) ⟶ d ⋙ V[X])
    (hl : ∀ k, l.app k ≫ (etaleAugmentation X).app (d.obj k) = f) :
    localConeSieve (etaleAugmentation X) f d l ∈ nonemptyZariski A := by
  rw [mem_nonemptyZariski]
  let g : (U₀).obj A ⟶ (W[X,d]).left := (toLimit X d f l hl).left
  have hg : g ≫ (W[X,d]).hom = f := Over.w (toLimit X d f l hl)
  constructor
  · obtain ⟨B, hB⟩ := exists_empty_chart
    let t := isInitialOfIsEmpty (X := (U₀).obj B)
    let b := (U₀).preimage (t.to ((U₀).obj A))
    let j := (specPUnitIsInitial : IsInitial (Spec (.of PUnit))).to (W[X,d]).left
    have : IsOpenImmersion j := isOpenImmersion_of_isEmpty _
    refine ⟨B, b, chartCone X d j, t.to _, t.hom_ext _ _, fun k => t.hom_ext _ _⟩
  · intro x
    obtain ⟨R, j, hj, y, hy⟩ := (W[X,d]).left.exists_Spec_apply_eq (g x)
    let pull := pullback.fst g j
    have hp : IsOpenImmersion pull := inferInstance
    have hs : Smooth (specZIsTerminal.from (pullback g j)) := by
      rw [specZIsTerminal.hom_ext (specZIsTerminal.from (pullback g j))
        (pull ≫ specZIsTerminal.from ((U₀).obj A))]
      infer_instance
    obtain ⟨w, hx, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    obtain ⟨B, k, hk, ⟨z, hz⟩⟩ := exists_openImmersion_chart hs w
    let b := (U₀).preimage (k ≫ pull)
    let r := k ≫ pullback.snd g j
    have hb : (U₀).map b = k ≫ pull := (U₀).map_preimage _
    have hrg : r ≫ j = (U₀).map b ≫ g := by
      erw [hb, Category.assoc, Category.assoc]
      exact congrArg (k ≫ ·) (pullback.condition (f := g) (g := j)).symm
    refine ⟨B, b, ⟨chartCone X d j, r, ?_, fun i => ?_⟩, ?_, z, ?_⟩
    · change r ≫ j ≫ (W[X,d]).hom = _
      erw [← Category.assoc, hrg, Category.assoc, hg]
    · erw [chartCone_map, ← Category.assoc, hrg, Category.assoc, toLimit_fac]
    · rw [hb]
      infer_instance
    · erw [hb, Scheme.Hom.comp_apply, hz]
      exact hx

/-- The local cone criterion holds for the affine étale chart diagram. -/
private theorem etale_hasLocalCones : HasLocalCones (etaleAugmentation X) :=
  fun _ f _ _ _ d l hl => covers_localCones X d f l hl

end

section Neighbourhoods

/-- The usual neighbourhood filters detect open covers. On the empty
chart the identity still has to lift locally, detecting nonemptiness. -/
private theorem enoughPoints :
    (⊤ : ObjectProperty (GrothendieckTopology.Point.{0}
      nonemptyZariski)).IsConservativeFamilyOfPoints := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro A S hs
  have h (x : (U₀).obj A) : ∃ (B : C) (f : B ⟶ A),
      S f ∧ IsOpenImmersion ((U₀).map f) ∧ x ∈ Set.range ((U₀).map f) := by
    refine Presentation.neighbourhood hs
      (fun _ f => IsOpenImmersion ((U₀).map f) ∧ x ∈ Set.range ((U₀).map f)) ?_ ?_ ?_ ?_
    · rw [(U₀).map_id]
      exact ⟨inferInstance, x, rfl⟩
    · rintro B f ⟨hf, _⟩
      exact (U₀).mono_of_mono_map (f := f) inferInstance
    · rintro B T f g ⟨hf, y, hy⟩ ⟨hg, z, hz⟩
      obtain ⟨E, a, b, e, ha, w, hw⟩ := open_refinement f g hg y z (hy.trans hz.symm)
      refine ⟨E, a, b, e, ?_⟩
      rw [(U₀).map_comp]
      exact ⟨inferInstance, w, by rw [Scheme.Hom.comp_apply, hw, hy]⟩
    · rintro B f ⟨hf, y, hy⟩ R hR
      obtain ⟨T, a, ha, ho, z, hz⟩ := ((mem_nonemptyZariski R).mp hR).2 y
      refine ⟨T, a, ha, ?_⟩
      rw [(U₀).map_comp]
      exact ⟨inferInstance, z, by rw [Scheme.Hom.comp_apply, hz, hy]⟩
  refine (mem_nonemptyZariski S).mpr ⟨?_, h⟩
  cases isEmpty_or_nonempty ((U₀).obj A) with
  | inr he =>
    obtain ⟨B, f, hf, _⟩ := h he.some
    exact ⟨B, f, hf⟩
  | inl he =>
    have hm {B : C} (f : B ⟶ A) (_ : True) : Mono f := by
      have : IsEmpty ((U₀).obj B) := ⟨fun x => he.false ((U₀).map f x)⟩
      have : IsOpenImmersion ((U₀).map f) := isOpenImmersion_of_isEmpty _
      exact (U₀).mono_of_mono_map (f := f) inferInstance
    obtain ⟨B, f, hf, _⟩ := Presentation.neighbourhood hs (fun _ _ => True) trivial hm
      (fun f g _ _ => by
        obtain ⟨E, a, b, e⟩ := chartRightOre f g
        exact ⟨E, a, b, e, trivial⟩)
      (fun _ _ R hR => by
        obtain ⟨T, a, ha⟩ := ((mem_nonemptyZariski R).mp hR).1
        exact ⟨T, a, ha, trivial⟩)
    exact ⟨B, f, hf⟩

end Neighbourhoods

section Presentations
variable {I : Type} [SmallCategory I] {J : Type*} [Category.{0} J]
  {Y : Scheme.{0}} {q : I ⥤ C} {V : J ⥤ Scheme.{0}}

/-- Reindexing the presentation by an equivalent small category and
choosing representatives for its charts preserve the local cone property. -/
private theorem reindexLocal {F : I ⥤ Scheme.{0}} (e : I ≌ J) (i : F ≅ e.functor ⋙ V)
    (p : V ⟶ (Functor.const J).obj Y) (hp : HasLocalCones p) :
    HasLocalCones (V := F) (Y := Y) (i.hom ≫ Functor.whiskerLeft e.functor p) := by
  intro A f K _ _ d l hl
  let l' : (Functor.const K).obj ((U₀).obj A) ⟶ (d ⋙ e.functor) ⋙ V :=
    l ≫ Functor.whiskerLeft d i.hom
  have hl' (k : K) : l'.app k ≫ p.app ((d ⋙ e.functor).obj k) = f := by
    exact (Category.assoc _ _ _).trans (hl k)
  refine nonemptyZariski.superset_covering ?_ (hp A f K (d ⋙ e.functor) l' hl')
  intro B b hb
  obtain ⟨c, r, hr, hr'⟩ := hb
  let j := e.functor.objPreimage c.pt
  let w : e.functor.obj j ≅ c.pt := e.functor.objObjPreimageIso c.pt
  let t (k : K) : j ⟶ d.obj k := e.functor.preimage (w.hom ≫ c.π.app k)
  have ht (k : K) : e.functor.map (t k) = w.hom ≫ c.π.app k := e.functor.map_preimage _
  let c' : Cone d := {
    pt := j
    π := {
      app := t
      naturality := by
        intro k m u
        erw [Functor.const_obj_map, Category.id_comp]
        apply e.functor.map_injective
        rw [Functor.map_comp, ht, ht, Category.assoc]
        exact congrArg (w.hom ≫ ·) (c.w u).symm } }
  refine ⟨c', r ≫ V.map w.inv ≫ i.inv.app j, ?_, ?_⟩
  · have h : V.map w.inv ≫ p.app (e.functor.obj j) = p.app c.pt :=
      (p.naturality w.inv).trans (Category.comp_id _)
    change (r ≫ V.map w.inv ≫ i.inv.app j) ≫ i.hom.app j ≫ p.app (e.functor.obj j) = _
    rw [Category.assoc, Category.assoc, ← Category.assoc (i.inv.app j), i.inv_hom_id_app,
      Category.id_comp, h, hr]
  · intro k
    have h : i.inv.app j ≫ F.map (t k) =
        V.map (e.functor.map (t k)) ≫ i.inv.app (d.obj k) := (i.inv.naturality (t k)).symm
    have h' : V.map w.inv ≫ V.map (e.functor.map (t k)) = V.map (c.π.app k) := by
      rw [← V.map_comp, ht, w.inv_hom_id_assoc]
    have he : l'.app k ≫ i.inv.app (d.obj k) = l.app k := by
      change (l.app k ≫ i.hom.app (d.obj k)) ≫ i.inv.app (d.obj k) = _
      erw [Category.assoc, i.hom_inv_id_app, Category.comp_id]
    change (r ≫ V.map w.inv ≫ i.inv.app j) ≫ F.map (t k) = _
    rw [Category.assoc, Category.assoc, h, ← Category.assoc (V.map w.inv), h',
      ← Category.assoc, hr', Category.assoc, he]

/-- Use the three finite indexing shapes needed to glue sections and
to refine cospans and equalize parallel arrows in the fibres. -/
private theorem localShapes (p : q ⋙ U₀ ⟶ (Functor.const I).obj Y)
    (hp : HasLocalCones p) : Presentation.Local nonemptyZariski U₀ q p where
  cover {A} f := by
    let d : Discrete (Fin 0) ⥤ I := Discrete.functor (fun k => Fin.elim0 k)
    let l : (Functor.const _).obj ((U₀).obj A) ⟶ d ⋙ q ⋙ U₀ :=
      Discrete.natTrans (fun k => Fin.elim0 k.as)
    refine ⟨_, hp A f _ d l (fun k => Fin.elim0 k.as), ?_⟩
    rintro B b ⟨c, r, hr, _⟩
    exact ⟨c.pt, (U₀).preimage r, by rw [(U₀).map_preimage]; exact hr⟩
  pair {A i j} f g h := by
    let d : Discrete Bool ⥤ I := Discrete.functor (fun x => if x then i else j)
    let l : (Functor.const _).obj ((U₀).obj A) ⟶ d ⋙ q ⋙ U₀ :=
      Discrete.natTrans (by rintro ⟨_ | _⟩; exacts [(U₀).map g, (U₀).map f])
    have hl (k) : l.app k ≫ p.app (d.obj k) = (U₀).map f ≫ p.app i := by
      rcases k with ⟨_ | _⟩
      · exact h.symm
      · rfl
    refine ⟨_, hp A _ _ d l hl, ?_⟩
    rintro B b ⟨c, r, _, hc⟩
    refine ⟨c.pt, c.π.app ⟨true⟩, c.π.app ⟨false⟩, (U₀).preimage r, ?_, ?_⟩
    · apply (U₀).map_injective
      rw [(U₀).map_comp, (U₀).map_comp, (U₀).map_preimage]
      exact hc ⟨true⟩
    · apply (U₀).map_injective
      rw [(U₀).map_comp, (U₀).map_comp, (U₀).map_preimage]
      exact hc ⟨false⟩
  parallel {A i j} u v f h := by
    let d := parallelPair u v
    let l : (Functor.const WalkingParallelPair).obj ((U₀).obj A) ⟶ d ⋙ q ⋙ U₀ :=
      parallelPairHomMk ((U₀).map f) ((U₀).map (f ≫ q.map u))
        (by erw [Functor.const_obj_map, Category.id_comp, (U₀).map_comp]; rfl)
        (by erw [Functor.const_obj_map, Category.id_comp, h, (U₀).map_comp]; rfl)
    have hl (k) : l.app k ≫ p.app (d.obj k) = (U₀).map f ≫ p.app i := by
      cases k
      · rfl
      · change (U₀).map (f ≫ q.map u) ≫ p.app j = _
        have hu : (U₀).map (q.map u) ≫ p.app j = p.app i :=
          (p.naturality u).trans (Category.comp_id _)
        rw [(U₀).map_comp, Category.assoc, hu]
    refine ⟨_, hp A _ _ d l hl, ?_⟩
    rintro B b ⟨c, r, _, hc⟩
    refine ⟨c.pt, c.π.app .zero, (U₀).preimage r,
      (c.w WalkingParallelPairHom.left).trans (c.w WalkingParallelPairHom.right).symm, ?_⟩
    apply (U₀).map_injective
    rw [(U₀).map_comp, (U₀).map_comp, (U₀).map_preimage]
    exact hc .zero

end Presentations

section TestCones

variable (X : SmSch)

private def structureMaps : source X ⋙ U₀ ⟶ (Functor.const _).obj X.obj where
  app i := ((forgetNames X).obj i).hom
  naturality _ _ f := (CostructuredArrow.w ((forgetNames X).map f)).trans
    (Category.comp_id _).symm

/-- Every source already occurs in the test diagram. In particular a map to
`X` supplies a common factorization without shrinking the source. -/
private theorem tests_local :
    Presentation.Local nonemptyZariski U₀ (source X) (structureMaps X) where
  cover {A} f := by
    refine ⟨⊤, nonemptyZariski.top_mem _, fun B b _ =>
      ⟨(Sum.inl (CostructuredArrow.mk (S := U₀) f) : (Sources X) ⊕ (Chart X)ᵒᵖ), b, rfl⟩⟩
  pair {A i j} f g h := by
    let t := CostructuredArrow.mk (S := U₀) ((U₀).map f ≫ (structureMaps X).app i)
    let k : testSources X := (Sum.inl t : (Sources X) ⊕ (Chart X)ᵒᵖ)
    let u : k ⟶ i := InducedCategory.homMk (CostructuredArrow.homMk f rfl)
    let v : k ⟶ j := InducedCategory.homMk (CostructuredArrow.homMk g h.symm)
    exact ⟨⊤, nonemptyZariski.top_mem _, fun B b _ => ⟨k, u, v, b, rfl, rfl⟩⟩
  parallel {A i j} u v f h := by
    let t := CostructuredArrow.mk (S := U₀) ((U₀).map f ≫ (structureMaps X).app i)
    let k : testSources X := (Sum.inl t : (Sources X) ⊕ (Chart X)ᵒᵖ)
    let w : k ⟶ i := InducedCategory.homMk (CostructuredArrow.homMk f rfl)
    have e : w ≫ u = w ≫ v := (forgetNames X).map_injective (CostructuredArrow.hom_ext _ _ h)
    exact ⟨⊤, nonemptyZariski.top_mem _, fun B b _ => ⟨k, w, b, e, rfl⟩⟩

/-- Transport local cones for affine étale charts to their chosen representatives. -/
private theorem charts_local :
    Presentation.Local nonemptyZariski U₀ (includeCharts X ⋙ source X)
      (Functor.whiskerLeft (includeCharts X) (structureMaps X)) := by
  let e : (Chart X)ᵒᵖ ≌ X.obj.AffineEtale :=
    (equivSmallModel.{0} X.obj.AffineEtaleᵒᵖ).symm.leftOp
  let i : (includeCharts X ⋙ source X) ⋙ U₀ ≅ e.functor ⋙ (Descent.chartRings X ⋙ Sp).unop :=
    Functor.isoWhiskerLeft (etaleRings X).op factorIso
  exact localShapes _ (reindexLocal e i (etaleAugmentation X) (etale_hasLocalCones X))

/-- If the restricted cone is limiting, restriction of the limiting cone
is an isomorphism on its vertex. -/
private theorem pre_iso {I J : Type} [SmallCategory I] [SmallCategory J]
    {G : I ⥤ ModH} (v : J ⥤ I) (s : Cone G) (hs : IsLimit s)
    (ht : IsLimit (s.whisker v)) : IsIso (limit.pre G v) := by
  let a := (limit.isLimit G).conePointUniqueUpToIso hs
  let b := ht.conePointUniqueUpToIso (limit.isLimit (v ⋙ G))
  have e : limit.pre G v = a.hom ≫ b.hom := by
    refine limit.hom_ext fun j => ?_
    erw [limit.pre_π, Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
    exact (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit G) hs (v.obj j)).symm
  rw [e]
  infer_instance

/-- Both cones are restrictions of the very same cone over maps to `X`.
This statement about ordinary limits requires the sheaf hypothesis. -/
private theorem induced_pre_iso {I J : Type} [SmallCategory I] [SmallCategory J]
    (q : I ⥤ C) (p : q ⋙ U₀ ⟶ (Functor.const I).obj X.obj) (v : J ⥤ I)
    (h : Presentation.Local nonemptyZariski U₀ q p)
    (h' : Presentation.Local nonemptyZariski U₀ (v ⋙ q) (Functor.whiskerLeft v p))
    (G : Cᵒᵖ ⥤ ModH) (hG : Presheaf.IsSheaf nonemptyZariski G) :
    IsIso (limit.pre (q.op ⋙ G) v.op) := by
  let P := (CostructuredArrow.proj U₀ X.obj).op ⋙ G
  let s := limit.cone P
  have hs := Presentation.inducedLimit s h hG (limit.isLimit P)
  have ht := Presentation.inducedLimit s h' hG (limit.isLimit P)
  exact pre_iso v.op (Presentation.induced s p) hs ht

private theorem sections_iso (G : Cᵒᵖ ⥤ ModH) (hG : Presheaf.IsSheaf nonemptyZariski G) :
    IsIso (limit.pre ((source X).op ⋙ G) (inc X)) := by
  let e := (opOpEquivalence (Chart X)).symm
  let H := (source X).op ⋙ G
  have h := induced_pre_iso X _ _ _ (tests_local X) (charts_local X) G hG
  have h' : IsIso (limit.pre ((includeCharts X).op ⋙ H) e.functor) :=
    Functor.Initial.limit_pre_isIso _
  exact (congrArg IsIso (limit.pre_pre H (includeCharts X).op e.functor)).mp
    (IsIso.comp_isIso' h h')

end TestCones

end Geometry

/-! ## Restriction on the normalized complexes

The comparison must intertwine the given restriction of the site. We
adapt the private construction of the restriction lift in
`PairedSiteNaturalityExact_Comparison`. The two resolutions and the
isomorphism on normalized complexes give one presentation restriction,
with the required maps on global sections and on every finite level.
-/

section
variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E] [EnoughInjectives A] [EnoughInjectives B]
  {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : A ⥤ E} {G' : B ⥤ E} [G.Additive] [G'.Additive] (α : G ⟶ F ⋙ G')

private def exactComparison (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      G'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)) :=
  (derivedRestriction α).app _ ≫ G'.rightDerivedFunctorPlus.map ((exactDerivedFac F).hom.app K)

private theorem exactComparison_unit (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlusUnit.app K ≫ exactComparison α K =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus α).app K) ≫
        G'.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) := by
  rw [exactComparison, ← Category.assoc, derivedRestriction_unit, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [G'.rightDerivedFunctorPlus.map_id, Category.comp_id]

private theorem exactComparison_degreeZero (X : A) :
    exactComparison α (ChartSite.inDegreeZero X) ≫ G'.rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) :
        F.mapCochainComplexPlus.obj (ChartSite.inDegreeZero X) ⟶ ChartSite.inDegreeZero (F.obj X))) =
      derivedValue α (F := X) (𝟙 (F.obj X)) := by
  rw [exactComparison, derivedValue, Category.assoc, ← Functor.map_comp]
  dsimp only [restrictDegreeZero]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem exactComparison_natural {K L : CochainComplex.Plus A} (i : K ⟶ L) :
    G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫ exactComparison α L =
      exactComparison α K ≫ G'.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) := by
  have h := (exactDerivedFac F).hom.naturality i
  dsimp only [Functor.comp_map] at h
  rw [exactComparison, exactComparison, ← Category.assoc, (derivedRestriction α).naturality]
  dsimp only [Functor.comp_map]
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]

end

section
universe u v
section
open ChartSite
universe w w'
variable {A₀ : Type u} [CommRing A₀]
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  {S : Type w} {T : Type w'} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (P : B ⥤ S ⥤ ModuleCat.{u} A₀) (P' : E ⥤ T ⥤ ModuleCat.{u} A₀)
  [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S)
  (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (η : P ⋙ (Functor.whiskeringLeft _ _ _).obj v ⟶ F ⋙ P')

variable (α : P ⋙ lim ⟶ F ⋙ P' ⋙ lim)

/-- Resolve the source first, then resolve its image under the exact functor.
The composite through that image resolves the target and gives a strictly commuting square. -/
private theorem compatibleResolutions (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ (I : CochainComplex.Plus (InjectiveObject B)) (J : CochainComplex.Plus (InjectiveObject E))
      (i : K ⟶ (InjectiveObject.ι B).mapCochainComplexPlus.obj I)
      (j : L ⟶ (InjectiveObject.ι E).mapCochainComplexPlus.obj J)
      (l : F.mapCochainComplexPlus.obj ((InjectiveObject.ι B).mapCochainComplexPlus.obj I) ⟶
        (InjectiveObject.ι E).mapCochainComplexPlus.obj J),
      QuasiIso i.hom ∧ QuasiIso j.hom ∧
        k.hom ≫ j.hom = (F.mapHomologicalComplex _).map i.hom ≫ l.hom := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism B).RightResolution K))
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hi : QuasiIso i.hom := r.hw
  obtain ⟨s⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism E).RightResolution (F.mapCochainComplexPlus.obj I)))
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj s.X₁
  let l : F.mapCochainComplexPlus.obj I ⟶ J := s.w
  have hl : QuasiIso l.hom := s.hw
  let j : L ⟶ J := ObjectProperty.homMk
    (k.inv ≫ (F.mapHomologicalComplex _).map i.hom ≫ l.hom)
  have hj : QuasiIso j.hom := by
    dsimp only [j, ObjectProperty.homMk_hom]
    infer_instance
  exact ⟨r.X₁, s.X₁, i, j, l, hi, hj, k.hom_inv_id_assoc _⟩

private theorem whisker_square {X Y : B} {X' Y' : E} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : F.obj X ⟶ X') (j : F.obj Y ⟶ Y') (h : F.map f ≫ j = i ≫ g) :
    Functor.whiskerLeft v (P.map f) ≫ η.app Y ≫ P'.map j =
      (η.app X ≫ P'.map i) ≫ P'.map g := by
  have nat : Functor.whiskerLeft v (P.map f) ≫ η.app Y = η.app X ≫ P'.map (F.map f) :=
    η.naturality f
  rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp, h]

/-- Pass from an isomorphism of complexes after reindexing to a restriction on resolutions. -/
private theorem liftRestriction
    (ha : ∀ X t, α.app X ≫ limit.π (P'.obj (F.obj X)) t =
      limit.π (P.obj X) (v.obj t) ≫ (η.app X).app t) (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ t : RestrictionLift P P' v K L, t.pull = exactComparison α K ≫
      (P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk k.hom)) ∧ ∀ n, t.base n =
      η.app (K.obj.X n) ≫ P'.map (k.hom.f n) := by
  obtain ⟨R, S', i, j, l₀, hi, hj, h⟩ := compatibleResolutions F K L k
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj R
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj S'
  let l : F.mapCochainComplexPlus.obj I ⟶ J := l₀
  have hi' : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  let a : (P ⋙ lim).mapCochainComplexPlus.obj I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj J :=
    α.mapCochainComplexPlus.app I ≫ (P' ⋙ lim).mapCochainComplexPlus.map l
  refine ⟨{
    base := fun n => η.app _ ≫ P'.map (k.hom.f n)
    base_chain := fun m n => whisker_square P P' v F η (K.obj.d m n) (L.obj.d m n)
      (k.hom.f m) (k.hom.f n) (k.hom.comm m n).symm
    I := I, J := J, i := i, j := j, qi := hi, qj := hj
    injI := fun n => (R.obj.X n).property
    injJ := fun n => (S'.obj.X n).property
    lift := fun n => η.app _ ≫ P'.map (l.hom.f n)
    chain := fun m n => whisker_square P P' v F η (I.obj.d m n) (J.obj.d m n)
      (l.hom.f m) (l.hom.f n) (l.hom.comm m n).symm
    square := fun n => whisker_square P P' v F η (i.hom.f n) (j.hom.f n)
      (k.hom.f n) (l.hom.f n) (congrArg (fun g => g.f n) h.symm)
    sections := a
    projections := fun n t => ?_
    pull := exactComparison α K ≫ (P' ⋙ lim).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom))
    invertible := inferInstance
    computes := ?_ }, rfl, fun _ => rfl⟩
  · suffices (α.app (I.obj.X n) ≫ lim.map (P'.map (l.hom.f n))) ≫
        limit.π (P'.obj (J.obj.X n)) t = limit.π (P.obj (I.obj.X n)) (v.obj t) ≫
          (η.app _ ≫ P'.map (l.hom.f n)).app t from this
    rw [Category.assoc, limit.map_π, ← Category.assoc, ha, Category.assoc, NatTrans.comp_app]
    rfl
  · have hsq : (ObjectProperty.homMk k.hom : F.mapCochainComplexPlus.obj K ⟶ L) ≫ j =
        F.mapCochainComplexPlus.map i ≫ l := ObjectProperty.hom_ext _ h
    have hn := (P' ⋙ lim).rightDerivedFunctorPlusUnit.naturality l
    dsimp only [Functor.comp_map] at hn
    dsimp only [a]
    rw [Category.assoc (exactComparison α K), ← Functor.map_comp, ← Functor.map_comp,
      hsq, DerivedCategory.Plus.Q.map_comp, Functor.map_comp, ← Category.assoc (exactComparison α K),
      ← exactComparison_natural, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
      exactComparison_unit, Category.assoc, ← hn, DerivedCategory.Plus.Q.map_comp, Category.assoc]

end

section
open ChartSite
variable {C C' : Type} [SmallCategory C] [SmallCategory C']
  (U : C' ⥤ C) (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)

local notation "W" => Functor.prod (Functor.prod U (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)
local notation "ModT" => (ModuleCat Habiro : Type 1)

private def preMap : (lim : (C ⥤ ModT) ⥤ ModT) ⟶
    (Functor.whiskeringLeft C' C ModT).obj U ⋙ lim where
  app X := limit.pre X U
  naturality _ _ f := limit.map_pre f U

private theorem extendIso {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (K : CochainComplex B ℕ) (L : CochainComplex E ℕ)
    (p : ∀ n, F.obj (K.X n) ≅ L.X n)
    (hp : ∀ n, (p n).hom ≫ L.d n (n+1) = F.map (K.d n (n+1)) ≫ (p (n+1)).hom) :
    ∃ k : (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
        L.extend ComplexShape.embeddingUpNat,
      ∀ a : ℕ, k.hom.f a ≫ (L.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom =
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫ (p a).hom := by
  let e := ComplexShape.embeddingUpNat
  let t : ∀ n : ℤ, F.obj ((K.extend e).X n) ≅ (L.extend e).X n := fun n =>
    if h : 0 ≤ n then
      F.mapIso (K.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫ p n.toNat ≪≫
        (L.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)).symm
    else (F.map_isZero (K.isZero_extend_X e n (fun i => by
      simp only [e, ComplexShape.embeddingUpNat_f]; omega))).iso
        (L.isZero_extend_X e n (fun i => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))
  have ht (a : ℕ) : t a = F.mapIso (K.extendXIso e (i := a) rfl) ≪≫ p a ≪≫
      (L.extendXIso e (i := a) rfl).symm := by
    dsimp only [t]
    rw [dite_eq_left (Int.natCast_nonneg a)]
    rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents t ?_, ?_⟩
  · intro i j hij
    suffices (t i).hom ≫ (L.extend e).d i j =
        F.map ((K.extend e).d i j) ≫ (t j).hom from this
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have hj : j = ((n+1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Eq.symm hij
      erw [hj, ht, ht, K.extend_d_eq e (i := n) (j := n+1) rfl rfl,
        L.extend_d_eq e (i := n) (j := n+1) rfl rfl]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id_map_assoc, ← Category.assoc (p n).hom, hp, Category.assoc]
    · exact (F.map_isZero (K.isZero_extend_X e i
        (fun a => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  · intro a
    suffices (t a).hom ≫ (L.extendXIso e (i := a) rfl).hom =
        F.map (K.extendXIso e (i := a) rfl).hom ≫ (p a).hom from this
    rw [ht]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

private def curryIso {B E G H₀ : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H₀] (V : B ⥤ E) {P : E × G ⥤ H₀} {Q : B × G ⥤ H₀}
    (f : V.prod (𝟭 G) ⋙ P ≅ Q) : V ⋙ Functor.curry.obj P ≅ Functor.curry.obj Q :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun g => f.app (b, g)) (by
    intro x y h
    have he : P.map (Prod.mkHom (V.map (𝟙 b)) h) ≫ f.hom.app (b,y) =
        f.hom.app (b,x) ≫ Q.map (Prod.mkHom (𝟙 b) h) :=
      f.hom.naturality (Prod.mkHom (𝟙 b) h)
    rw [V.map_id] at he
    exact he)) (fun h => NatTrans.ext (funext fun g => f.hom.naturality (Prod.mkHom h (𝟙 g))))

section
variable {A : Type u} [CommRing A]
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  (U : C' ⥤ C) (M : C ⥤ CosimplicialObject (ModuleCat.{u} A))
  (N : C' ⥤ CosimplicialObject (ModuleCat.{u} A)) (β : U ⋙ M ≅ N)

private def normalizedIso (n : ℕ) :
    U ⋙ (ChartSite.normalizedCochains M).X n ≅ (ChartSite.normalizedCochains N).X n :=
  NatIso.ofComponents (fun c =>
    { hom := ModuleCat.ofHom (((β.hom.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      inv := ModuleCat.ofHom (((β.inv.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.hom_inv_id_app c)) x.val))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.inv_hom_id_app c)) x.val)) })
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (ConcreteCategory.congr_hom (congrArg (fun g => g.app (.mk n)) (β.hom.naturality f)) x.val)))

private theorem normalizedIso_d (n : ℕ) :
    (normalizedIso U M N β n).hom ≫ (ChartSite.normalizedCochains N).d n (n+1) =
      Functor.whiskerLeft U ((ChartSite.normalizedCochains M).d n (n+1)) ≫
        (normalizedIso U M N β (n+1)).hom := by
  dsimp only [ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (normMap_cofaceSum (β.hom.app c) n x.val).symm))

end

/-- Reindexing commutes with completion in precision, normalization and extension by
zero. The resulting cochain isomorphism respects projection to every finite level. -/
private theorem reindexCochains :
    ∃ k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj, ∀ c (a : ℕ) r,
      (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let F := (Functor.whiskeringLeft C' C ModT).obj U
  let b : U ⋙ completedLevels D ≅ completedLevels (W ⋙ D) :=
    curryIso (P := Functor.curry.obj (levelModules D) ⋙ lim) U (Functor.isoWhiskerRight
      (curryIso (P := levelModules D) (U.prod (𝟭 SimplexCategory)) (Iso.refl (levelModules (W ⋙ D)))) lim)
  obtain ⟨k, hk⟩ := extendIso F (ChartSite.normalizedCochains (completedLevels D))
    (ChartSite.normalizedCochains (completedLevels (W ⋙ D))) (normalizedIso U _ _ b)
    (normalizedIso_d U _ _ b)
  refine ⟨k, fun c a r => ?_⟩
  let x := (ChartSite.normalizedCochains (completedLevels D)).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  let y := (ChartSite.normalizedCochains (completedLevels (W ⋙ D))).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  have ha : (k.hom.f a).app c ≫ y.hom.app c =
      x.hom.app (U.obj c) ≫ (normalizedIso U _ _ b a).hom.app c :=
    congrArg (fun z => z.app c) (hk a)
  let l := (curryIso (P := levelModules D) (U.prod (𝟭 SimplexCategory))
    (Iso.refl (levelModules (W ⋙ D)))).hom.app (c, .mk a)
  let q : ((ChartSite.normalizedCochains (completedLevels D)).X a).obj (U.obj c) ⟶
      ((completedLevels D).obj (U.obj c)).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  let q' : ((ChartSite.normalizedCochains (completedLevels (W ⋙ D))).X a).obj c ⟶
      ((completedLevels (W ⋙ D)).obj c).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  have hb : (normalizedIso U _ _ b a).hom.app c ≫ q' = q ≫ lim.map l :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  let p := limit.π ((Functor.curry.obj (levelModules D)).obj (U.obj c, .mk a)) r
  let p' := limit.π ((Functor.curry.obj (levelModules (W ⋙ D))).obj (c, .mk a)) r
  have hl : lim.map l ≫ p' = p := (limit.map_π l r).trans (Category.comp_id _)
  suffices (k.hom.f a).app c ≫ y.hom.app c ≫ q' ≫ p' = x.hom.app (U.obj c) ≫ q ≫ p from this
  erw [← Category.assoc, ha, Category.assoc, ← Category.assoc
    ((normalizedIso U _ _ b a).hom.app c), hb, Category.assoc, hl]
  rfl

private theorem presentationLift :
    ∃ (t : PresentationRestriction D (W ⋙ D))
      (k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj),
      t.site.pull = siteRestriction W D ∧
      t.cech.pull = exactComparison (preMap U) (cechDiagram D) ≫
        (derivedLimit Habiro C').map (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom)) ∧
      ∀ c (a : ℕ) r, (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let V := reindex W D
  let P := sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{0} Habiro)
  let P' := sheafToPresheaf (EtaleChart.topology (W ⋙ D)) (ModuleCat.{0} Habiro)
  let F := restrictSheaf Habiro W D
  let X := EtaleChart.structureSheaf D
  obtain ⟨s, hs, hb⟩ := liftRestriction P P' V.op F (𝟙 _) (sectionsRestriction (A := Habiro) W D)
    (fun Z t => (limit.pre_π Z.obj V.op t).trans (Category.comp_id _).symm)
    (structureComplex D) (structureComplex (W ⋙ D))
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X)

  obtain ⟨k, hk⟩ := reindexCochains U D
  obtain ⟨q, hq, hq'⟩ := liftRestriction (𝟭 (C ⥤ ModT)) (𝟭 (C' ⥤ ModT)) U
    ((Functor.whiskeringLeft C' C ModT).obj U) (𝟙 _) (preMap U)
    (fun Z t => (limit.pre_π Z U t).trans (Category.comp_id _).symm)
    (cechDiagram D) (cechDiagram (W ⋙ D)) k

  have heq : s.pull = siteRestriction W D := by
    exact hs.trans (exactComparison_degreeZero (sectionsRestriction (A := Habiro) W D) X)
  refine ⟨{
    U := U, V := V, site := s, cech := q
    w := fun _ => 𝟙 _
    coherent := fun b => (Category.comp_id _).trans (Category.id_comp _).symm
    levels := fun _ => 𝟙 _
    agrees := fun i => ?_
    allDegrees := fun c a r => ?_ }, k, heq, hq, hk⟩
  · have he := hb 0
    dsimp only [Iso.app_hom, NatTrans.id_app] at he
    erw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.id_comp] at he
    erw [he, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · erw [hq', NatTrans.id_app, Category.id_comp]
    exact (hk c a r).trans (Category.comp_id _).symm

end

end

section Restriction

open ChartSite
local notation "Lim" I => (lim : (I ⥤ ModH) ⥤ ModH)
local notation "Q₊" => DerivedCategory.Plus.Q

variable {I J : Type} [SmallCategory I] [SmallCategory J] (v : J ⥤ I)

private theorem localized_iso {A : Type*} [Category* A] [Abelian A]
    {K L : CochainComplex.Plus A} (a : K ⟶ L) (ha : QuasiIso a.hom) :
    IsIso ((Q₊).map a) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso A) _ ha

/-- Compute the derived restriction on a complex injective on both diagrams. -/
private theorem on_injectives (L : CochainComplex.Plus (I ⥤ ModH))
    (hi : ∀ n, Injective (L.obj.X n))
    (hj : ∀ n, Injective (v ⋙ L.obj.X n))
    (hp : ∀ n, IsIso (limit.pre (L.obj.X n) v)) :
    IsIso (exactComparison (preMap v) L) := by
  let a := (preMap v).mapCochainComplexPlus.app L
  have ha : IsIso a.hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ hp
  have hu := limit_unit_isIso (Lim I) L hi
  have hv := limit_unit_isIso (Lim J)
    (((Functor.whiskeringLeft J I ModH).obj v).mapCochainComplexPlus.obj L) hj
  apply (isIso_comp_left_iff ((Lim I).rightDerivedFunctorPlusUnit.app L) _).mp
  rw [exactComparison_unit]
  exact IsIso.comp_isIso' (localized_iso a (by infer_instance)) hv

/-- A quasi-isomorphism of whole diagrams also gives a quasi-isomorphism
after restriction. Use naturality before taking any projection to a chart. -/
private theorem on_resolution {K L : CochainComplex.Plus (I ⥤ ModH)}
    (a : K ⟶ L) (ha : QuasiIso a.hom) (hL : IsIso (exactComparison (preMap v) L)) :
    IsIso (exactComparison (preMap v) K) := by
  let b := ((Functor.whiskeringLeft J I ModH).obj v).mapCochainComplexPlus.map a
  have hb : QuasiIso b.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j =>
    (HomologicalComplex.quasiIso_iff_evaluation a.hom).mp ha (v.obj j)
  have h₁ := localized_iso a ha
  have h₂ := localized_iso b hb
  have h₃ := (derivedLimit Habiro J).map_isIso ((Q₊).map b)
  apply (isIso_comp_right_iff _ ((derivedLimit Habiro J).map ((Q₊).map b))).mp
  exact (congrArg IsIso (exactComparison_natural (preMap v) a)).mp
    (IsIso.comp_isIso' ((derivedLimit Habiro I).map_isIso ((Q₊).map a)) hL)

local notation "W" => Functor.prod (Functor.prod v (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)

/-- Use a single natural comparison on both sites. Its change of normalized
cochains is an isomorphism before taking derived limits. -/
private theorem site_iso (D : (I × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (h : SurjectivePrecision D) (h' : SurjectivePrecision (W ⋙ D))
    (hc : IsIso (exactComparison (preMap v) (cechDiagram D))) :
    IsIso (siteRestriction W D) := by
  obtain ⟨N⟩ := nonempty_naturalComparison
  obtain ⟨t, k, hs, hq, _⟩ := presentationLift v D
  have hk := localized_iso
    (K := ((Functor.whiskeringLeft J I ModH).obj v).mapCochainComplexPlus.obj (cechDiagram D))
    (L := cechDiagram (W ⋙ D)) (ObjectProperty.homMk k.hom)
    (show QuasiIso k.hom by infer_instance)
  have hq' : IsIso t.cech.pull := by
    rw [hq]
    exact IsIso.comp_isIso' hc (@Functor.map_isIso _ _ _ _ _ _ (derivedLimit Habiro J) _ hk)
  rw [← hs]
  apply (isIso_comp_right_iff _ (N.iso _ h').hom).mp
  exact (congrArg IsIso (N.natural D _ h h' t)).mp
    (IsIso.comp_isIso' (N.iso D h).isIso_hom hq')

end Restriction

section Labels

open ChartSite

variable {I J : Type} [SmallCategory I] [SmallCategory J] (A : I ⥤ SmoothZ)
  (v : J ⥤ I)

private theorem projection_initial : (projection A).Initial := by
  constructor
  intro i
  have := Masullo.ADII.Site.ChartLabels.filtered A i
  exact IsFiltered.isConnected _

private theorem labels_injective (G : I ⥤ ModH) (hi : Injective G) :
    Injective (projection A ⋙ G) := by
  have := filtered_lan_mono (projection A) (Masullo.ADII.Site.ChartLabels.filtered A)
  exact ((projection A).lanAdjunction ModH).map_injective _ hi

/-- Two ways to restrict an ordinary limit to the labels of the smaller diagram. -/
private theorem labels_pre_iso (G : I ⥤ ModH) (h : IsIso (limit.pre G v)) :
    IsIso (limit.pre (projection A ⋙ G) (labelReindex v A)) := by
  have := projection_initial A
  have := projection_initial (v ⋙ A)
  have h₁ : IsIso (limit.pre G (projection A)) := Functor.Initial.limit_pre_isIso _
  have h₂ : IsIso (limit.pre (v ⋙ G) (projection (v ⋙ A))) :=
    Functor.Initial.limit_pre_isIso _
  apply (isIso_comp_left_iff (limit.pre G (projection A)) _).mp
  exact (congrArg IsIso (limit.pre_pre G (projection A) (labelReindex v A))).mpr
    ((congrArg IsIso (limit.pre_pre G v (projection (v ⋙ A)))).mp (IsIso.comp_isIso' h h₂))

/-- Resolve the diagram on the larger label category and restrict that very
resolution. This avoids making independent choices of the label comparison. -/
private theorem labels_iso (P : I ⥤ Cx) (a : A ⋙ habiroCohomologyComplex ⟶ P)
    (ha : ∀ i, QuasiIso (a.app i))
    (hb : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((P.obj i).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (hj : ∀ n, Injective (v ⋙ (diagramComplex P).X n))
    (hp : ∀ n, IsIso (limit.pre ((diagramComplex P).X n) v)) :
    IsIso (exactComparison (preMap (labelReindex v A)) (cechDiagram (chartAlgebras A))) := by
  obtain ⟨k, hk⟩ := exists_labelComparison A
  let u := k ≫ Functor.whiskerLeft (projection A) a
  let L := diagramPlus (projection A ⋙ P) (hb.imp fun _ h n hn c => h n hn c.chart)
  let z : cechDiagram (chartAlgebras A) ⟶ L := ObjectProperty.homMk (toDiagramComplex u)
  have hz : QuasiIso z.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c =>
    quasiIso_comp (k.app c) (a.app c.chart)
      (hφ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hk c)) (hφ' := ha _)
  exact on_resolution (labelReindex v A) z hz (on_injectives _ L
    (fun n => labels_injective A _ (hi n))
    (fun n => labels_injective (v ⋙ A) _ (hj n))
    (fun n => labels_pre_iso A v _ (hp n)))

private theorem site_labels_iso {A' : J ⥤ SmoothZ} (hA : v ⋙ A = A')
    (hc : IsIso (exactComparison (preMap (labelReindex v A)) (cechDiagram (chartAlgebras A)))) :
    IsIso (siteLabelRestriction v A hA) := by
  have h' : SurjectivePrecision (towerReindex v A ⋙ chartAlgebras A) := by
    rw [towerReindex_chartAlgebras]
    exact chartAlgebras_surjectivePrecision _
  have hs : IsIso (siteRestriction (towerReindex v A) (chartAlgebras A)) :=
    site_iso (labelReindex v A) _ (chartAlgebras_surjectivePrecision A) h' hc
  rw [siteLabelRestriction]
  infer_instance

end Labels

section Model

local notation "F" => (equiv.leftOp.functor ⋙ habiroCohomologyComplex)
local notation "Z" => Comparison.nonemptyZariski
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem affine_rule_bounded :
    ∃ b : ℤ, ∀ n < b, ∀ c : Cᵒᵖ, IsZero (((F).obj c).X n) := by
  refine ⟨-1, fun n hn c => ?_⟩
  let A := equiv.leftOp.functor.obj c
  have h : (habiroCohomologyComplex.obj A).IsStrictlyGE (-1) := by
    simp only [habiroCohomologyComplex, Functor.comp_obj, ComplexShape.Embedding.extendFunctor_obj]
    simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE
      (((totalComplexFunctor habiroData).obj A).extend ComplexShape.embeddingUpNat) 0
  exact (habiroCohomologyComplex.obj A).isZero_of_isStrictlyGE (-1) n hn

variable (X : SmSch) (M : HyperModel Z F)

/-- Transport the affine rule to the representatives and resolve it once
on the category of all smooth affines. -/
private def resolveTests : R X ⋙ habiroCohomologyComplex ⟶ (source X).op ⋙ M.val :=
  (Functor.isoWhiskerRight (representativeIso X).symm habiroCohomologyComplex).hom ≫
    Functor.whiskerLeft (source X).op M.unit

/-- The nonempty Zariski comparison is objectwise for the affine rule. -/
private theorem resolveTests_quasi (i : tests X) : QuasiIso ((resolveTests X M).app i) := by
  let e := Functor.isoWhiskerRight (representativeIso X).symm habiroCohomologyComplex
  exact quasiIso_comp (e.hom.app i) (M.unit.app ((source X).op.obj i))
    (hφ' := Comparison.affine_rule_nonemptyZariski M _)

private theorem test_injective (n : ℤ) :
    Injective ((source X).op ⋙ termPresheaf M.val n) :=
  Comparison.Presentation.injective Habiro (tests_local X) enoughPoints
    ⟨_, M.isSheaf n⟩ (M.injective n)

private theorem chart_injective (n : ℤ) :
    Injective (inc X ⋙ (source X).op ⋙ termPresheaf M.val n) := by
  have h := Comparison.Presentation.injective Habiro (charts_local X) enoughPoints
    ⟨_, M.isSheaf n⟩ (M.injective n)
  exact ((opOpEquivalence (Chart X)).symm.toAdjunction.whiskerLeft ModH).map_injective _ h

private theorem restrict_iso (M : HyperModel Z F) : IsIso (restrictTests X) := by
  have hb : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((((source X).op ⋙ M.val).obj i).X n) :=
    M.bounded.imp fun _ h n hn i => h n hn ((source X).op.obj i)
  exact site_labels_iso (R X) (inc X) (inc_rings X)
    (labels_iso (R X) (inc X) ((source X).op ⋙ M.val) (resolveTests X M)
      (resolveTests_quasi X M) hb (test_injective X M) (chart_injective X M)
      (fun n => sections_iso X _ (M.isSheaf n)))

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. Reconstruction: restriction
from all smooth affine sources to the affine étale charts is invertible on
the raw cohomology of the structure sheaf, before derived `h`-completion. -/
public theorem tests_iso (X : SmSch) : IsIso (restrictTests X) := by
  obtain ⟨M⟩ := exists_hyperModel Z F affine_rule_bounded
  exact restrict_iso X M

end Model

end Masullo.Complete.CrystallineSite.RawSiteRestriction
