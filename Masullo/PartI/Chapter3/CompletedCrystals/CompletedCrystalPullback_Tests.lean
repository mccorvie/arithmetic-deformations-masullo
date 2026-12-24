module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Restriction
public import Masullo.PartI.Chapter2.Crystals.RawSitePullback

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
namespace TestPull

/-- A smooth affine test over a scheme with its generating list. -/
structure Test (X : SmSch) where
  pres : Presented
  into : Spec pres.ring.obj ⟶ X.obj

variable {X Y Z W : SmSch}

/-- Maps of tests over the base, in ring order. -/
@[ext] structure Test.Hom (A B : Test X) where
  val : A.pres ⟶ B.pres
  over : Spec.map val.base.hom ≫ A.into = B.into

instance instCategoryTest (X : SmSch) : Category.{0} (Test X) where
  Hom := Test.Hom
  id A := ⟨𝟙 _, by
    change Spec.map (𝟙 A.pres.ring.obj) ≫ _ = _
    rw [Spec.map_id, Category.id_comp]⟩
  comp f g := ⟨f.val ≫ g.val, by
    change Spec.map (f.val.base.hom ≫ g.val.base.hom) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, f.over, g.over]⟩

/-- Paper: Complete I.3.4.3, p. 97. The ring map allowing simultaneous
changes of labels, simplex and both orders. -/
@[expose] def levelMap {P Q : Presented} (f : P ⟶ Q) {s t : Shape} (g : s ⟶ t) :
    P.levels.obj s ⟶ Q.levels.obj t :=
  let A := chartIndices (inducedFunctor (Presented.two P Q)) ⋙ modRings _
  let m := A.map (CategoryTheory.Prod.mkHom (Presented.arrow f) g)
  m

private theorem levelMap_eq {P Q : Presented} (f : P ⟶ Q) {s t : Shape} (g : s ⟶ t) :
    levelMap f g = (Presented.substMod f).app s ≫ Q.levels.map g := by
  let A := chartIndices (inducedFunctor (Presented.two P Q)) ⋙ modRings _
  let a := Presented.arrow f
  have e := A.map_comp (CategoryTheory.Prod.mkHom a (𝟙 s))
    (CategoryTheory.Prod.mkHom (𝟙 _) g)
  have d : CategoryTheory.Prod.mkHom a (𝟙 s) ≫ CategoryTheory.Prod.mkHom (𝟙 _) g =
      CategoryTheory.Prod.mkHom a g := CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.id_comp _)
  rw [d] at e
  exact e

/-- The ordinary quotient rings on all tests. -/
@[expose] def rings (X : SmSch) : (Test X × Shape)ᵒᵖᵒᵖ ⥤ CommRingCat.{0} where
  obj i := i.unop.unop.1.pres.levels.obj i.unop.unop.2
  map f := levelMap f.unop.unop.1.val f.unop.unop.2
  map_id i := by
    change levelMap (𝟙 i.unop.unop.1.pres) (𝟙 i.unop.unop.2) = _
    rw [levelMap_eq, Presented.substMod_id, NatTrans.id_app, Category.id_comp, CategoryTheory.Functor.map_id]
  map_comp {i j k} f g := by
    let a := f.unop.unop.1.val
    let b := g.unop.unop.1.val
    let v := f.unop.unop.2
    let w := g.unop.unop.2
    change levelMap (a ≫ b) (v ≫ w) = levelMap a v ≫ levelMap b w
    rw [levelMap_eq, levelMap_eq, levelMap_eq, Presented.substMod_comp, NatTrans.comp_app,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
      ← (Presented.substMod b).naturality_assoc v]

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Reindex the source charts
by postcomposing with the scheme morphism. -/
@[expose] def post (f : X ⟶ Y) : Test X ⥤ Test Y where
  obj A := ⟨A.pres, A.into ≫ f.hom⟩
  map g := ⟨g.val, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.hom) g.over)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

local notation:max "All" X:arg => ObjectProperty.FullSubcategory (finiteCartesian (rings X))

/-- Pullback of cartesian systems on all smooth affine tests. -/
@[expose] def pull (f : X ⟶ Y) : All Y ⥤ All X :=
  restrict ((post f).prod (𝟭 Shape)).op (rings Y)

instance instBraidedPull (f : X ⟶ Y) : (pull f).Braided :=
  restrictBraided ((post f).prod (𝟭 Shape)).op (rings Y)

private theorem restrict_id {I : Type*} [Category.{0} I] (B : Iᵒᵖ ⥤ CommRingCat.{0}) :
    restrict (𝟭 I) B = 𝟭 _ := rfl

theorem pull_id (X : SmSch) : pull (𝟙 X) = 𝟭 (All X) := restrict_id (rings X)

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) = pull g ⋙ TestPull.pull f := rfl

section
variable {C : Type} [SmallCategory C] (R : C ⥤ Sm)

/-- Include whole-chart indices as tests. -/
@[expose] def family (m : ∀ i, Spec (R.obj i).obj ⟶ X.obj)
    (h : ∀ {i j} (g : i ⟶ j), Spec.map (R.map g).hom ≫ m i = m j)
    :
    Index R × ℕ+ ⥤ (Test X × Shape)ᵒᵖ where
  obj i := op (⟨⟨R.obj i.1.chart.label.chart, i.1.chart.label.generators⟩,
    m i.1.chart.label.chart⟩, i.1.a, op i.2, op i.1.chart.r)
  map f := (CategoryTheory.Prod.mkHom
    (show Test.Hom _ _ from ⟨⟨R.map f.1.chart.arrow.base, f.1.chart.arrow.labels⟩,
      h f.1.chart.arrow.base⟩)
    (CategoryTheory.Prod.mkHom f.1.θ (CategoryTheory.Prod.mkHom f.2.op
      (homOfLE f.1.chart.precision).op))).op
  map_id i := by
    apply Quiver.Hom.unop_inj
    refine CategoryTheory.Prod.hom_ext (Test.Hom.ext (Presented.Hom.ext ?_)) rfl
    exact R.map_id _
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    refine CategoryTheory.Prod.hom_ext (Test.Hom.ext (Presented.Hom.ext ?_)) rfl
    exact R.map_comp _ _

private def copyIndex (i : Index R) :=
  listIndex (listLabel (R.obj i.chart.label.chart) i.chart.label.generators)
    (i.a, op i.chart.r, op i.chart.r)

private theorem copy_H (i : Index R) : (imageOfH (copyIndex R i) : i.ring) = imageOfH i :=
  (imageOfH_eq (copyIndex R i)).trans (imageOfH_eq i).symm

private structure QuotData (P : Type) where
  ring : CommRingCat.{0}
  reduce : P → ring

private theorem QuotData.cast {P : Type} {a b : QuotData P} (e : a = b) (x : P) :
    eqToHom (congrArg QuotData.ring e) (a.reduce x) = b.reduce x := by
  subst b
  rfl

private theorem copy_res (i : Index R) (s : ℕ+) :
    (⟨(modRings _).obj (op (copyIndex R i, s)), modRes (copyIndex R i) s⟩ : QuotData i.ring) =
      ⟨(modRings R).obj (op (i, s)), modRes i s⟩ :=
  congrArg (fun x : i.ring => (⟨CommRingCat.of (i.ring ⧸ Ideal.span {x ^ s.val}),
    Ideal.Quotient.mk (Ideal.span {x ^ s.val})⟩ : QuotData i.ring)) (copy_H R i)

private theorem copy_map (m : ∀ i, Spec (R.obj i).obj ⟶ X.obj)
    (h : ∀ {i j} (g : i ⟶ j), Spec.map (R.map g).hom ≫ m i = m j)
    {i j : Index R} {s t : ℕ+} (f : j ⟶ i) (g : t ⟶ s) (x : i.ring) :
    (rings X).map ((family (X := X) R m h).op.map (CategoryTheory.Prod.mkHom f g).op)
      (modRes (copyIndex R i) s x) =
      modRes (copyIndex R j) t ((Index.ringMap f).hom x) := rfl

private theorem ring_ext {I : Type*} [Category* I] {F G : I ⥤ CommRingCat.{0}}
    {P : I → Type} (r : ∀ i, P i → F.obj i) (s : ∀ i, P i → G.obj i)
    (sur : ∀ i, Function.Surjective (r i))
    (d : ∀ i, (⟨F.obj i, r i⟩ : QuotData (P i)) = ⟨G.obj i, s i⟩)
    (h : ∀ {i j} (f : i ⟶ j) (x : P i), ∃ y, F.map f (r i x) = r j y ∧
      G.map f (s i x) = s j y) : F = G := by
  let e := fun i => congrArg QuotData.ring (d i)
  have c : ∀ i x, eqToHom (e i) (r i x) = s i x := fun i => QuotData.cast (d i)
  refine CategoryTheory.Functor.ext e ?_
  intro i j g
  apply (cancel_mono (eqToHom (e j))).mp
  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  obtain ⟨a, rfl⟩ := sur i x
  obtain ⟨b, hb, ha⟩ := h g a
  exact (congrArg (eqToHom (e j)) hb).trans ((c j b).trans
    (ha.symm.trans (congrArg (G.map g) (c i a)).symm))

theorem family_rings (m : ∀ i, Spec (R.obj i).obj ⟶ X.obj)
    (h : ∀ {i j} (g : i ⟶ j), Spec.map (R.map g).hom ≫ m i = m j)
    : (family (X := X) R m h).op ⋙ rings X = modRings R := by
  refine ring_ext (F := (family (X := X) R m h).op ⋙ rings X) (G := modRings R)
    (P := fun i => i.unop.1.ring)
    (fun i => modRes (copyIndex R i.unop.1) i.unop.2)
    (fun i => modRes i.unop.1 i.unop.2)
    (fun i => modRes_surjective (copyIndex R i.unop.1) i.unop.2) (fun i => copy_res R i.unop.1 i.unop.2) ?_
  intro i j g x
  exact ⟨(Index.ringMap g.unop.1).hom x, copy_map (X := X) R m h g.unop.1 g.unop.2 x, rfl⟩
end

/-- Include the affine étale family of a scheme. -/
@[expose] def charts (X : SmSch) :
    Index (etaleRings X) × ℕ+ ⥤ (Test X × Shape)ᵒᵖ :=
  family (X := X) (etaleRings X) (fun i => ((chartScheme X).obj i).unop.hom)
    (fun g => Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w
      ((chartScheme X).map g).unop)

theorem charts_rings (X : SmSch) : (charts X).op ⋙ rings X = modRings (etaleRings X) :=
  family_rings (X := X) (etaleRings X) (fun i => ((chartScheme X).obj i).unop.hom)
    (fun g => Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w
      ((chartScheme X).map g).unop)

/-- Restriction to the small affine étale charts. -/
@[expose] def onCharts (X : SmSch) : All X ⥤ HatCrys X :=
  along (rings X) (charts X) (charts_rings X)

instance instBraidedOnCharts (X : SmSch) : (onCharts X).Braided :=
  alongBraided (rings X) (charts X) (charts_rings X)
end TestPull
end Masullo.Complete.Crystals
