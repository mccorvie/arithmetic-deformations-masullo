module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback
public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation

import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Charts_Imports

/-! # Descent on families of labelled affine charts

For an arbitrary diagram over a smooth scheme we keep all simplex maps and both
precision indices. Restriction to the common diagonal in the precision indices
followed by evaluation on one label is effective whenever the underlying chart
is initial in ring order. This applies equally to étale charts and to all tests.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
open TestPull MonoidalCategory

open ListDescent
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation "EqualShape" => (Δ × J)
section Receiving
open Classical

variable {C : Type} [SmallCategory C] {R : C ⥤ Sm} (o : Label R) (ho : IsInitial o.chart)

-- Include the image of the reference list as a set. For an arrow L → M,
-- the list at M already contains the images of the generators of L.
-- No enumeration, injectivity or distinguished element is needed.
private def receiving (L : Label R) : Label R :=
  let f := (R.map (ho.to L.chart)).hom
  let V := L.generators.val ∪ o.generators.val.image f
  ⟨L.chart, ⟨V, top_unique (L.generators.property.symm.trans_le
    (Algebra.adjoin_mono (show L.generators.val ⊆ V from Finset.subset_union_left)))⟩⟩

private theorem included (L : Label R) : L.generators ≤ (receiving o ho L).generators :=
  Finset.subset_union_left

private def enter (L : Label R) : o ⟶ receiving o ho L :=
  ⟨ho.to L.chart, fun _ hx => Finset.mem_union_right _
    (Finset.mem_image_of_mem (R.map (ho.to L.chart)).hom hx)⟩

private def receiveMap {L M : Label R} (f : L ⟶ M) :
    receiving o ho L ⟶ receiving o ho M where
  base := f.base
  labels := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact included o ho M (f.labels x h)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    have w := (R.map_comp (ho.to L.chart) f.base).symm.trans
      (congrArg R.map (ho.hom_ext _ (ho.to M.chart)))
    have e : (R.map f.base).hom ((R.map (ho.to L.chart)).hom y) =
        (R.map (ho.to M.chart)).hom y :=
      ConcreteCategory.congr_hom (congrArg (fun g => g.hom) w) y
    exact e.symm ▸ (enter o ho M).labels y hy

private def receivingFunctor : Label R ⥤ Label R where
  obj := receiving o ho
  map f := receiveMap o ho f
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

private def unionData (h : ∀ (i : C) {V W : generatingSets (R.obj i).obj} (e : V ≤ W),
    Effective (changeRow R i e)) : UnionData (levels R) o where
  T := receivingFunctor o ho
  η := {
    app L := inclusion R L.chart (included o ho L)
    naturality := fun _ _ f => Arrow.ext
      ((Category.comp_id f.base).trans (Category.id_comp f.base).symm) }
  σ := {
    app := enter o ho
    naturality := fun _ _ _ => Arrow.ext (ho.hom_ext _ _) }
  same := Arrow.ext (ho.hom_ext _ _)
  eff L := h L.chart (included o ho L)

end Receiving

section Systems
variable (U : Sm) {V W : generatingSets U.obj}

private theorem square (h : V ≤ W) (a : Δ) (n : J) :
    (u (enlargeMap U h)).app a ≫ (limit.π (diagonalTower U W) n).app a =
      (limit.π (diagonalTower U V) n).app a ≫ (enlargeSystem U h).app (op (op (a,n))) := by
  rw [← listProj_diag U V a n.unop, ← listProj_diag U W a n.unop]
  exact CommRingCat.hom_ext (RingHom.ext (enlargeMap_proj U h a n.unop n.unop))

private def listReduction (V : generatingSets U.obj) :
    Strat (forgetAlg (DV U V)) ≌ Cart (systemRings (diagonalTower U V)) :=
  reduceTo _ (diagonalTower_surj U V) (diagonalTower_nil U V)

private def reductionChange (h : V ≤ W) (P : Extension (enlargeSystem U h)) :
    bc (u (enlargeMap U h)) ⋙ (listReduction U W).functor ≅
      (listReduction U V).functor ⋙ P.push :=
  towerChange (B := diagonalTower U V) (B' := diagonalTower U W)
    (u (enlargeMap U h)) (diagonalTower_surj U V) (diagonalTower_nil U V)
      (diagonalTower_surj U W) (diagonalTower_nil U W) P (square U h)

private theorem equivalence_square {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] (a : A ≌ B) (b : C ≌ D) (f : A ⥤ C) (g : B ⥤ D)
    (e : f ⋙ b.functor ≅ a.functor ⋙ g) (hf : f.IsEquivalence) : g.IsEquivalence := by
  have := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_left a.functor g

private theorem system_effective (h : V ≤ W) : Effective (enlargeSystem U h) := by
  intro P
  exact equivalence_square (listReduction U V) (listReduction U W)
    (bc (u (enlargeMap U h))) P.push (reductionChange U h P) (list_bc_enlarge U h)

private theorem row_effective {C : Type} [SmallCategory C] (R : C ⥤ Sm) (i : C)
    {V W : generatingSets (R.obj i).obj} (h : V ≤ W) : Effective (changeRow R i h) :=
  transfer (rowIso R i V) (rowIso R i W) (rowIso_naturality R i h) (system_effective _ h)

end Systems


section
variable {C : Type} [SmallCategory C] (R : C ⥤ Sm)

/-- A single generating set at the initial chart detects and realizes a
cartesian family, with its maps on all the quotient rings. -/
theorem read_isEquivalence (o : Label R) (ho : IsInitial o.chart) :
    (equalOrders R ⋙ atRow (levels R) o).IsEquivalence := by
  have := equalOrders_equiv R
  have := (unionData o ho (row_effective R)).equiv
  infer_instance

/-- Include a single generating set at equal precisions. -/
@[expose] def atLabel (o : Label R) : EqualShapeᵒᵖ ⥤ Index R × ℕ+ :=
  (CategoryTheory.Prod.sectR o EqualShape).op ⋙ (indices R).leftOp

theorem restrictLabel_isEquivalence (o : Label R) (ho : IsInitial o.chart) :
    (TestPull.restrict (atLabel R o) (modRings R)).IsEquivalence :=
  read_isEquivalence R o ho
end

section Restriction
variable {D K₀ : Type*} [Category.{0} D] [Category.{0} K₀] (V : K₀ ⥤ D)
  (O : Dᵒᵖ ⥤ CommRingCat.{0})

private theorem finite_iff (M : PresheafOfModulesOfCommRing.{0} O) :
    finiteCartesian O M ↔ Masullo.ADIV.FiniteCartesian O M := by
  constructor
  · intro h
    refine ⟨h.2, fun {_ _} f => ?_⟩
    rw [Masullo.ADIV.chartPullback_eq]
    exact h.1 f
  · intro h
    refine ⟨fun {_ _} f => ?_, h.1⟩
    have hf := h.2 f
    rw [Masullo.ADIV.chartPullback_eq] at hf
    exact hf

-- The terminal object in the category of factorizations gives the tensor
-- extension on each W. Cartesianity identifies all other factorizations with it.
/-- If the selection of indices is a right adjoint, the terminal
factorization supplies every missing base change, functorially. -/
theorem restrictFinite_equivalence {P : D ⥤ K₀} (adj : P ⊣ V) :
    (TestPull.restrict V O).IsEquivalence := by
  have : V.op.Initial := Functor.initial_of_adjunction adj.op
  have hb (M N : (finiteCartesian O).FullSubcategory) :
      Function.Bijective ((PresheafOfModules.pushforward₀OfCommRingCat V O).map
        (X := M.obj) (Y := N.obj)) :=
    Masullo.ADIV.restriction_bijective V O ((finite_iff O _).mp M.property)
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro M N f g e
    exact ObjectProperty.hom_ext _ ((hb M N).1 (congrArg (fun t => t.hom) e))
  · intro M N g
    obtain ⟨f, hf⟩ := (hb M N).2 g.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩
  · intro M
    have ht : ∀ (X : Dᵒᵖ) (F : CostructuredArrow V.op X ⥤ ModuleCat.{0} (O.obj X))
        [∀ {i j} (t : i ⟶ j), IsIso (F.map t)],
        ∃ (B : ModuleCat.{0} (O.obj X)) (e : ∀ i, F.obj i ≅ B),
          ∀ {i j} (t : i ⟶ j), F.map t ≫ (e j).hom = (e i).hom := by
      intro X F _
      let t := mkTerminalOfRightAdjoint P.op adj.op X
      exact ⟨_, fun i => asIso (F.map (t.from i)), fun {_ _} g =>
        (F.map_comp g _).symm.trans (congrArg F.map (t.hom_ext _ _))⟩
    obtain ⟨E, hE, ⟨e⟩⟩ := Masullo.ADIV.ChartDescent.extend_of_trivial V O
      (M := M.obj) ((finite_iff _ _).mp M.property) ht
    exact ⟨⟨E, (finite_iff _ _).mpr hE⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end Restriction


section
variable {D I L : Type*} [Category.{0} D] [Category.{0} I] [Category.{0} L]
  (R : Dᵒᵖ ⥤ CommRingCat.{0}) (v : I ⥤ D) {A : Iᵒᵖ ⥤ CommRingCat.{0}}

/-- A change of the small model preserves all cartesian data, including
naturality of horizontal maps. -/
theorem along_equivalence [v.IsEquivalence] (h : v.op ⋙ R = A) :
    (along R v h).IsEquivalence := by
  subst A
  exact restrictFinite_equivalence v R v.asEquivalence.symm.toAdjunction

theorem along_then_restrict (h : v.op ⋙ R = A) (w : L ⥤ I)
    (hw : (TestPull.restrict w A).IsEquivalence) :
    (along R v h).IsEquivalence ↔ (TestPull.restrict (w ⋙ v) R).IsEquivalence := by
  subst A
  change (TestPull.restrict v R).IsEquivalence ↔
    (TestPull.restrict v R ⋙ TestPull.restrict w (v.op ⋙ R)).IsEquivalence
  constructor
  · intro hv
    infer_instance
  · intro hv
    exact Functor.isEquivalence_of_comp_right _ (TestPull.restrict w (v.op ⋙ R))
end
section Chart
variable {C : Type} [SmallCategory C] (R : C ⥤ Sm) (i : C)
    (V : generatingSets (R.obj i).obj)

private def identify : Extension (rowIso R i V).hom := (exists_extension _).some

private def finiteRow : Sys R ⥤ Cart (systemRings (diagonalTower (R.obj i) V)) :=
  equalOrders R ⋙ atRow (levels R) ⟨i, V⟩ ⋙ (identify R i V).push

/-- Read a crystal on the list of any chart of the given family. -/
def chartStrat : Sys R ⥤ Strat (forgetAlg (DV (R.obj i) V)) :=
  finiteRow R i V ⋙ (listReduction (R.obj i) V).inverse

/-- The evaluated stratification gives the crystal restricted to
this affine, by the equivalence for its identity chart. -/
def onAffine : Sys R ⥤ HatCrys (smoothSpec.obj (op (R.obj i))) :=
  letI := evalList_isEquivalence (R.obj i) V
  chartStrat R i V ⋙ (evalList (R.obj i) V).inv

/-- At the chosen list the affine restriction gives the original row. -/
def onAffine_eval :
    onAffine R i V ⋙ evalList (R.obj i) V ≅ chartStrat R i V :=
  letI := evalList_isEquivalence (R.obj i) V
  Functor.isoWhiskerLeft (chartStrat R i V) (evalList (R.obj i) V).asEquivalence.counitIso

variable {V} {W : generatingSets (R.obj i).obj}

private def finiteRow_change (h : V ≤ W) (P : Extension (enlargeSystem (R.obj i) h)) :
    finiteRow R i V ⋙ P.push ≅ finiteRow R i W :=
  let Q := (exists_extension (changeRow R i h)).some
  Functor.isoWhiskerLeft (equalOrders R)
    (Functor.isoWhiskerLeft (atRow (levels R) ⟨i,V⟩)
      (exchange (identify R i V) P Q (identify R i W) (rowIso_naturality R i h).symm) ≪≫
      Functor.isoWhiskerRight (rowChange (levels R) (inclusion R i h) Q) (identify R i W).push)

/-- Compatibility with enlargement is computed by scalar extension
on the finite rows of the given crystal. -/
def chartStrat_enlarge (h : V ≤ W) :
    chartStrat R i V ⋙ bc (u (enlargeMap (R.obj i) h)) ≅ chartStrat R i W := by
  let P := (exists_extension (enlargeSystem (R.obj i) h)).some
  let e := listReduction (R.obj i) V
  let d := listReduction (R.obj i) W
  have c : (chartStrat R i V ⋙ bc (u (enlargeMap (R.obj i) h))) ⋙ d.functor ≅
      finiteRow R i W :=
    Functor.isoWhiskerLeft (chartStrat R i V) (reductionChange (R.obj i) h P) ≪≫
      Functor.isoWhiskerLeft (finiteRow R i V) (Functor.isoWhiskerRight e.counitIso P.push) ≪≫
      finiteRow_change R i h P
  exact Iso.isoCompInverse (H := d) c

/-- The affine crystal is independent of enlarging the chosen list. -/
def onAffine_enlarge (h : V ≤ W) : onAffine R i V ≅ onAffine R i W := by
  have := evalList_isEquivalence (R.obj i) W
  have e : onAffine R i V ⋙ evalList (R.obj i) W ≅ chartStrat R i W :=
    Functor.isoWhiskerLeft (onAffine R i V) (evalList_bc (R.obj i) h).symm ≪≫
    Functor.isoWhiskerRight (onAffine_eval R i V) (bc (u (enlargeMap (R.obj i) h))) ≪≫
    chartStrat_enlarge R i h
  exact Iso.isoCompInverse (H := (evalList (R.obj i) W).asEquivalence) e

end Chart

end Masullo.Complete.Crystals.EtaleDescent
