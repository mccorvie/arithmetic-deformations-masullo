module

public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation_Charts
public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Tower
import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation_Imports

/-! # Completed crystals on a fixed list of generators

Complete I.3.4.2.1, pp. 95–97. Work on all smooth affines, using a frame
only in the separate comparison with the parameter diagonal.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => ℕ+ᵒᵖ
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section Lift

-- Both wrappers use precisely 'reduction' at order one.
private theorem lift_comparison (a : ComparisonArrow) (hs : CompleteRegular a.source)
    (ht : CompleteRegular a.target) : (bc (u a.map)).IsEquivalence :=
  lift_strat a.map hs ht (reduced_bc a).1 (reduced_bc a).2

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Extension to any larger
finite generating set is an equivalence on the completed stratifications. -/
theorem list_bc_enlarge (U : Sm) {V W : generatingSets U.obj} (hVW : V ≤ W) :
    (bc (u (enlargeMap U hVW))).IsEquivalence :=
  lift_comparison (.enlarge U V W hVW) (DV_regular U V) (DV_regular U W)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. The frame map gives
an equivalence when all the coordinates belong to the list. -/
theorem list_bc_frame (F : Frame) (V : generatingSets F.R.obj) (hV : HasCoords F V) :
    (bc (u (frameMap F V hV))).IsEquivalence :=
  lift_comparison (.frame F V hV) (DXalg_regular F) (DV_regular F.R V)

end Lift

namespace ListDescent
open Classical

section Receiving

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
variable {C : Type*} [Category* C] {A B D E : C}

private theorem inverse_square (p : A ⟶ B) (q : D ⟶ E) (x : A ≅ D) (y : B ≅ E)
    (h : p ≫ y.hom = x.hom ≫ q) : q ≫ y.inv = x.inv ≫ p := by
  apply (cancel_epi x.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem join_square {L M : C} (p : A ⟶ B) (q : D ⟶ E) (r : L ⟶ M)
    (x : A ⟶ D) (y : B ⟶ E) (w : D ⟶ L) (z : E ⟶ M)
    (h : p ≫ y = x ≫ q) (k : q ≫ z = w ≫ r) : p ≫ (y ≫ z) = (x ≫ w) ≫ r := by
  rw [← Category.assoc, h, Category.assoc, k, Category.assoc]

end

section Representatives

variable {U B : Sm} (e : U ≅ B) (V : generatingSets U.obj)

-- The small model represents the whole étale chart only up to isomorphism.
-- Transport the *given* labels across its unit, without a fresh enumeration.
private def imageList : generatingSets B.obj := by
  let f := e.hom.hom.hom.toIntAlgHom
  have hs : Function.Surjective f := fun y =>
    ⟨e.inv.hom y, ConcreteCategory.congr_hom (congrArg (fun g => g.hom) e.inv_hom_id) y⟩
  refine ⟨V.val.image f, ?_⟩
  change Algebra.adjoin ℤ (↑(V.val.image f) : Set B.obj) = ⊤
  rw [Finset.coe_image, Algebra.adjoin_image, show Algebra.adjoin ℤ (V.val : Set U.obj) = ⊤
    from V.property, Algebra.map_top, f.range_eq_top]
  exact hs

private theorem image_mono {V W : generatingSets U.obj} (h : V ≤ W) :
    imageList e V ≤ imageList e W :=
  Finset.image_mono e.hom.hom.hom.toIntAlgHom (show V.val ≤ W.val from h)

private def pairBase (U B : Sm) : Bool → Sm
  | false => U
  | true => B

local notation "pair" => inducedFunctor (pairBase U B)

private def rename : (⟨false, V⟩ : Label pair) ≅ ⟨true, imageList e V⟩ where
  hom := ⟨InducedCategory.homMk e.hom, fun _ hx =>
    Finset.mem_image_of_mem e.hom.hom.hom.toIntAlgHom hx⟩
  inv := ⟨InducedCategory.homMk e.inv, by
    intro y hy
    change y ∈ V.val.image e.hom.hom.hom.toIntAlgHom at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have w : e.inv.hom (e.hom.hom x) = x :=
      ConcreteCategory.congr_hom (congrArg (fun g => g.hom) e.hom_inv_id) x
    exact w.symm ▸ hx⟩
  hom_inv_id := Arrow.ext (InducedCategory.hom_ext e.hom_inv_id)
  inv_hom_id := Arrow.ext (InducedCategory.hom_ext e.inv_hom_id)

private def renameSystems :
    systemRings (diagonalTower U V) ≅ systemRings (diagonalTower B (imageList e V)) :=
  (rowIso pair false V).symm ≪≫ (rows (levels pair)).mapIso (rename e V) ≪≫
    rowIso pair true (imageList e V)

private theorem rename_natural {V W : generatingSets U.obj} (h : V ≤ W) :
    enlargeSystem U h ≫ (renameSystems e W).hom =
      (renameSystems e V).hom ≫ enlargeSystem B (image_mono e h) := by
  have c : inclusion pair false h ≫ (rename e W).hom =
      (rename e V).hom ≫ inclusion pair true (image_mono e h) :=
    Arrow.ext (InducedCategory.hom_ext ((Category.id_comp e.hom).trans (Category.comp_id _).symm))
  let F := rows (levels pair)
  have hc := (F.map_comp (inclusion pair false h) (rename e W).hom).symm.trans
    ((congrArg F.map c).trans (F.map_comp (rename e V).hom (inclusion pair true (image_mono e h))))
  have l := rowIso_naturality pair false h
  have r := rowIso_naturality pair true (image_mono e h)
  have left := inverse_square _ _ (rowIso pair false V) (rowIso pair false W) l
  exact join_square _ _ _ _ _ _ _ left (join_square _ _ _ _ _ _ _ hc r)

end Representatives

section Identity

open Masullo.Foundations.ChartSite

variable (U : Sm)
local notation "Y" => smoothSpec.obj (op U)
local notation "R" => etaleRings (Y)

private def whole : (Y).obj.AffineEtale := AffineEtale.whole U.obj

private def wholeTerminal : IsTerminal (whole U) := by
  refine IsTerminal.ofUniqueHom (fun V =>
    MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
      ((Category.comp_id _).trans (Spec.map_preimage _))) ?_
  intro V m
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  exact ((Category.comp_id _).symm.trans (EtaleChart.affineEtale_w m)).trans
    (Spec.map_preimage _).symm

private def point : SmallModel.{0} ((Y).obj.AffineEtaleᵒᵖ) :=
  (equivSmallModel.{0} ((Y).obj.AffineEtaleᵒᵖ)).functor.obj (op (whole U))

private def pointInitial : IsInitial (point U) := by
  let h := initialOpOfTerminal (wholeTerminal U)
  let a := (equivSmallModel.{0} ((Y).obj.AffineEtaleᵒᵖ)).toAdjunction
  exact IsInitial.ofUniqueHom (fun i => (a.homEquiv _ i).symm (h.to _))
    (fun i _ => (a.homEquiv _ i).injective (h.hom_ext _ _))

private def rep : U ≅ (R).obj (point U) :=
  (Descent.chartRings (Y)).mapIso ((equivSmallModel.{0} ((Y).obj.AffineEtaleᵒᵖ)).unitIso.app (op (whole U)))

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. The label for the
specified list on the identity affine étale chart in the small model. -/
def identityLabel (V : generatingSets U.obj) : Label (R) :=
  ⟨point U, imageList (rep U) V⟩

theorem identityLabel_chart (V : generatingSets U.obj) :
    (identityLabel U V).chart =
      (equivSmallModel.{0} ((Y).obj.AffineEtaleᵒᵖ)).functor.obj (op (AffineEtale.whole U.obj)) := by rfl

/-- The chart ring identification induced by the unit of the small model. -/
def identityRing (V : generatingSets U.obj) : U ≅ (R).obj (identityLabel U V).chart :=
  rep U

theorem identityLabel_image (V : generatingSets U.obj) :
    (identityLabel U V).generators.val = V.val.image (identityRing U V).hom.hom := by rfl

/-- The chart identification on all simplices and equal precisions. -/
def identityLevels (V : generatingSets U.obj) :
    (rows (levels (R))).obj (identityLabel U V) ≅ systemRings (diagonalTower U V) :=
  rowIso (R) (point U) (imageList (rep U) V) ≪≫ (renameSystems (rep U) V).symm

private def readArrow {V W : generatingSets U.obj} (h : V ≤ W) : identityLabel U V ⟶ identityLabel U W :=
  inclusion (R) (point U) (image_mono (rep U) h)

private theorem read_square {V W : generatingSets U.obj} (h : V ≤ W) :
    (rows (levels (R))).map (readArrow U h) ≫ (identityLevels U W).hom =
      (identityLevels U V).hom ≫ enlargeSystem U h := by
  have a := rowIso_naturality (R) (point U) (image_mono (rep U) h)
  have b := rename_natural (rep U) h
  exact join_square _ _ _ _ _ _ _ a
    (inverse_square _ _ (renameSystems (rep U) V) (renameSystems (rep U) W) b)

/-- Relabel the modules through the chart identification. -/
def identityExtension (V : generatingSets U.obj) : Extension (identityLevels U V).hom :=
  (exists_extension _).some

private def readSystem (V : generatingSets U.obj) : HatCrys (Y) ⥤
    Cart (systemRings (diagonalTower U V)) :=
  equalOrders (R) ⋙ atRow (levels (R)) (identityLabel U V) ⋙ (identityExtension U V).push

private theorem read_equiv (V : generatingSets U.obj) : (readSystem U V).IsEquivalence := by
  have := equalOrders_equiv (R)
  have := (unionData (identityLabel U V) (pointInitial U) (row_effective (R))).equiv
  have := iso_effective (identityLevels U V) (identityExtension U V)
  exact inferInstanceAs (equalOrders (R) ⋙ atRow (levels (R)) (identityLabel U V) ⋙
    (identityExtension U V).push).IsEquivalence

private def read_change {V W : generatingSets U.obj} (h : V ≤ W)
    (P : Extension (enlargeSystem U h)) : readSystem U V ⋙ P.push ≅ readSystem U W :=
  let Q := (exists_extension ((rows (levels (R))).map (readArrow U h))).some
  Functor.isoWhiskerLeft (equalOrders (R))
    (Functor.isoWhiskerLeft (atRow (levels (R)) (identityLabel U V))
      (exchange (identityExtension U V) P Q (identityExtension U W) (read_square U h).symm) ≪≫
     Functor.isoWhiskerRight (rowChange (levels (R)) (readArrow U h) Q) (identityExtension U W).push)

/-- The chosen representative is over the original affine. -/
theorem identityRing_over (V : generatingSets U.obj) :
    Spec.map (identityRing U V).hom.hom =
      ((equivSmallModel.{0} ((Y).obj.AffineEtaleᵒᵖ)).inverse.obj
        (identityLabel U V).chart).unop.hom := by
  let a := (equivSmallModel.{0} ((Y).obj.AffineEtaleᵒᵖ)).unitIso.app
    (op (AffineEtale.whole U.obj))
  exact (Category.comp_id _).symm.trans (EtaleChart.affineEtale_w a.hom.unop)

private def pairMap {A₀ A₁ : Sm} (e : A₀ ⟶ A₁) (V : generatingSets A₀.obj)
    (W : generatingSets A₁.obj) (he : ∀ x ∈ V.val, e.hom x ∈ W.val)
    (g : Bool → Sm) (h0 : g false = A₀) (h1 : g true = A₁) :
    systemRings (diagonalTower A₀ V) ⟶ systemRings (diagonalTower A₁ W) := by
  subst h0; subst h1
  let A := inducedFunctor g
  let f : (⟨false, V⟩ : Label A) ⟶ ⟨true, W⟩ := ⟨InducedCategory.homMk e, he⟩
  exact (rowIso A false V).inv ≫ (rows (levels A)).map f ≫ (rowIso A true W).hom

private theorem pairMap_congr {A₀ A₁ : Sm} (e : A₀ ⟶ A₁) (V : generatingSets A₀.obj)
    (W : generatingSets A₁.obj) (he : ∀ x ∈ V.val, e.hom x ∈ W.val)
    {g₁ g₂ : Bool → Sm} (hg : g₁ = g₂)
    (h10 : g₁ false = A₀) (h11 : g₁ true = A₁)
    (h20 : g₂ false = A₀) (h21 : g₂ true = A₁) :
    pairMap e V W he g₁ h10 h11 = pairMap e V W he g₂ h20 h21 := by
  subst hg; rfl

/-- On equal orders, renaming the identity chart uses its unit on labels. -/
theorem identityLevels_inv_app (V : generatingSets U.obj) (s : (Δ × J)ᵒᵖᵒᵖ) :
    (identityLevels U V).inv.app s =
      (let L := identityLabel U V
       let A := inducedFunctor (Bool.rec (motive := fun _ => Sm) U ((R).obj L.chart))
       let r := rowIso A false V
       let q := rowIso A true L.generators
       let z := rowIso (R) L.chart L.generators
       let f : (⟨false,V⟩ : Label A) ⟶ ⟨true,L.generators⟩ :=
         ⟨InducedCategory.homMk (identityRing U V).hom, by
           classical
           intro x hx
           change _ ∈ (identityLabel U V).generators.val
           rw [identityLabel_image]
           exact Finset.mem_image_of_mem _ hx⟩
       ((r.inv ≫ (rows (levels A)).map f ≫ q.hom) ≫ z.inv).app s) := by
  have h := pairMap_congr (identityRing U V).hom V (identityLabel U V).generators
    (fun x hx => Finset.mem_image_of_mem _ hx)
    (show pairBase U ((R).obj (identityLabel U V).chart) =
        Bool.rec (motive := fun _ => Sm) U ((R).obj (identityLabel U V).chart) from
      funext fun b => by cases b <;> rfl)
    rfl rfl rfl rfl
  exact congrArg (fun m => (m ≫ (rowIso (R) (identityLabel U V).chart (identityLabel U V).generators).inv).app s) h

end Identity

end ListDescent

variable (U : Sm)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. Evaluate the whole-chart
system of a completed crystal at the identity étale chart with the specified
generators. Use equal precisions and then recover the stratification on
the completed nerve. -/
def evalList (V : generatingSets U.obj) :
    HatCrys (smoothSpec.obj (op U)) ⥤ Strat (forgetAlg (DV U V)) :=
  readSystem U V ⋙ (listReduction U V).inverse

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Reducing the evaluated
stratification at all equal orders recovers the original system on the
identity chart. The only change of rings identifies the representative
in the small étale site with the original affine. -/
def evalList_quotients (V : generatingSets U.obj) :
    evalList U V ⋙ (reduceTo (diagonalTower U V)
      (diagonalTower_surj U V) (diagonalTower_nil U V)).functor ≅
    equalOrders (etaleRings (smoothSpec.obj (op U))) ⋙
      atRow (levels (etaleRings (smoothSpec.obj (op U)))) (identityLabel U V) ⋙
        (identityExtension U V).push :=
  Functor.isoWhiskerLeft (readSystem U V) (listReduction U V).counitIso

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Evaluation commutes naturally
with the actual scalar extension to a larger finite generating set. -/
def evalList_bc {V W : generatingSets U.obj} (hVW : V ≤ W) :
    evalList U V ⋙ bc (u (enlargeMap U hVW)) ≅ evalList U W := by
  let P := (exists_extension (enlargeSystem U hVW)).some
  let e := listReduction U V
  let d := listReduction U W
  have i : (evalList U V ⋙ bc (u (enlargeMap U hVW))) ⋙ d.functor ≅ readSystem U W :=
    Functor.isoWhiskerLeft (evalList U V) (reductionChange U hVW P) ≪≫
      Functor.isoWhiskerLeft (readSystem U V) (Functor.isoWhiskerRight e.counitIso P.push) ≪≫
      read_change U hVW P
  exact Iso.isoCompInverse (H := d) i

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. A completed crystal on any
smooth affine is determined by one generating list, and every stratification
on that list comes from a completed crystal. -/
theorem evalList_isEquivalence (V : generatingSets U.obj) :
    (evalList U V).IsEquivalence := by
  have := read_equiv U V
  exact inferInstanceAs (readSystem U V ⋙ (listReduction U V).inverse).IsEquivalence

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96. The same evaluation
on vector bundles on all affine étale objects first takes whole quotients. -/
theorem wholeQuot_evalList_isEquivalence (V : generatingSets U.obj) :
    ((wholeQuot (smoothSpec.obj (op U))).functor ⋙ evalList U V).IsEquivalence := by
  have := evalList_isEquivalence U V
  infer_instance

end Masullo.Complete.Crystals
