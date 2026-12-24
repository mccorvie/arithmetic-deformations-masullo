module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Comparison

/-! # Comparison of restriction functors -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J

namespace Representative
variable (P : Presented)
local notation "Y" => smoothSpec.obj (op P.ring)
local notation "R" => etaleRings (Y)
local notation "L" => identityLabel P.ring P.list

variable {P} {Q : Presented} (f : P ⟶ Q)
local notation "g" => smoothSpec.map f.base.op

private theorem collapse {C D H : Type} [SmallCategory C] [SmallCategory D] [SmallCategory H]
    (A : Cᵒᵖ ⥤ CommRingCat.{0}) (i : D ⥤ C) (j : H ⥤ D) :
    ListDescent.restrict i A ⋙ ListDescent.restrict j _ = TestPull.restrict (j ⋙ i) A := rfl

private def row (P : Presented) := equalOrders (etaleRings (smoothSpec.obj (op P.ring))) ⋙
  atRow (ListDescent.levels (etaleRings (smoothSpec.obj (op P.ring)))) (identityLabel P.ring P.list)

private def rowCompare (A : Presented) : row A ≅ TestPull.restrict (ix A)
    (modRings (etaleRings (smoothSpec.obj (op A.ring)))) :=
  eqToIso (collapse _ (indices _).leftOp (CategoryTheory.Prod.sectR (identityLabel A.ring A.list) K).op)

private def atPairs (hp : Formulas P) (hq : Formulas Q) (D : Extension (repMap f)) :
    row P ⋙ D.push ≅ GlobalPull.pullHat (g) ⋙ row Q :=
  Functor.isoWhiskerRight (rowCompare P) D.push ≪≫
    onPairs (g) (ix P) (ix Q) (pairs f hp hq) D (pair_rep f hp hq) ≪≫
    Functor.isoWhiskerLeft (GlobalPull.pullHat (g)) (rowCompare Q).symm

section
variable {A B C D E H : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E] [Category* H]

private def paste (i : A ⥤ B) (j : D ⥤ E) (e : A ⥤ D) (p : B ⥤ C) (q : E ⥤ H)
    (k : C ⥤ H) (m : B ⥤ E) (α : p ⋙ k ≅ m ⋙ q) (β : i ⋙ m ≅ e ⋙ j) :
    (i ⋙ p) ⋙ k ≅ e ⋙ (j ⋙ q) :=
  Functor.isoWhiskerLeft i α ≪≫ Functor.isoWhiskerRight β q

private def cancelReduction (i : A ⥤ B) (j : D ⥤ E) (e : A ⥤ D) (p : B ≌ C) (q : E ≌ H)
    (k : C ⥤ H) (m : B ⥤ E) (u : A ⥤ C) (v : D ⥤ H)
    (α : m ⋙ q.functor ≅ p.functor ⋙ k) (β : i ⋙ p.functor ≅ u) (γ : j ⋙ q.functor ≅ v)
    (δ : u ⋙ k ≅ e ⋙ v) : i ⋙ m ≅ e ⋙ j := by
  let d : (i ⋙ m) ⋙ q.functor ≅ (e ⋙ j) ⋙ q.functor :=
    Functor.isoWhiskerLeft i α ≪≫ Functor.isoWhiskerRight β k ≪≫ δ ≪≫
      Functor.isoWhiskerLeft e γ.symm
  exact ((CategoryTheory.Functor.whiskeringRight _ _ _).obj q.functor).preimageIso d

end

private def read (A : Presented) := row A ⋙ (identityExtension A.ring A.list).push

private def readChange (hp : Formulas P) (hq : Formulas Q) (E : Extension (substitution f)) :
    read P ⋙ E.push ≅ GlobalPull.pullHat (g) ⋙ read Q := by
  let D := (exists_extension (repMap f)).some
  have w : (identityLevels P.ring P.list).hom ≫ substitution f =
      repMap f ≫ (identityLevels Q.ring Q.list).hom := by
    erw [repMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  let k := exchange (identityExtension P.ring P.list) E D (identityExtension Q.ring Q.list) w
  exact paste (row P) (row Q) (GlobalPull.pullHat (g)) (identityExtension P.ring P.list).push
    (identityExtension Q.ring Q.list).push E.push D.push k (atPairs f hp hq D)

private def reduce (P : Presented) : Strat (forgetAlg (DV P.ring P.list)) ≌
    ObjectProperty.FullSubcategory (finiteCartesian (systemRings (diagonalTower P.ring P.list))) :=
  reduceTo _ (diagonalTower_surj P.ring P.list) (diagonalTower_nil P.ring P.list)

private def reductionChange (E : Extension (substitution f)) :
    bc (substLimit f) ⋙ (reduce Q).functor ≅ (reduce P).functor ⋙ E.push := by
  refine towerChange (B := diagonalTower P.ring P.list) (B' := diagonalTower Q.ring Q.list)
    (substLimit f) _ _ _ _ E ?_
  intro a n
  rw [← listProj_diag P.ring P.list a n.unop, ← listProj_diag Q.ring Q.list a n.unop]
  exact NatTrans.congr_app (substLimit_proj f n.unop n.unop) a

private def evaluation (A : Presented) :
    evalList A.ring A.list ⋙ (reduce A).functor ≅ read A :=
  evalList_quotients A.ring A.list

/-- Compare list evaluation with the global restriction, assuming just
the two computations for each chosen representative. -/
def evalPull (hp : Formulas P) (hq : Formulas Q) :
    evalList P.ring P.list ⋙ bc (substLimit f) ≅
      GlobalPull.pullHat (g) ⋙ evalList Q.ring Q.list := by
  let E := (exists_extension (substitution f)).some
  exact cancelReduction (evalList P.ring P.list) (evalList Q.ring Q.list)
    (GlobalPull.pullHat (g)) (reduce P) (reduce Q) E.push (bc (substLimit f)) (read P) (read Q)
    (reductionChange f E) (evaluation P) (evaluation Q) (readChange f hp hq E)

/-- At each order the scalar extension in the comparison is the one
specified by the actual geometric pair. -/
def onPair (hp : Formulas P) (hq : Formulas Q) (s : Kᵒᵖᵒᵖ) :
    evalHat (Y) ((ix P).obj s.unop) ⋙ ModuleCat.extendScalars ((repMap f).app s).hom ≅
      GlobalPull.pullHat (g) ⋙
        evalHat (smoothSpec.obj (op Q.ring)) ((ix Q).obj s.unop) := by
  rw [← pair_rep f hp hq s]
  exact GlobalPull.onPair (g) ((pairs f hp hq).app s)

end Representative

namespace Patch
open EtaleDescent Representative Masullo.ADII.Site.Frame.TaylorEquivalence
variable {F : Frame} (X : Patch F)

private def combine {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] (a : A ⥤ E) (b : A ⥤ B) (c : B ⥤ C) (d : C ⥤ E)
    (f : A ⥤ D) (g : D ⥤ C) (h : D ⥤ E)
    (e : a ≅ b ⋙ c ⋙ d) (u : b ⋙ c ≅ f ⋙ g) (v : h ≅ g ⋙ d) : a ≅ f ⋙ h :=
  e ≪≫ Functor.isoWhiskerRight u d ≪≫ Functor.isoWhiskerLeft f v.symm

private def framedPull (spec : ∀ A : Presented, Formulas A)
    {V : generatingSets F.R.obj} {W : generatingSets X.frame.R.obj}
    (hV : HasCoords F V) (hW : HasCoords X.frame W)
    (h : ∀ x ∈ V.val, X.base.hom x ∈ W.val) :
    (hatCrysFramedEquiv F).functor ⋙ pullConnection X.restrict ≅
      GlobalPull.pullHat (smoothSpec.map X.base.op) ⋙ (hatCrysFramedEquiv X.frame).functor :=
  combine _ (evalList F.R V) (bc (X.listMap h)) (framedListEquiv X.frame W hW).functor
    (GlobalPull.pullHat (smoothSpec.map X.base.op)) (evalList X.frame.R W) _
    (X.evalComparison hV hW h) (evalPull (X.onLists h) (spec _) (spec _))
    (hatCrysFramedEquiv_on X.frame W hW)

/-- The inherited-frame pullback square, conditional only on the
computations for the chosen small-model representatives. -/
def restrictionSquare (spec : ∀ A : Presented, Formulas A) :
    (hatCrysFramedEquiv F).functor ⋙ pullConnection X.restrict ≅
      GlobalPull.pullHat (smoothSpec.map X.base.op) ⋙ (hatCrysFramedEquiv X.frame).functor := by
  let V := (framedGenerators F).val
  let P : Presented := ⟨F.R,V⟩
  let Q : Presented := ⟨X.frame.R,(framedGenerators X.frame).val⟩
  let W := withImages P Q X.base
  let h : ∀ x ∈ V.val, X.base.hom x ∈ W.val := (toImages P Q X.base).labels
  let hV : HasCoords F V := (framedGenerators F).property
  let hW := inherited_coords F X.base X.etale hV h
  exact X.framedPull spec hV hW h

/-- Evaluate a crystal on any smooth scheme on a framed affine test. -/
@[expose] def onTest {Y : Descent.smoothSchemes.FullSubcategory} (F : Frame)
    (p : smoothSpec.obj (op F.R) ⟶ Y) :
    HatCrys Y ⥤ F.Connection :=
  GlobalPull.pullHat p ⋙ (hatCrysFramedEquiv F).functor

def onTestId (F : Frame) : onTest F (𝟙 _) ≅ (hatCrysFramedEquiv F).functor :=
  Functor.isoWhiskerRight (GlobalPull.pullHatId _) (hatCrysFramedEquiv F).functor

private def composeTest {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] (p : A ⥤ B) (q : B ⥤ C) (r : A ⥤ C)
    (a : B ⥤ D) (b : C ⥤ E) (g : D ⥤ E)
    (u : a ⋙ g ≅ q ⋙ b) (v : p ⋙ q ≅ r) : (p ⋙ a) ⋙ g ≅ r ⋙ b :=
  Functor.isoWhiskerLeft p u ≪≫ Functor.isoWhiskerRight v b

/-- The same comparison for a refinement over a smooth scheme. -/
def onTestRefine (spec : ∀ A : Presented, Formulas A)
    {Y : Descent.smoothSchemes.FullSubcategory} (p : smoothSpec.obj (op F.R) ⟶ Y) :
    onTest F p ⋙ pullConnection X.restrict ≅
      onTest X.frame (smoothSpec.map X.base.op ≫ p) :=
  composeTest (GlobalPull.pullHat p) (GlobalPull.pullHat (smoothSpec.map X.base.op))
    (GlobalPull.pullHat (smoothSpec.map X.base.op ≫ p)) (hatCrysFramedEquiv F).functor
    (hatCrysFramedEquiv X.frame).functor (pullConnection X.restrict)
    (X.restrictionSquare spec) (GlobalPull.pullHatComp (smoothSpec.map X.base.op) p)

end Patch
end Masullo.Complete.Crystals.FramedEtale
