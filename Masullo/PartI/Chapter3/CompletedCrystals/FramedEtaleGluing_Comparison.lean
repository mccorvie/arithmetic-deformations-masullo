module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Pairs

/-! # From the representative of an identity chart to the list comparison -/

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

@[expose] def ix : Kᵒᵖ ⥤ Index (R) × ℕ+ :=
  (CategoryTheory.Prod.sectR (L) K).op ⋙ (indices (R)).leftOp

@[expose] def small : Presented :=
  ⟨(R).obj (L).chart,(L).generators⟩

@[expose] def rename : P ⟶ small P := by
  classical
  refine ⟨(identityRing P.ring P.list).hom,?_⟩
  intro x hx
  change _ ∈ (L).generators.val
  rw [identityLabel_image]
  exact Finset.mem_image_of_mem _ hx

@[expose] def unname : small P ⟶ P := by
  classical
  refine ⟨(identityRing P.ring P.list).inv,?_⟩
  intro y hy
  change y ∈ (L).generators.val at hy
  rw [identityLabel_image] at hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have w := (identityRing P.ring P.list).hom_inv_id
  exact (CategoryTheory.congr_fun (congrArg (fun g => g.hom) w) x).symm ▸ hx

theorem rename_unname : rename P ≫ unname P = 𝟙 P :=
  Presented.Hom.ext (identityRing P.ring P.list).hom_inv_id

@[expose] def identify (s : Kᵒᵖᵒᵖ) :
    (small P).levels.obj (s.unop.unop.1,s.unop.unop.2,s.unop.unop.2) ≅
      (modRings (R)).obj ((ix P).op.obj s) :=
  eqToIso (congrArg (fun A => A.obj ((ix P).op.obj s)) (charts_rings (Y)))

/-- Characterizing formulas needed for the chosen identity-chart representative. -/
structure Formulas : Prop where
  over : Spec.map (rename P).base.hom = ((chartScheme (Y)).obj (L).chart).unop.hom
  finite (s : Kᵒᵖᵒᵖ) : (identityLevels P.ring P.list).inv.app s =
    (substMod (rename P)).app (s.unop.unop.1,s.unop.unop.2,s.unop.unop.2) ≫ (identify P s).hom

variable {P} {Q : Presented} (f : P ⟶ Q)

@[expose] def substitution : systemRings (diagonalTower P.ring P.list) ⟶
    systemRings (diagonalTower Q.ring Q.list) :=
  Functor.whiskerLeft (opOpEquivalence K).functor
    (Functor.uncurry.map ((flipFunctor _ _ _).map
      (Functor.whiskerLeft (Functor.diag J) (atOrders f))))

@[expose] def onReps : small P ⟶ small Q := unname P ≫ f ≫ rename Q

theorem coversMap (hp : Formulas P) (hq : Formulas Q) :
    Spec.map (onReps f).base.hom ≫ ((chartScheme (Y)).obj (L).chart).unop.hom =
      ((chartScheme (smoothSpec.obj (op Q.ring))).obj
        (identityLabel Q.ring Q.list).chart).unop.hom ≫ Spec.map f.base.hom := by
  erw [← hp.over, ← hq.over, ← Spec.map_comp, ← Spec.map_comp]
  have e : rename P ≫ onReps f = f ≫ rename Q := by
    rw [onReps, ← Category.assoc, rename_unname, Category.id_comp]
  exact congrArg (fun g : P ⟶ small Q => Spec.map g.base.hom) e

local notation "g" => smoothSpec.map f.base.op

@[expose] def whole (A : Presented) : Test (smoothSpec.obj (op A.ring)) :=
  ⟨small A,((chartScheme (smoothSpec.obj (op A.ring))).obj
    (identityLabel A.ring A.list).chart).unop.hom⟩

@[expose] def pairArrow (hp : Formulas P) (hq : Formulas Q) :
    whole P ⟶ (post (g)).obj (whole Q) :=
  ⟨onReps f, coversMap f hp hq⟩

@[expose] def pairs (hp : Formulas P) (hq : Formulas Q) :
    (ix P).op ⋙ (charts (Y)).op ⟶ (ix Q).op ⋙ (targetCharts (g)).op where
  app s := (CategoryTheory.Prod.mkHom
    (pairArrow f hp hq)
    (𝟙 (s.unop.unop.1,s.unop.unop.2,s.unop.unop.2))).op.op
  naturality s t u := by
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    refine CategoryTheory.Prod.hom_ext (Test.Hom.ext (Presented.Hom.ext ?_)) ?_
    · change (R).map (𝟙 (L).chart) ≫ (onReps f).base = (onReps f).base ≫
        (etaleRings (smoothSpec.obj (op Q.ring))).map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem pair_eq (hp : Formulas P) (hq : Formulas Q) (s : Kᵒᵖᵒᵖ) :
    pairSubstitution (g) (i := (ix P).obj s.unop) (j := (ix Q).obj s.unop)
      ((pairs f hp hq).app s) =
    (identify P s).inv ≫
      (substMod (onReps f)).app (s.unop.unop.1,s.unop.unop.2,s.unop.unop.2) ≫
        (identify Q s).hom := by
  rfl

@[expose] def repMap : (ix P).op ⋙ modRings (R) ⟶ (ix Q).op ⋙
    modRings (etaleRings (smoothSpec.obj (op Q.ring))) :=
  (identityLevels P.ring P.list).hom ≫ substitution f ≫ (identityLevels Q.ring Q.list).inv

private theorem commuteIso {A B C D E H : CommRingCat.{0}} (a : A ⟶ B)
    (i : B ≅ C) (b : B ⟶ D) (j : D ≅ E) (c : A ⟶ H) (d : H ⟶ D)
    (w : a ≫ b = c ≫ d) :
    (a ≫ i.hom) ≫ i.inv ≫ b ≫ j.hom = c ≫ d ≫ j.hom := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, w, Category.assoc]

theorem pair_rep (hp : Formulas P) (hq : Formulas Q) (s : Kᵒᵖᵒᵖ) :
    pairSubstitution (g) (i := (ix P).obj s.unop) (j := (ix Q).obj s.unop)
      ((pairs f hp hq).app s) = (repMap f).app s := by
  apply (cancel_epi ((identityLevels P.ring P.list).inv.app s)).mp
  have e : (identityLevels P.ring P.list).inv ≫ repMap f =
      substitution f ≫ (identityLevels Q.ring Q.list).inv := by
    exact Iso.inv_hom_id_assoc _ _
  refine Eq.trans ?_ (NatTrans.congr_app e s).symm
  rw [pair_eq, hp.finite, NatTrans.comp_app, hq.finite]
  refine commuteIso _ _ _ _ _ _ ?_
  have he : rename P ≫ onReps f = f ≫ rename Q := by
    rw [onReps, ← Category.assoc, rename_unname, Category.id_comp]
  exact NatTrans.congr_app (((substMod_comp _ _).symm.trans (congrArg substMod he)).trans
    (substMod_comp _ _)) (s.unop.unop.1,s.unop.unop.2,s.unop.unop.2)

end Representative
end Masullo.Complete.Crystals.FramedEtale
