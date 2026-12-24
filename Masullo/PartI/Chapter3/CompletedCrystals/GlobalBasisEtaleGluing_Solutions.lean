module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Maps

/-! # Gluing identifications and scalar extensions -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

private def sample (P : Witness A B) : Sample A B := ⟨_,P.f,_,_,P.a,P.b,𝟙 _⟩

theorem glueIso {I : Type*} (D : I → Witness A B) (hc : Covers (fun i => (D i).f))
    (h : ∀ i j, (D i).Compatible (D j)) :
    ∃ e : A ≅ B, ∀ r, (D r).Fits e.hom := by
  obtain ⟨l,hl,_⟩ := Sample.glue (fun i => sample (D i)) hc h
  obtain ⟨m,hm,_⟩ := Sample.glue (fun i => sample (D i).flip) hc
    (fun i j => (D i).flip_compatible (D j) (h i j))
  have w (i s x) : (D i).b.app s (l.hom.app s x) = (D i).a.app s x := (hl i s x).symm
  have t (i s x) : (D i).a.app s (m.hom.app s x) = (D i).b.app s x := (hm i s x).symm
  exact ⟨⟨l,m,separated hc (fun i => (D i).a) _ _ (fun i s x => (t i s _).trans (w i s x)),
    separated hc (fun i => (D i).b) _ _ (fun i s x => (w i s _).trans (t i s x))⟩,w⟩

variable {R : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}} {p : R ⟶ levelsAt U} {M : Cart R}

private def induced (P : View p M B) (a : Move p M A) : Witness A B :=
  ⟨P.V,P.f,P.C,(a.factor P.a rfl).choose,P.b⟩

private theorem induced_compat (P Q : View p M B) (a : Move p M A) (h : P.Compatible Q) :
    (induced P a).Compatible (induced Q a) := by
  intro W u v w C c e hw i
  have eq := square (f := P.f) (g := Q.f) (p := u) (q := v) w
  let l := (induced P a).a.comp c eq
  let m := (induced Q a).a.comp e rfl
  refine (a.base i).unique (l.base i) (m.base i) fun x => ?_
  exact (congrArg (c.app i) ((a.factor P.a rfl).choose_spec i x)).trans
    ((h u v w c e hw i x).trans (congrArg (e.app i) ((a.factor Q.a rfl).choose_spec i x).symm))

theorem glueView {I : Type*} (D : I → View p M B) (hc : Covers (fun i => (D i).f))
    (h : ∀ i j, (D i).Compatible (D j)) :
    ∃ a : Move p M B, ∀ r, (D r).Fits a := by
  let b := Move.unit (exists_extension p).some M
  obtain ⟨e,he⟩ := glueIso (fun i => induced (D i) b) hc
    (fun i j => induced_compat _ _ b (h i j))
  exact ⟨b.post e,fun r i x =>
    (he r i (b.app i x)).trans ((b.factor (D r).a rfl).choose_spec i x)⟩

/-- A cartesian system on a collection of tests closed under refinement. -/
structure Partial (Y : SmSch) where
  good : Test Y → Prop
  post {U V : Test Y} (f : U ⟶ V) : good U → good V
  cover (U : Test Y) (x : Spec U.pres.ring.obj) :
    ∃ (V : Test Y) (f : U ⟶ V), good V ∧ f.val.base.hom.hom.Etale ∧
      x ∈ Set.range (Spec.map f.val.base.hom)
  obj (U : Test Y) : good U → Cart (levelsAt U)
  map {U V : Test Y} (f : U ⟶ V) (h : good U) (k : good V) :
    Move (applyTest f) (obj U h) (obj V k)
  comp {U V W : Test Y} (f : U ⟶ V) (g : V ⟶ W) {u : U ⟶ W} (e : f ≫ g = u)
    (h : good U) (k : good V) (l : good W) (s x) :
    (map g k l).app s ((map f h k).app s x) = (map u h l).app s x

namespace Partial
variable (D : Partial Y)

/-- An extension with specified readings on every test in the original collection. -/
structure Solution (U : Test Y) where
  X : Cart (levelsAt U)
  read {V : Test Y} (f : U ⟶ V) (h : D.good V) : Move (applyTest f) X (D.obj V h)
  law {V W : Test Y} (f : U ⟶ V) (g : V ⟶ W) {u : U ⟶ W} (e : f ≫ g = u)
    (h : D.good V) (k : D.good W) (s x) :
    (D.map g h k).app s ((read f h).app s x) = (read u k).app s x

@[expose] def initial (h : D.good U) : D.Solution U where
  X := D.obj U h
  read f k := D.map f h k
  law := by intros V W f g u e k l; exact D.comp f g e h k l

structure Index (U : Test Y) where
  V : Test Y
  f : U ⟶ V
  h : D.good V

theorem covers (U : Test Y) : Covers (fun i : D.Index U => i.f) := by
  intro x
  obtain ⟨V,f,h,e,hx⟩ := D.cover U x
  exact ⟨⟨V,f,h⟩,e,hx⟩

namespace Solution
variable {D} (P : D.Solution U) (Q : D.Solution V) (T : D.Solution W)

theorem detect {R : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}} {M : Cart R} {p : R ⟶ levelsAt U}
    (a b : Move p M P.X)
    (h : ∀ {V} (f : U ⟶ V) (k : D.good V) s x,
      (P.read f k).app s (a.app s x) = (P.read f k).app s (b.app s x)) (s x) :
    a.app s x = b.app s x :=
  separatedMove (D.covers U) (fun i => P.read i.f i.h) a b (fun i => h i.f i.h) s x

@[expose] def view (f : U ⟶ V) (i : D.Index V) : View (applyTest f) P.X Q.X :=
  ⟨_,i.f,_,changeMove (P.read (f ≫ i.f) i.h) (applyTest_comp _ _), Q.read i.f i.h⟩

theorem compatible (f : U ⟶ V) (i j : D.Index V) :
    (P.view Q f i).Compatible (P.view Q f j) := by
  intro W p q w C c d h
  change i.V ⟶ W at p
  change j.V ⟶ W at q
  change i.f ≫ p = j.f ≫ q at w
  have hw := D.post p i.h
  obtain ⟨r,hr⟩ := (D.map p i.h hw).factor c (g := 𝟙 _) (Category.comp_id _)
  have hd (s y) : r.app s ((D.map q j.h hw).app s y) = d.app s y := by
    refine ((Q.read j.f j.h).base s).unique (((D.map q j.h hw).comp r
      (Category.comp_id _)).base s) (d.base s) ?_ _
    intro x
    exact (congrArg (r.app s) ((Q.law _ _ w.symm j.h hw s x).trans
      (Q.law _ _ rfl i.h hw s x).symm)).trans ((hr s _).trans (h s x))
  have e : (f ≫ i.f) ≫ p = (f ≫ j.f) ≫ q := by rw [Category.assoc,w,Category.assoc]
  exact fun s x => (hr s _).symm.trans ((congrArg (r.app s)
    ((P.law _ _ e i.h hw s x).trans (P.law _ _ rfl j.h hw s x).symm)).trans (hd s _))

def transport (f : U ⟶ V) : Move (applyTest f) P.X Q.X :=
  (glueView (P.view Q f) (D.covers V) (P.compatible Q f)).choose

theorem reads (f : U ⟶ V) (g : V ⟶ W) (h : D.good W) (s x) :
    (Q.read g h).app s ((P.transport Q f).app s x) = (P.read (f ≫ g) h).app s x :=
  (glueView (P.view Q f) (D.covers V) (P.compatible Q f)).choose_spec ⟨W,g,h⟩ s x

theorem identity (s x) : (P.transport P (𝟙 U)).app s x = x := by
  refine (P.detect _ (idle P.X) ?_ s x).trans (idle_app _ _ _)
  intro V f h i y
  rw [reads, Category.id_comp, idle_app]

theorem comp (f : U ⟶ V) (g : V ⟶ W) {u : U ⟶ W} (e : f ≫ g = u) (s x) :
    (Q.transport T g).app s ((P.transport Q f).app s x) = (P.transport T u).app s x := by
  subst u
  refine T.detect ((P.transport Q f).comp (Q.transport T g) (applyTest_comp f g).symm)
    (P.transport T _) ?_ s x
  intro L p h i y
  dsimp only [Move.comp]
  rw [reads, reads, reads, Category.assoc]

include P in
theorem extend (f : U ⟶ V) : Nonempty (D.Solution V) := by
  let a := Move.unit (exists_extension (applyTest f)).some P.X
  have get {W : Test Y} (g : V ⟶ W) (h : D.good W) :=
    a.factor (P.read (f ≫ g) h) (applyTest_comp f g).symm
  refine ⟨⟨_,fun g h => (get g h).choose,?_⟩⟩
  intro R S g p u e h k s
  refine (a.base s).unique (((get g h).choose.comp (D.map p h k)
    ((applyTest_comp g p).symm.trans (congrArg applyTest e))).base s) ((get u k).choose.base s) ?_
  intro x
  exact (congrArg ((D.map p h k).app s) ((get g h).choose_spec s x)).trans
    ((P.law _ _ (by rw [Category.assoc,e]) h k s x).trans ((get u k).choose_spec s x).symm)

end Solution
end Partial

end Masullo.Complete.Crystals.GlobalBasis
