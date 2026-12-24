module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Cover
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Equalizer

/-! # Local maps on arbitrary receiving lists -/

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

/-- A map on one test after base change, with the generators from the original test. -/
structure Sample (A B : Cart (levelsAt U)) where
  V : Test Y
  f : U ⟶ V
  X : Cart (levelsAt V)
  Z : Cart (levelsAt V)
  a : Move (applyTest f) A X
  b : Move (applyTest f) B Z
  m : X ⟶ Z

namespace Sample
variable (P Q : Sample A B)

@[expose] def Fits (l : A ⟶ B) := Move.Square P.a P.b l P.m

@[expose] def Compatible : Prop :=
  ∀ {T : Test Y} (p : P.V ⟶ T) (q : Q.V ⟶ T), P.f ≫ p = Q.f ≫ q →
    ∀ {C : Cart (levelsAt T)} (u : Move (applyTest p) P.Z C) (v : Move (applyTest q) Q.Z C),
      (∀ s y, u.app s (P.b.app s y) = v.app s (Q.b.app s y)) →
      ∀ s x, u.app s (P.m.hom.app s (P.a.app s x)) = v.app s (Q.m.hom.app s (Q.a.app s x))

@[expose] def atOpen {r : U.pres.ring.obj} (h : IsPrincipal r P.f) :
    (levelThickening U.pres.ring U.pres.list).LocalMap A B r :=
  ⟨_,applyTest P.f,(factor h).choose,(factor h).choose_spec.1,(factor h).choose_spec.2,
    P.X,P.Z,P.a,P.b,P.m⟩

private theorem common {r t : U.pres.ring.obj} (hr : IsPrincipal r P.f)
    (ht : IsPrincipal t Q.f) (h : P.Compatible Q) :
    ∃ N : (levelThickening U.pres.ring U.pres.list).LocalMap A B (r*t),
      (P.atOpen hr).Refines N ∧ (Q.atOpen ht).Refines N := by
  obtain ⟨W,p,q,w,hl⟩ := double_open hr ht
  let u := Move.unit (exists_extension (applyTest p)).some P.Z
  let z := Move.unit (exists_extension (applyTest p)).some P.X
  obtain ⟨m,hm⟩ := z.push u P.m
  let M : Sample A B := ⟨W,P.f ≫ p,_,_,P.a.comp z (applyTest_comp P.f p).symm,
    P.b.comp u (applyTest_comp P.f p).symm,m⟩
  have hw := (applyTest_comp Q.f q).symm.trans (congrArg applyTest w.symm)
  obtain ⟨v,hv⟩ := Q.b.factor M.b hw
  exact ⟨M.atOpen hl,⟨_,(applyTest_comp P.f p).symm,u,fun _ _ => rfl,fun i x => (hm i _).symm⟩,
    ⟨_,hw,v,hv,fun i x => (h p q w u v (fun k y => (hv k y).symm) i x).symm.trans
      (hm i _).symm⟩⟩

theorem glueOpen {s : Finset U.pres.ring.obj} (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (D : s → Sample A B) (hD : ∀ i, IsPrincipal i.val (D i).f)
    (h : ∀ i j, (D i).Compatible (D j)) :
    ∃ l : A ⟶ B, ∀ i, (D i).Fits l :=
  ((levelThickening U.pres.ring U.pres.list).descend_presented A B s hs
    (fun i => (D i).atOpen (hD i)) (fun i j => (D i).common (D j) (hD i) (hD j) (h i j))).exists

end Sample
local notation "FD" F:arg => Equivalence.functor (opOpEquivalence Shape) ⋙ Frame.diagonalDiagram F
local notation "FPatch" => FramedEtale.Patch
open FramedEtale.Patch

/-- The two scalar diagrams of a test and their effective comparison. -/
structure Display (U : Test Y) where
  F : Frame
  map : (FD F) ⟶ levelsAt U
  eff : Effective map

structure Model (H : Display U) (A : Cart (levelsAt U)) where
  obj : Cart (FD H.F)
  down : Move H.map obj A

def model (H : Display U) (A : Cart (levelsAt U)) : Model H A :=
  let w := Move.chooseSource H.eff A
  ⟨w.choose,w.choose_spec.some⟩

namespace Model
variable {H : Display U} (X : Model H A) (Z : Model H B)
    {G : Display V} {C : Cart (levelsAt V)} (T : Model G C)

theorem lift {f : U ⟶ V} {g : (FD H.F) ⟶ (FD G.F)} (w : H.map ≫ applyTest f = g ≫ G.map)
    (a : Move (applyTest f) A C) :
    ∃ t : Move g X.obj T.obj, ∀ s x, T.down.app s (t.app s x) = a.app s (X.down.app s x) :=
  T.down.descend G.eff (X.down.comp a rfl) w.symm

theorem maps (m : A ⟶ B) : ∃! l : X.obj ⟶ Z.obj, Move.Square X.down Z.down l m :=
  X.down.reflect Z.down H.eff m

end Model

/-- A framed presentation with its map to the target. -/
structure BaseChart (Y : SmSch) where
  F : Frame
  L : generatingSets F.R.obj
  coords : HasCoords F L
  v : Spec F.R.obj ⟶ Y.obj

namespace BaseChart
variable (O : BaseChart Y)
@[expose] def test : Test Y := ⟨⟨O.F.R,O.L⟩,O.v⟩
@[expose] def display : Display O.test := ⟨O.F,via O.F O.coords,via_effective O.F O.coords⟩

structure Part where
  V : Test Y
  f : O.test ⟶ V
  et : f.val.base.hom.hom.Etale

namespace Part
variable {O} (P Q : Part O)

@[expose] def patch : FPatch O.F := ⟨P.V.pres.ring,P.f.val.base,P.et⟩
theorem coords : HasCoords P.patch.frame P.V.pres.list :=
  inherited_coords O.F P.patch.base P.et O.coords P.f.val.labels

@[expose] def display : Display P.V :=
  ⟨P.patch.frame,via _ P.coords,via_effective _ P.coords⟩

theorem comm : O.display.map ≫ applyTest P.f = legTo P.patch ≫ P.display.map :=
  leg_square P.patch O.coords P.coords P.f.val.labels

theorem over (p : P.V ⟶ Q.V) (w : P.f ≫ p = Q.f) : P.patch.base ≫ p.val.base = Q.patch.base :=
  congrArg (fun z => z.val.base) w

@[expose] def arrow (p : P.V ⟶ Q.V) (w : P.f ≫ p = Q.f) :
    (FD P.patch.frame) ⟶ (FD Q.patch.frame) := edge _ (P.over Q p w)

theorem commArrow (p : P.V ⟶ Q.V) (w : P.f ≫ p = Q.f) :
    P.display.map ≫ applyTest p = P.arrow Q p w ≫ Q.display.map :=
  edge_square _ (P.over Q p w) (edge_etale _ (P.over Q p w)) P.coords Q.coords p.val.labels

theorem both : ∃ W : generatingSets (P.patch.pair Q.patch).ring.obj,
    (∀ x ∈ P.V.pres.list.val, (P.patch.fst Q.patch).hom x ∈ W.val) ∧
    (∀ x ∈ Q.V.pres.list.val, (P.patch.snd Q.patch).hom x ∈ W.val) :=
  receive P.V.pres Q.V.pres (P.patch.pair Q.patch).ring
    (P.patch.fst Q.patch) (P.patch.snd Q.patch)

@[expose] def pair : Part O := by
  let D := P.patch.pair Q.patch
  let V : Test Y := ⟨⟨D.ring,(P.both Q).choose⟩,Spec.map D.base.hom ≫ O.v⟩
  exact ⟨V,⟨⟨D.base,fun x hx => (P.both Q).choose_spec.1 _ (P.f.val.labels x hx)⟩,rfl⟩,D.etale⟩

@[expose] def fst : P.V ⟶ (P.pair Q).V :=
  ⟨⟨P.patch.fst Q.patch,(P.both Q).choose_spec.1⟩,lift_over (f := P.f) _ (P.patch.fst_over Q.patch)⟩
@[expose] def snd : Q.V ⟶ (P.pair Q).V :=
  ⟨⟨P.patch.snd Q.patch,(P.both Q).choose_spec.2⟩,lift_over (f := Q.f) _ (P.patch.snd_over Q.patch)⟩
theorem first : P.f ≫ P.fst Q = (P.pair Q).f :=
  Test.Hom.ext (Presented.Hom.ext (P.patch.fst_over Q.patch))
theorem second : Q.f ≫ P.snd Q = (P.pair Q).f :=
  Test.Hom.ext (Presented.Hom.ext (P.patch.snd_over Q.patch))

@[expose] def left := P.arrow (P.pair Q) (P.fst Q) (P.first Q)
@[expose] def right := Q.arrow (P.pair Q) (P.snd Q) (P.second Q)

theorem pushout (s) : IsPushout ((legTo P.patch).app s) ((legTo Q.patch).app s)
    ((P.left Q).app s) ((P.right Q).app s) := P.patch.pair_stage Q.patch s.unop.unop

end Part
variable {O} {I : Type} (X : I → Part O)

theorem flat [Finite I] (h : Covers (fun i => (X i).f)) (s) :
    ((FramedEtale.Products.tuple (fun i => legTo (X i).patch)).app s).hom.FaithfullyFlat := by
  apply FramedEtale.Patch.family_ff (fun i => (X i).patch) _ s.unop.unop
  intro x
  obtain ⟨i,_,y,hy⟩ := h x
  exact ⟨i,y,hy⟩
end BaseChart

end Masullo.Complete.Crystals.GlobalBasis
