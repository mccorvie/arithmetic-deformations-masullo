module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Geometry

/-! # Evaluating geometric isomorphisms on the double overlaps -/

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

variable {Y : SmSch} {F : Geometric.Family Y} {U V W : Test Y}
attribute [local instance] chartsEquiv testsEquiv

section
variable {X Z : SmSch} {p : X ⟶ Y} {q : X ⟶ Z} {M : HatCrys Y} {N : HatCrys Z}

@[expose] def unpack (p : X ⟶ Y) (q : X ⟶ Z)
    (e : (GlobalPull.pullHat p).obj M ≅ (GlobalPull.pullHat q).obj N) :
    (TestPull.pull p).obj ((allTests Y).obj M) ≅ (TestPull.pull q).obj ((allTests Z).obj N) :=
  (onMember p M).symm ≪≫ (allTests X).mapIso e ≪≫ onMember q N

def pack (p : X ⟶ Y) (q : X ⟶ Z)
    (e : (TestPull.pull p).obj ((allTests Y).obj M) ≅ (TestPull.pull q).obj ((allTests Z).obj N)) :
    (GlobalPull.pullHat p).obj M ≅ (GlobalPull.pullHat q).obj N :=
  (allTests X).preimageIso (onMember p M ≪≫ e ≪≫ (onMember q N).symm)

theorem unpack_pack
    (e : (TestPull.pull p).obj ((allTests Y).obj M) ≅ (TestPull.pull q).obj ((allTests Z).obj N)) :
    unpack p q (pack p q e) = e := by
  apply Iso.ext
  simp only [unpack,pack,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
    Functor.preimageIso_hom,Functor.map_preimage,Category.assoc,Iso.inv_hom_id_assoc,
    Iso.inv_hom_id,Category.comp_id]

end

/-- Evaluation on a test with a fixed presentation, varying only its map to the target. -/
@[expose] def atMap (M : Cart (rings Y)) {P : Presented} (v : Spec P.ring.obj ⟶ Y.obj) :
    Cart ((opOpEquivalence Shape).functor ⋙ P.levels) :=
  (row (Y := Y) ⟨P,v⟩).obj M

section
variable {R S : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}} {p : R ⟶ S}
  {A B C : Cart R} {A' B' C' : Cart S}
  {u : Move p A A'} {v : Move p B B'} {w : Move p C C'}

theorem chain {l : A ⟶ B} {m : B ⟶ C} {l' : A' ⟶ B'} {m' : B' ⟶ C'}
    (h : Move.Square u v l l') (k : Move.Square v w m m') :
    Move.Square u w (l ≫ m) (l' ≫ m') :=
  fun i x => (congrArg (m'.hom.app i) (h i x)).trans (k i _)

theorem reverseSquare {l : A ≅ B} {m : A' ≅ B'}
    (h : Move.Square u v l.hom m.hom) : Move.Square v u l.inv m.inv := by
  intro i x
  apply ((ev S i).mapIso m).toLinearEquiv.injective
  have e (x) : l.hom.hom.app i (l.inv.hom.app i x) = x :=
    CategoryTheory.congr_fun ((ev R i).mapIso l).inv_hom_id x
  exact (CategoryTheory.congr_fun ((ev S i).mapIso m).inv_hom_id _).trans
    ((h i _).trans (congrArg (v.app i) (e x))).symm

end

section
variable {X Z : SmSch}
@[expose] def readPair (p : X ⟶ Y) (q : X ⟶ Z) {M : Cart (rings Y)} {N : Cart (rings Z)}
    (e : (TestPull.pull p).obj M ≅ (TestPull.pull q).obj N) (T : Test X) :
    atMap M (P := T.pres) (T.into ≫ p.hom) ≅ atMap N (P := T.pres) (T.into ≫ q.hom) :=
  (row T).mapIso e

theorem readPair_natural (p : X ⟶ Y) (q : X ⟶ Z) {M : Cart (rings Y)} {N : Cart (rings Z)}
    (e : (TestPull.pull p).obj M ≅ (TestPull.pull q).obj N) {T T' : Test X} (f : T ⟶ T') :
    Move.Square (transition M ((post p).map f)) (transition N ((post q).map f))
      (readPair p q e T).hom (readPair p q e T').hom :=
  Rows.natural e.hom f

@[expose] def readAt (p : X ⟶ Y) (q : X ⟶ Z) {M : Cart (rings Y)} {N : Cart (rings Z)}
    (e : (TestPull.pull p).obj M ≅ (TestPull.pull q).obj N) (T : Test X)
    {v : Spec T.pres.ring.obj ⟶ Y.obj} {w : Spec T.pres.ring.obj ⟶ Z.obj}
    (h : T.into ≫ p.hom = v) (k : T.into ≫ q.hom = w) :
    atMap M (P := T.pres) v ≅ atMap N (P := T.pres) w :=
  by
    subst v w
    exact readPair p q e T

theorem readAt_nat (p : X ⟶ Y) (q : X ⟶ Z) {M : Cart (rings Y)} {N : Cart (rings Z)}
    (e : (TestPull.pull p).obj M ≅ (TestPull.pull q).obj N) {T T' : Test X} (f : T ⟶ T')
    {v : Spec T.pres.ring.obj ⟶ Y.obj} {w : Spec T.pres.ring.obj ⟶ Z.obj}
    (h : T.into ≫ p.hom = v) (k : T.into ≫ q.hom = w)
    {v' : Spec T'.pres.ring.obj ⟶ Y.obj} {w' : Spec T'.pres.ring.obj ⟶ Z.obj}
    (h' : T'.into ≫ p.hom = v') (k' : T'.into ≫ q.hom = w')
    (a : Spec.map f.val.base.hom ≫ v = v') (b : Spec.map f.val.base.hom ≫ w = w') :
    Move.Square (transition M (U := ⟨T.pres,v⟩) (V := ⟨T'.pres,v'⟩) ⟨f.val,a⟩)
      (transition N (U := ⟨T.pres,w⟩) (V := ⟨T'.pres,w'⟩) ⟨f.val,b⟩)
      (readAt p q e T h k).hom (readAt p q e T' h' k').hom := by
  subst v w v' w'
  exact readPair_natural p q e f

end

/-- The ordinary isomorphisms on the scheme-theoretic double overlaps. -/
structure Edges (F : Geometric.Family Y) (M : ∀ i, HatCrys (F.U i)) where
  app : ∀ i j, (GlobalPull.pullHat (first F i j)).obj (M i) ≅
      (GlobalPull.pullHat (second F i j)).obj (M j)

namespace Edges
variable {M : ∀ i, HatCrys (F.U i)} (e : Edges F M)

@[expose] def eval (a b : Leg F U) : a.value M ≅ b.value M :=
  readAt (first F a.i b.i) (second F a.i b.i)
    (unpack (M := M a.i) (N := M b.i) (first F a.i b.i) (second F a.i b.i) (e.app a.i b.i))
    (a.pair b) (a.fst b) (a.snd b)

theorem natural (a b : Leg F U) (f : U ⟶ V) :
    Move.Square (a.move M f) (b.move M f) (e.eval a b).hom (e.eval (a.res f) (b.res f)).hom :=
  readAt_nat (first F a.i b.i) (second F a.i b.i)
    (unpack (M := M a.i) (N := M b.i) (first F a.i b.i) (second F a.i b.i) (e.app a.i b.i))
    (a.pairArrow b f) (a.fst b) (a.snd b) ((a.res f).fst (b.res f))
    ((a.res f).snd (b.res f)) rfl rfl

end Edges

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 97. Ordinary étale descent
data. The triple equation is evaluated on every smooth affine test of the
triple fibre product. A test there is precisely three legs over one test
of the base. The extensions to all tests are computed by equivalence. -/
structure Datum (F : Geometric.Family Y) where
  obj : ∀ i, HatCrys (F.U i)
  iso : Edges F obj
  cocycle {U : Test Y} (a b c : Leg F U) :
    iso.eval a b ≪≫ iso.eval b c = iso.eval a c

end Masullo.Complete.Crystals.GlobalBasis
