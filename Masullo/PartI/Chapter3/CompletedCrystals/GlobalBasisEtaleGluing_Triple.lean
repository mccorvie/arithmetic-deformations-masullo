module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Scheme

/-! # The cocycle on the scheme-theoretic triple fibre product -/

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

namespace Triple
variable (F : Geometric.Family Y) (i j k : F.I)

@[expose] def d : double F i j ⟶ Y := first F i j ≫ F.f i

/-- The triple fibre product of the cover members. -/
@[expose] def space : SmSch :=
  letI := F.etale k
  ⟨pullback (d F i j).hom (F.f k).hom,
    smoothOver (X := double F i j) (pullback.fst (d F i j).hom (F.f k).hom)⟩

@[expose] def pair : space F i j k ⟶ double F i j :=
  ObjectProperty.homMk (pullback.fst _ _)

@[expose] def base : space F i j k ⟶ Y := pair F i j k ≫ d F i j

@[expose] def one : OverMember F (base F i j k) :=
  ⟨i,pair F i j k ≫ first F i j,Category.assoc _ _ _⟩

@[expose] def two : OverMember F (base F i j k) :=
  ⟨j,pair F i j k ≫ second F i j,by
    have w : (second F i j).hom ≫ (F.f j).hom = (d F i j).hom := pullback.condition.symm
    exact (Category.assoc _ _ _).trans (congrArg ((pair F i j k).hom ≫ ·) w)⟩

@[expose] def three : OverMember F (base F i j k) :=
  ⟨k,ObjectProperty.homMk (pullback.snd (d F i j).hom (F.f k).hom),pullback.condition.symm⟩

variable {F}
variable (a b c : Leg F U)

theorem pair_over : (a.pair b).into ≫ (d F a.i b.i).hom = U.into :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (F.f a.i).hom) (a.fst b)).trans a.w)

@[expose] def point : Test (space F a.i b.i c.i) :=
  ⟨U.pres,pullback.lift (a.pair b).into c.v ((pair_over a b).trans c.w.symm)⟩

theorem pair_eq : (point a b c).into ≫ (pair F a.i b.i c.i).hom = (a.pair b).into :=
  pullback.lift_fst _ _ _

theorem base_eq : (point a b c).into ≫ (base F a.i b.i c.i).hom = U.into :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (d F a.i b.i).hom) (pair_eq a b c)).trans (pair_over a b))

theorem one_eq : ((one F a.i b.i c.i).leg (point a b c)).v = a.v :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (first F a.i b.i).hom) (pair_eq a b c)).trans (a.fst b))

theorem two_eq : ((two F a.i b.i c.i).leg (point a b c)).v = b.v :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (second F a.i b.i).hom) (pair_eq a b c)).trans (a.snd b))

theorem three_eq : ((three F a.i b.i c.i).leg (point a b c)).v = c.v :=
  pullback.lift_snd _ _ _

end Triple

namespace Edges
open Triple

variable {M : ∀ i, HatCrys (F.U i)} (e : Edges F M)

/-- The ordinary Čech cocycle as an equality of isomorphisms of
completed crystals on each triple fibre product. -/
@[expose] def Cocycle : Prop :=
  ∀ i j k, e.restrictTo (one F i j k) (two F i j k) ≪≫
    e.restrictTo (two F i j k) (three F i j k) =
    e.restrictTo (one F i j k) (three F i j k)

private theorem transfer {P : Presented} {u v : Spec P.ring.obj ⟶ Y.obj}
    (h : v = u) (a b c : Leg F ⟨P,u⟩)
    (x : Spec P.ring.obj ⟶ (F.U a.i).obj) (hx : x ≫ (F.f a.i).hom = v)
    (y : Spec P.ring.obj ⟶ (F.U b.i).obj) (hy : y ≫ (F.f b.i).hom = v)
    (z : Spec P.ring.obj ⟶ (F.U c.i).obj) (hz : z ≫ (F.f c.i).hom = v)
    (ex : x = a.v) (ey : y = b.v) (ez : z = c.v)
    (w : e.eval (U := ⟨P,v⟩) ⟨a.i,x,hx⟩ ⟨b.i,y,hy⟩ ≪≫
      e.eval (U := ⟨P,v⟩) ⟨b.i,y,hy⟩ ⟨c.i,z,hz⟩ =
      e.eval (U := ⟨P,v⟩) ⟨a.i,x,hx⟩ ⟨c.i,z,hz⟩) :
    e.eval a b ≪≫ e.eval b c = e.eval a c := by
  subst v x y z
  exact w

private theorem evaluate (h : e.Cocycle) (i j k : F.I) (T : Test (space F i j k)) :
    e.eval ((one F i j k).leg T) ((two F i j k).leg T) ≪≫
      e.eval ((two F i j k).leg T) ((three F i j k).leg T) =
      e.eval ((one F i j k).leg T) ((three F i j k).leg T) :=
  (e.triangle_iff (one F i j k) (two F i j k) (three F i j k)).mp (h i j k) T

theorem cocycle_iff : e.Cocycle ↔
    ∀ {U : Test Y} (a b c : Leg F U), e.eval a b ≪≫ e.eval b c = e.eval a c := by
  constructor
  · intro h U a b c
    let A := one F a.i b.i c.i
    let B := two F a.i b.i c.i
    let C := three F a.i b.i c.i
    let T := point a b c
    have w := e.evaluate h a.i b.i c.i T
    exact e.transfer (P := U.pres) (base_eq a b c) a b c
      (A.leg T).v (A.leg T).w (B.leg T).v (B.leg T).w (C.leg T).v (C.leg T).w
      (one_eq a b c) (two_eq a b c) (three_eq a b c) w
  · intro h i j k
    exact (e.triangle_iff (one F i j k) (two F i j k) (three F i j k)).mpr
      fun T => h ((one F i j k).leg T) ((two F i j k).leg T) ((three F i j k).leg T)

end Edges

/-- Form a descent datum from geometric objects, overlap isomorphisms
and the ordinary equation on the triple fibre products. -/
@[expose] def ofCocycle (M : ∀ i, HatCrys (F.U i)) (e : Edges F M) (h : e.Cocycle) :
    Datum F := ⟨M,e,e.cocycle_iff.mp h⟩

theorem Datum.geometric_cocycle (D : Datum F) : D.iso.Cocycle :=
  D.iso.cocycle_iff.mpr D.cocycle

end Masullo.Complete.Crystals.GlobalBasis
