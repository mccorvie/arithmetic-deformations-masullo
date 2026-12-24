module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Sieve

/-! # Recovering isomorphisms on the double overlaps -/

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

theorem cancelIso {C : Type*} [Category* C] {A B Z : C} (e : A ≅ B) {m n : B ⟶ Z}
    (h : e.hom ≫ m = e.hom ≫ n) : m = n := (cancel_epi e.hom).mp h

namespace Overlap
variable {i j : F.I} (T : Test (double F i j))

@[expose] def base : Test Y :=
  (post (F.f i)).obj ((post (first F i j)).obj T)

@[expose] def left : Leg F (base T) := ⟨i,T.into ≫ (first F i j).hom,rfl⟩

@[expose] def right : Leg F (base T) :=
  ⟨j,T.into ≫ (second F i j).hom,by
    have w : (second F i j).hom ≫ (F.f j).hom = (first F i j).hom ≫ (F.f i).hom :=
      pullback.condition.symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (T.into ≫ ·) w).trans (Category.assoc _ _ _).symm)⟩

end Overlap
open Overlap

namespace Reading
variable {X : Cart (rings Y)} {M : ∀ i, HatCrys (F.U i)} (r : Reading F X M)

@[expose] def compare (a b : Leg F U) : a.value M ≅ b.value M :=
  (r.iso a).symm ≪≫ r.iso b

variable (i j : F.I)

private theorem gluePair :
    ∃ e : (TestPull.pull (first F i j)).obj ((allTests _).obj (M i)) ≅
        (TestPull.pull (second F i j)).obj ((allTests _).obj (M j)),
      ∀ T, readPair (first F i j) (second F i j) e T = r.compare (left T) (right T) := by
  apply joinIso (X := (TestPull.pull (first F i j)).obj ((allTests _).obj (M i)))
    (Z := (TestPull.pull (second F i j)).obj ((allTests _).obj (M j)))
    (fun T => r.compare (left T) (right T))
  intro T T' f
  let g := (post (F.f i)).map ((post (first F i j)).map f)
  have h := r.law' (left T) g (left T').v (left T').w ((post (first F i j)).map f).over
  have k := r.law' (right T) g (right T').v (right T').w ((post (second F i j)).map f).over
  exact chain (reverseSquare h) k

def edges : Edges F M where
  app i j := pack (M := M i) (N := M j) (first F i j) (second F i j)
    (r.gluePair i j).choose

private theorem evaluate (T : Test (double F i j)) (u : Spec T.pres.ring.obj ⟶ Y.obj)
    (v : Spec T.pres.ring.obj ⟶ (F.U i).obj) (w : Spec T.pres.ring.obj ⟶ (F.U j).obj)
    (h : T.into ≫ (first F i j).hom = v) (k : T.into ≫ (second F i j).hom = w)
    (p : v ≫ (F.f i).hom = u) (q : w ≫ (F.f j).hom = u) :
    readAt (first F i j) (second F i j) (r.gluePair i j).choose T h k =
      r.compare (U := ⟨T.pres,u⟩) ⟨i,v,p⟩ ⟨j,w,q⟩ := by
  subst v w u
  exact (r.gluePair i j).choose_spec T

theorem eval_edges (a b : Leg F U) : r.edges.eval a b = r.compare a b := by
  unfold Edges.eval edges
  dsimp only
  rw [unpack_pack]
  exact r.evaluate a.i b.i (a.pair b) U.into a.v b.v (a.fst b) (a.snd b) a.w b.w

theorem fits : r.Fits r.edges := by
  intro U a b
  rw [eval_edges]
  exact (r.iso a).hom_inv_id_assoc _

theorem triangle {C : Type*} [Category* C] {A B L Z : C}
    (a : A ≅ B) (b : A ≅ L) (c : A ≅ Z) (p : B ≅ L) (q : L ≅ Z) (s : B ≅ Z)
    (h : a.hom ≫ p.hom = b.hom) (k : b.hom ≫ q.hom = c.hom)
    (w : a.hom ≫ s.hom = c.hom) : p ≪≫ q = s := by
  apply Iso.ext
  apply cancelIso a
  rw [Iso.trans_hom,← Category.assoc,h,k,w]

@[expose] def datum : Datum F where
  obj := M
  iso := r.edges
  cocycle a b c := triangle (r.iso a) (r.iso b) (r.iso c)
    (r.edges.eval a b) (r.edges.eval b c) (r.edges.eval a c)
    (r.fits a b) (r.fits b c) (r.fits a c)

end Reading

end Masullo.Complete.Crystals.GlobalBasis
