module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Sieve

/-! # Geometric restriction of the overlap isomorphisms -/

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

variable {Z : SmSch} {p : Z ⟶ Y} {M : ∀ i, HatCrys (F.U i)}

/-- A morphism to a cover member above a fixed scheme morphism. -/
structure OverMember (F : Geometric.Family Y) (p : Z ⟶ Y) where
  i : F.I
  v : Z ⟶ F.U i
  w : v.hom ≫ (F.f i).hom = p.hom

@[expose] def OverMember.leg (a : OverMember F p) (T : Test Z) : Leg F ((post p).obj T) :=
  ⟨a.i,T.into ≫ a.v.hom,(Category.assoc _ _ _).trans (congrArg (T.into ≫ ·) a.w)⟩

namespace Edges
variable (e : Edges F M)

theorem nat' (a b : Leg F U) (f : U ⟶ V)
    (v : Spec V.pres.ring.obj ⟶ (F.U a.i).obj) (hv : v ≫ (F.f a.i).hom = V.into)
    (w : Spec V.pres.ring.obj ⟶ (F.U b.i).obj) (hw : w ≫ (F.f b.i).hom = V.into)
    (u : Spec.map f.val.base.hom ≫ a.v = v) (l : Spec.map f.val.base.hom ≫ b.v = w) :
    Move.Square
      (transition ((allTests _).obj (M a.i)) (U := a.test) (V := ⟨V.pres,v⟩) ⟨f.val,u⟩)
      (transition ((allTests _).obj (M b.i)) (U := b.test) (V := ⟨V.pres,w⟩) ⟨f.val,l⟩)
      (e.eval a b).hom (e.eval ⟨a.i,v,hv⟩ ⟨b.i,w,hw⟩).hom := by
  subst v w
  exact e.natural a b f

variable (a b c : OverMember F p)

private theorem join :
    ∃ h : (TestPull.pull a.v).obj ((allTests _).obj (M a.i)) ≅
        (TestPull.pull b.v).obj ((allTests _).obj (M b.i)),
      ∀ T, readPair a.v b.v h T = e.eval (a.leg T) (b.leg T) := by
  apply joinIso (X := (TestPull.pull a.v).obj ((allTests _).obj (M a.i)))
    (Z := (TestPull.pull b.v).obj ((allTests _).obj (M b.i)))
    (fun T => e.eval (a.leg T) (b.leg T))
  intro T T' f
  exact e.nat' (a.leg T) (b.leg T) ((post p).map f)
    (a.leg T').v (a.leg T').w (b.leg T').v (b.leg T').w
    ((post a.v).map f).over ((post b.v).map f).over

/-- Ordinary pullback of the overlap arrow to a scheme over the double
overlap. Computing on affine tests incorporates the two isomorphisms
for composition of pullbacks. -/
def restrictTo :
    (GlobalPull.pullHat a.v).obj (M a.i) ≅ (GlobalPull.pullHat b.v).obj (M b.i) :=
  pack (M := M a.i) (N := M b.i) a.v b.v (e.join a b).choose

private theorem unpack_restrict :
    unpack a.v b.v (e.restrictTo a b) = (e.join a b).choose :=
  unpack_pack (M := M a.i) (N := M b.i) (p := a.v) (q := b.v) _

theorem read_restrict (T : Test Z) :
    readPair a.v b.v (unpack a.v b.v (e.restrictTo a b)) T = e.eval (a.leg T) (b.leg T) := by
  rw [unpack_restrict]
  exact (e.join a b).choose_spec T

end Edges

section
variable {A B C : SmSch} (u : Z ⟶ A) (v : Z ⟶ B) (w : Z ⟶ C)
  {L : HatCrys A} {N : HatCrys B} {P : HatCrys C}

theorem unpack_trans (f : (GlobalPull.pullHat u).obj L ≅ (GlobalPull.pullHat v).obj N)
    (g : (GlobalPull.pullHat v).obj N ≅ (GlobalPull.pullHat w).obj P) :
    unpack u w (f ≪≫ g) = unpack u v f ≪≫ unpack v w g := by
  apply Iso.ext
  simp only [unpack,Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,Iso.symm_hom,
    Category.assoc,Iso.hom_inv_id_assoc]

theorem unpack_inj (f g : (GlobalPull.pullHat u).obj L ≅ (GlobalPull.pullHat v).obj N)
    (h : unpack u v f = unpack u v g) : f = g := by
  apply Iso.ext
  apply (allTests Z).map_injective
  have t := congrArg Iso.hom h
  simp only [unpack,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,cancel_epi,cancel_mono] at t
  exact t

end

theorem Edges.triangle_iff (e : Edges F M) (a b c : OverMember F p) :
    e.restrictTo a b ≪≫ e.restrictTo b c = e.restrictTo a c ↔
      ∀ T, e.eval (a.leg T) (b.leg T) ≪≫ e.eval (b.leg T) (c.leg T) =
        e.eval (a.leg T) (c.leg T) := by
  have eq (T) :
      readPair a.v c.v (unpack a.v c.v (e.restrictTo a b ≪≫ e.restrictTo b c)) T =
        e.eval (a.leg T) (b.leg T) ≪≫ e.eval (b.leg T) (c.leg T) := by
    rw [unpack_trans a.v b.v c.v,← e.read_restrict a b T,← e.read_restrict b c T]
    exact (row T).mapIso_trans _ _
  constructor
  · intro h T
    rw [← eq,h,e.read_restrict]
  · intro h
    apply unpack_inj a.v c.v
    apply Iso.ext
    apply rows_ext
    intro T
    exact congrArg Iso.hom ((eq T).trans ((h T).trans (e.read_restrict a c T).symm))

end Masullo.Complete.Crystals.GlobalBasis
