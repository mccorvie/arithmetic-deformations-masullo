module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Data

/-! # Restriction of ordinary data to the covering sieve -/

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

namespace Datum
variable (D : Datum F)

theorem cocycle_app (a b c : Leg F U) (s x) :
    (D.iso.eval b c).hom.hom.app s ((D.iso.eval a b).hom.hom.app s x) =
      (D.iso.eval a c).hom.hom.app s x :=
  congrArg (fun e => e.hom.hom.app s x) (D.cocycle a b c)

theorem diagonal (a : Leg F U) : (D.iso.eval a a).hom = 𝟙 _ := by
  apply (cancel_epi (D.iso.eval a a).hom).mp
  exact (congrArg Iso.hom (D.cocycle a a a)).trans (Category.comp_id _).symm

/-- Extend to a smaller test and change the chosen member on that test. -/
@[expose] def along (a : Leg F U) (f : U ⟶ V) (b : Leg F V) :
    Move (applyTest f) (a.value D.obj) (b.value D.obj) :=
  (a.move D.obj f).post (D.iso.eval (a.res f) b)

theorem along_change (a b : Leg F U) (f : U ⟶ V) (c : Leg F V) (s x) :
    (D.along b f c).app s ((D.iso.eval a b).hom.hom.app s x) = (D.along a f c).app s x :=
  (congrArg ((D.iso.eval (b.res f) c).hom.hom.app s)
    (D.iso.natural a b f s x).symm).trans (D.cocycle_app _ _ _ s _)

theorem change_along (a : Leg F U) (f : U ⟶ V) (b c : Leg F V) (s x) :
    (D.iso.eval b c).hom.hom.app s ((D.along a f b).app s x) = (D.along a f c).app s x :=
  D.cocycle_app _ _ _ s _

private theorem along_eq (a : Leg F U) (f : U ⟶ V) (b : Leg F V)
    (v : Spec V.pres.ring.obj ⟶ (F.U a.i).obj) (hv : v ≫ (F.f a.i).hom = V.into)
    (w : Spec.map f.val.base.hom ≫ a.v = v) (s x) :
    (D.iso.eval ⟨a.i,v,hv⟩ b).hom.hom.app s
      ((transition ((allTests _).obj (D.obj a.i)) (U := a.test)
        (V := ⟨V.pres,v⟩) ⟨f.val,w⟩).app s x) = (D.along a f b).app s x := by
  subst v
  rfl

theorem along_comp (a : Leg F U) (f : U ⟶ V) (b : Leg F V) (g : V ⟶ W)
    (c : Leg F W) (s x) :
    (D.along b g c).app s ((D.along a f b).app s x) =
      (D.along a (f ≫ g) c).app s x := by
  refine (D.along_change (a.res f) b g c s ((a.move D.obj f).app s x)).trans ?_
  let d := (a.res f).res g
  exact (congrArg ((D.iso.eval d c).hom.hom.app s)
    (transition_comp ((allTests _).obj (D.obj a.i)) (a.arrow f) ((a.res f).arrow g) s x).symm).trans
      (D.along_eq a (f ≫ g) c d.v d.w (a.arrow f ≫ (a.res f).arrow g).over s x)

/-- The system given on tests admitting a lift to a cover member. -/
@[expose] def sieve : Partial Y where
  good U := Nonempty (Leg F U)
  post f h := ⟨h.some.res f⟩
  cover := Leg.enough F
  obj _ h := h.some.value D.obj
  map f h k := D.along h.some f k.some
  comp {_ _ _} f g {u} e h k l s x := by
    subst u
    exact D.along_comp h.some f k.some g l.some s x

end Datum

/-- Identifications on all tests lifting to members, natural under test arrows. -/
structure Reading (F : Geometric.Family Y) (X : Cart (rings Y))
    (M : ∀ i, HatCrys (F.U i)) where
  iso {U : Test Y} (a : Leg F U) : (row U).obj X ≅ a.value M
  law {U V : Test Y} (a : Leg F U) (f : U ⟶ V) :
    Move.Square (transition X f) (a.move M f) (iso a).hom (iso (a.res f)).hom

namespace Reading
variable {X Z : Cart (rings Y)} {M : ∀ i, HatCrys (F.U i)} (r : Reading F X M)

def pre (e : Z ≅ X) : Reading F Z M where
  iso {U} a := (row U).mapIso e ≪≫ r.iso a
  law a f := chain (Rows.natural e.hom f) (r.law a f)

theorem law' (a : Leg F U) (f : U ⟶ V)
    (v : Spec V.pres.ring.obj ⟶ (F.U a.i).obj) (hv : v ≫ (F.f a.i).hom = V.into)
    (w : Spec.map f.val.base.hom ≫ a.v = v) :
    Move.Square (transition X f) (transition ((allTests _).obj (M a.i)) (U := a.test)
      (V := ⟨V.pres,v⟩) ⟨f.val,w⟩) (r.iso a).hom (r.iso ⟨a.i,v,hv⟩).hom := by
  subst v
  exact r.law a f

@[expose] def Fits (e : Edges F M) : Prop :=
  ∀ {U : Test Y} (a b : Leg F U), (r.iso a).hom ≫ (e.eval a b).hom = (r.iso b).hom

theorem pre_fits {e : Edges F M} (h : r.Fits e) (u : Z ≅ X) : (r.pre u).Fits e := by
  intro U a b
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h a b))

end Reading

namespace Datum
variable (D : Datum F) (P : (U : Test Y) → D.sieve.Solution U)

@[expose] def read (a : Leg F U) :
    (row U).obj (Partial.assemble P) ≅ a.value D.obj :=
  Partial.recover P (U := U) ⟨a⟩ ≪≫ D.iso.eval (Classical.choice ⟨a⟩) a

theorem read_law (a : Leg F U) (f : U ⟶ V) :
    Move.Square (transition (Partial.assemble P) f) (a.move D.obj f)
      (D.read P a).hom (D.read P (a.res f)).hom := by
  let h : Nonempty (Leg F U) := ⟨a⟩
  let k : Nonempty (Leg F V) := ⟨a.res f⟩
  refine chain (Partial.recover_nat P f h k) ?_
  intro s x
  refine (D.change_along h.some f k.some (a.res f) s x).trans ?_
  refine (D.along_change h.some a f (a.res f) s x).symm.trans ?_
  exact congrArg (fun t => t.hom.app s ((a.move D.obj f).app s
    ((D.iso.eval h.some a).hom.hom.app s x))) (D.diagonal (a.res f))

def reading : Reading F (Partial.assemble P) D.obj where
  iso := D.read P
  law := D.read_law P

theorem reading_fits : (D.reading P).Fits D.iso := by
  intro U a b
  let h : Nonempty (Leg F U) := ⟨a⟩
  exact (Category.assoc _ _ _).trans (congrArg
    ((Partial.recover P (U := U) h).hom ≫ ·) (congrArg Iso.hom (D.cocycle h.some a b)))

end Datum

end Masullo.Complete.Crystals.GlobalBasis
