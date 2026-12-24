module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Category
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Edges

/-! # The ordinary Čech comparison functor -/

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
variable {Z : SmSch} (p : Z ⟶ Y) {X : Cart (rings Y)} {B : Cart (rings Z)}
  (e : B ≅ (TestPull.pull p).obj X)

@[expose] def readMember (T : Test Z) (u : Spec T.pres.ring.obj ⟶ Y.obj)
    (h : T.into ≫ p.hom = u) :
    atMap X (P := T.pres) u ≅
      (row T).obj B := by
  subst u
  exact (row T).mapIso e.symm

theorem readMember_nat {T T' : Test Z} (f : T ⟶ T')
    (u : Spec T.pres.ring.obj ⟶ Y.obj) (v : Spec T'.pres.ring.obj ⟶ Y.obj)
    (h : T.into ≫ p.hom = u) (k : T'.into ≫ p.hom = v) (w : Spec.map f.val.base.hom ≫ u = v) :
    Move.Square (transition X (U := ⟨T.pres,u⟩) (V := ⟨T'.pres,v⟩) ⟨f.val,w⟩)
      (transition B f)
      (readMember p e T u h).hom (readMember p e T' v k).hom := by
  subst u v
  exact Rows.natural e.inv f

theorem readMember_map {X' : Cart (rings Y)} {B' : Cart (rings Z)}
    (e' : B' ≅ (TestPull.pull p).obj X') (m : X ⟶ X') (n : B ⟶ B')
    (w : n ≫ e'.hom = e.hom ≫ (TestPull.pull p).map m)
    (T : Test Z) (u : Spec T.pres.ring.obj ⟶ Y.obj) (h : T.into ≫ p.hom = u) :
    (readMember p e T u h).hom ≫ (row T).map n =
      (row (Y := Y) ⟨T.pres,u⟩).map m ≫ (readMember p e' T u h).hom := by
  subst u
  have he : e.inv ≫ n = (TestPull.pull p).map m ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc,w,e.inv_hom_id_assoc,Category.assoc,e'.inv_hom_id,Category.comp_id]
  have k := congrArg ((row T).map) he
  rw [Functor.map_comp,Functor.map_comp] at k
  exact k

end

section
variable {X Z : Cart (rings Y)} {M N : ∀ i, HatCrys (F.U i)}
  (e : ∀ i, (allTests _).obj (M i) ≅ (TestPull.pull (F.f i)).obj X)
  (k : ∀ i, (allTests _).obj (N i) ≅ (TestPull.pull (F.f i)).obj Z)

@[expose] def byMember : Reading F X M where
  iso {U} a := readMember (F.f a.i) (e a.i) a.test U.into a.w
  law {U V} a f :=
    readMember_nat (F.f a.i) (e a.i) (a.arrow f) U.into V.into a.w (a.res f).w f.over

theorem byMember_map (m : X ⟶ Z) (n : ∀ i, M i ⟶ N i)
    (w : ∀ i, (allTests _).map (n i) ≫ (k i).hom = (e i).hom ≫ (TestPull.pull (F.f i)).map m)
    (a : Leg F U) :
    ((byMember e).iso a).hom ≫ legMap n a =
      (row U).map m ≫ ((byMember k).iso a).hom :=
  readMember_map (F.f a.i) (e a.i) (k a.i) m ((allTests _).map (n a.i))
    (w a.i) a.test U.into a.w

end

private theorem commutes {C : Type*} [Category* C] {A B L L' P Q : C}
    (a : A ≅ L) (b : A ≅ L') (c : B ≅ P) (d : B ≅ Q)
    (u : L ⟶ P) (v : L' ⟶ Q) (p : L ⟶ L') (q : P ⟶ Q) (l : A ⟶ B)
    (h : a.hom ≫ p = b.hom) (k : c.hom ≫ q = d.hom)
    (i : a.hom ≫ u = l ≫ c.hom) (j : b.hom ≫ v = l ≫ d.hom) :
    p ≫ v = u ≫ q := by
  apply cancelIso a
  rw [← Category.assoc,h,j,← Category.assoc,i,Category.assoc,k]

theorem respects {X Z : Cart (rings Y)} {D E : Datum F} (r : Reading F X D.obj)
    (t : Reading F Z E.obj) (hr : r.Fits D.iso) (ht : t.Fits E.iso)
    (l : X ⟶ Z) (m : ∀ i, D.obj i ⟶ E.obj i)
    (hm : ∀ {U : Test Y} (a : Leg F U),
      (r.iso a).hom ≫ legMap m a = (row U).map l ≫ (t.iso a).hom)
    (a b : Leg F U) :
    (D.iso.eval a b).hom ≫ legMap m b = legMap m a ≫ (E.iso.eval a b).hom :=
  commutes (r.iso a) (r.iso b) (t.iso a) (t.iso b) _ _ _ _ _
    (hr a b) (ht a b) (hm a) (hm b)

variable (F : Geometric.Family Y)

@[expose] def locals (M : HatCrys Y) (i : F.I) := (GlobalPull.pullHat (F.f i)).obj M

@[expose] def canonical (M : HatCrys Y) : Reading F ((allTests Y).obj M) (locals F M) :=
  byMember (F := F) (M := locals F M) (fun i => onMember (F.f i) M)

variable {M N : HatCrys Y}

@[expose] def maps (m : M ⟶ N) (i : F.I) : locals F M i ⟶ locals F N i :=
  (GlobalPull.pullHat (F.f i)).map m

theorem canonical_map (m : M ⟶ N) (a : Leg F U) :
    ((canonical F M).iso a).hom ≫ legMap (maps F m) a =
      (row U).map ((allTests _).map m) ≫ ((canonical F N).iso a).hom :=
  byMember_map (F := F) (M := locals F M) (N := locals F N)
    (fun i => onMember (F.f i) M) (fun i => onMember (F.f i) N)
    ((allTests _).map m) (maps F m) (fun i => member_natural (F.f i) m) a

section
variable {C : Type*} [Category* C] (G : (i : F.I) → C ⥤ HatCrys (F.U i)) (H : C ⥤ Cart (rings Y))
  (r : (c : C) → Reading F (H.obj c) (fun i => (G i).obj c))

@[expose] def assembleFunctor
    (h : ∀ {c d : C} (m : c ⟶ d) {U : Test Y} (a : Leg F U),
      ((r c).iso a).hom ≫ legMap (M := fun i => (G i).obj c)
        (N := fun i => (G i).obj d) (fun i => (G i).map m) a =
        (row U).map (H.map m) ≫ ((r d).iso a).hom) : C ⥤ Datum F where
  obj c := (r c).datum
  map {c d} m := (⟨fun i => (G i).map m, respects (D := (r c).datum) (E := (r d).datum)
    (r c) (r d) (r c).fits (r d).fits (H.map m) (fun i => (G i).map m)
    (h m)⟩ : Datum.Arrow (r c).datum (r d).datum)
  map_id c := Datum.Arrow.ext _ _ (funext fun i => (G i).map_id c)
  map_comp m n := Datum.Arrow.ext _ _ (funext fun i => (G i).map_comp m n)

end

/-- The ordinary restriction functor to geometric descent data. Its
overlap identifications compare the two pullbacks on every test via
the common value on the base. -/
@[expose] def comparison : HatCrys Y ⥤ Datum F :=
  assembleFunctor F (fun i => GlobalPull.pullHat (F.f i)) (allTests Y)
    (canonical F) (fun {_ _} m {_} a => canonical_map F m a)

end Masullo.Complete.Crystals.GlobalBasis
