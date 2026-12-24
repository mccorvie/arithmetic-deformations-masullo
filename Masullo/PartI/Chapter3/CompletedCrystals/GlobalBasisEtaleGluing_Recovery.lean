module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Canonical

/-! # Recovery on each original cover member -/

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

namespace Reading
variable {X : Cart (rings Y)} {D E : Datum F}
  (r : Reading F X D.obj) (t : Reading F X E.obj)

@[expose] def liftTest (i : F.I) (T : Test (F.U i)) : Leg F ((post (F.f i)).obj T) :=
  ⟨i,T.into,rfl⟩

private theorem matchMember (i : F.I) :
    ∃ e : (allTests _).obj (D.obj i) ≅ (allTests _).obj (E.obj i),
      ∀ T, (row T).mapIso e =
        (r.iso (liftTest (F := F) i T)).symm ≪≫ t.iso (liftTest (F := F) i T) := by
  apply joinIso
  intro T T' f
  let a := liftTest (F := F) i T
  let b := liftTest (F := F) i T'
  let g := (post (F.f i)).map f
  exact chain (reverseSquare (r.law' a g b.v b.w f.over)) (t.law' a g b.v b.w f.over)

def memberIso (i : F.I) : D.obj i ≅ E.obj i :=
  (allTests (F.U i)).preimageIso (matchMember (D := D) (E := E) r t i).choose

theorem member_eq (a : Leg F U) :
    legMap (fun i => (memberIso (D := D) (E := E) r t i).hom) a =
      (r.iso a).inv ≫ (t.iso a).hom := by
  obtain ⟨P,u⟩ := U
  obtain ⟨i,v,h⟩ := a
  change Spec P.ring.obj ⟶ (F.U i).obj at v
  change v ≫ (F.f i).hom = u at h
  subst u
  let T : Test (F.U i) := ⟨P,v⟩
  have k := congrArg Iso.hom ((matchMember (D := D) (E := E) r t i).choose_spec T)
  exact (congrArg ((row T).map) ((allTests (F.U i)).map_preimage
    (matchMember (D := D) (E := E) r t i).choose.hom)).trans k

private theorem relate (hr : r.Fits D.iso) (ht : t.Fits E.iso) :
    ∃ m : Datum.Arrow D E, ∀ i, m.app i = (memberIso (D := D) (E := E) r t i).hom := by
  let m := fun i => (memberIso (D := D) (E := E) r t i).hom
  refine ⟨⟨m,respects r t hr ht (𝟙 X) m ?_⟩,fun _ => rfl⟩
  intro U a
  rw [CategoryTheory.Functor.map_id]
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact (congrArg ((r.iso a).hom ≫ ·) (member_eq (D := D) (E := E) r t a)).trans
    ((r.iso a).hom_inv_id_assoc _)

private theorem invert (m : Datum.Arrow D E) (e : ∀ i, D.obj i ≅ E.obj i)
    (h : ∀ i, m.app i = (e i).hom) : Nonempty (D ≅ E) := by
  let n := fun i => (e i).inv
  have hn : (fun i => m.app i ≫ n i) = (fun i => 𝟙 (D.obj i)) :=
    funext fun i => (congrArg (· ≫ n i) (h i)).trans (e i).hom_inv_id
  have kn : (fun i => n i ≫ m.app i) = (fun i => 𝟙 (E.obj i)) :=
    funext fun i => (congrArg (n i ≫ ·) (h i)).trans (e i).inv_hom_id
  refine ⟨⟨m, (⟨n,?_⟩ : Datum.Arrow E D), Datum.Arrow.ext _ _ hn, Datum.Arrow.ext _ _ kn⟩⟩
  intro U a b
  have w := congrArg (fun l => legMap (M := D.obj) (N := D.obj) l b) hn
  have k := congrArg (fun l => legMap (M := E.obj) (N := E.obj) l a) kn
  rw [legMap_comp,legMap_id] at w k
  calc
    _ = (legMap n a ≫ legMap m.app a) ≫ (E.iso.eval a b).hom ≫ legMap n b := by
      rw [k,Category.id_comp]
    _ = _ := by rw [Category.assoc,← Category.assoc (legMap m.app a),← m.comm,
        Category.assoc,w,Category.comp_id]

theorem related (hr : r.Fits D.iso) (ht : t.Fits E.iso) : Nonempty (D ≅ E) := by
  obtain ⟨m,hm⟩ := relate r t hr ht
  exact invert m (memberIso (D := D) (E := E) r t) hm

end Reading

section
variable {C : Type*} [Category* C] (G : (i : F.I) → C ⥤ HatCrys (F.U i)) (H : C ⥤ Cart (rings Y))
  (r : (c : C) → Reading F (H.obj c) (fun i => (G i).obj c))

private theorem assemble_recovers
    (h : ∀ {c d : C} (m : c ⟶ d) {U : Test Y} (a : Leg F U),
      ((r c).iso a).hom ≫ legMap (M := fun i => (G i).obj c)
        (N := fun i => (G i).obj d) (fun i => (G i).map m) a =
        (row U).map (H.map m) ≫ ((r d).iso a).hom)
    (c : C) (D : Datum F) (t : Reading F (H.obj c) D.obj)
    (ht : t.Fits D.iso) : Nonempty ((assembleFunctor F G H r h).obj c ≅ D) :=
  Reading.related (D := (r c).datum) (E := D) (r c) t (r c).fits ht

end

/-- Recover the datum on the original cover, including all its overlaps. -/
theorem effective (D : Datum F) :
    ∃ M : HatCrys Y, Nonempty ((comparison F).obj M ≅ D) := by
  let P := fun U => (D.sieve.effective U).some
  let X := Partial.assemble P
  let M := (onCharts Y).obj X
  let e : (allTests Y).obj M ≅ X := (unit Y).app X
  exact ⟨M,assemble_recovers (F := F) (fun i => GlobalPull.pullHat (F.f i)) (allTests Y)
    (canonical F) (fun {_ _} m {_} a => canonical_map F m a) M D
    ((D.reading P).pre e) ((D.reading P).pre_fits (D.reading_fits P) e)⟩

end Masullo.Complete.Crystals.GlobalBasis
