module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Canonical
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_LocalMaps

/-! # Full faithfulness of ordinary restriction -/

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
variable {X Z : Cart (rings Y)} {D E : Datum F} (r : Reading F X D.obj)
    (t : Reading F Z E.obj)

private theorem isolate {C : Type*} [Category* C] {A B L P : C}
    (a : A ≅ L) (b : B ≅ P) (u : L ⟶ P) (v : A ⟶ B)
    (h : a.hom ≫ u = v ≫ b.hom) : v = a.hom ≫ u ≫ b.inv := by
  rw [← Category.assoc,h,Category.assoc,b.hom_inv_id,Category.comp_id]

theorem readMap (l : X ⟶ Z) (m : Datum.Arrow D E)
    (h : ∀ {U : Test Y} (a : Leg F U),
      (r.iso a).hom ≫ legMap m.app a = (row U).map l ≫ (t.iso a).hom)
    (a : Leg F U) :
    (row U).map l = localMap r t m a :=
  isolate (r.iso a) (t.iso a) _ _ (h a)

private theorem remove {C : Type*} [Category* C] {A B L P : C}
    (a : A ≅ L) (b : B ≅ P) (u v : L ⟶ P)
    (h : a.hom ≫ u ≫ b.inv = a.hom ≫ v ≫ b.inv) : u = v :=
  (cancel_mono b.inv).mp ((cancel_epi a.hom).mp h)

theorem maps_ext (m n : Datum.Arrow D E)
    (h : ∀ {U : Test Y} (a : Leg F U), localMap r t m a = localMap r t n a) :
    m = n :=
  Datum.Arrow.ext m n (legMap_ext m.app n.app fun a => remove (r.iso a) (t.iso a) _ _ (h a))

end Reading

variable (F : Geometric.Family Y) {M N : HatCrys Y}

section
variable {C : Type*} [Category* C] (G : (i : F.I) → C ⥤ HatCrys (F.U i)) (H : C ⥤ Cart (rings Y))
  (r : (c : C) → Reading F (H.obj c) (fun i => (G i).obj c))
  {M N : C}

private theorem local_compare
    (h : ∀ {c d : C} (m : c ⟶ d) {U : Test Y} (a : Leg F U),
      ((r c).iso a).hom ≫ legMap (M := fun i => (G i).obj c)
        (N := fun i => (G i).obj d) (fun i => (G i).map m) a =
        (row U).map (H.map m) ≫ ((r d).iso a).hom)
    (m : M ⟶ N) (a : Leg F U) :
    (row U).map (H.map m) =
      Reading.localMap (D := (assembleFunctor F G H r h).obj M) (E := (assembleFunctor F G H r h).obj N)
        (r M) (r N) ((assembleFunctor F G H r h).map m) a :=
  Reading.readMap (D := (assembleFunctor F G H r h).obj M) (E := (assembleFunctor F G H r h).obj N)
    (r M) (r N) (H.map m) ((assembleFunctor F G H r h).map m)
    (h m) a

private theorem assemble_maps [H.IsEquivalence]
    (h : ∀ {c d : C} (m : c ⟶ d) {U : Test Y} (a : Leg F U),
      ((r c).iso a).hom ≫ legMap (M := fun i => (G i).obj c)
        (N := fun i => (G i).obj d) (fun i => (G i).map m) a =
        (row U).map (H.map m) ≫ ((r d).iso a).hom)
    (n : (assembleFunctor F G H r h).obj M ⟶ (assembleFunctor F G H r h).obj N) :
    ∃! m : M ⟶ N, (assembleFunctor F G H r h).map m = n := by
  let D := (assembleFunctor F G H r h).obj M
  let E := (assembleFunctor F G H r h).obj N
  let s : Reading F (H.obj M) D.obj := r M
  let t : Reading F (H.obj N) E.obj := r N
  obtain ⟨l,hl,ul⟩ := Reading.extendMap (D := D) (E := E) s t n
    (r M).fits (r N).fits
  obtain ⟨m,hm⟩ := H.map_surjective l
  subst l
  refine ⟨m,Reading.maps_ext (D := D) (E := E) s t _ n (fun a =>
    (local_compare F G H r h m a).symm.trans (hl a)),?_⟩
  intro k hk
  apply H.map_injective
  apply ul
  intro U a
  exact (local_compare F G H r h k a).trans (congrArg
    (fun u => Reading.localMap (D := D) (E := E) s t u a) hk)

end

theorem descent_maps (n : (comparison F).obj M ⟶ (comparison F).obj N) :
    ∃! m : M ⟶ N, (comparison F).map m = n :=
  assemble_maps F (fun i => GlobalPull.pullHat (F.f i)) (allTests Y)
    (canonical F) (fun {_ _} m {_} a => canonical_map F m a) n

theorem comparison_full : (comparison F).Full :=
  ⟨fun n => (descent_maps F n).exists⟩

theorem comparison_faithful : (comparison F).Faithful where
  map_injective {_ _} {_ n} h := (descent_maps F ((comparison F).map n)).unique h rfl

theorem fullyFaithful : Nonempty (comparison F).FullyFaithful := by
  have := comparison_full F
  have := comparison_faithful F
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

end Masullo.Complete.Crystals.GlobalBasis
