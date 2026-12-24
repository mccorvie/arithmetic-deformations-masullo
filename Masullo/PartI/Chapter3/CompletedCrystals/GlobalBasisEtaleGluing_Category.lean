module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Sieve

/-! # Morphisms of ordinary geometric descent data -/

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

variable {M N L : ∀ i, HatCrys (F.U i)}

@[expose] def legMap (m : ∀ i, M i ⟶ N i) (a : Leg F U) : a.value M ⟶ a.value N :=
  (row a.test).map ((allTests _).map (m a.i))

theorem legMap_id (a : Leg F U) :
    legMap (M := M) (N := M) (fun i => 𝟙 (M i)) a = 𝟙 _ := by
  simp only [legMap,CategoryTheory.Functor.map_id]
  rfl

theorem legMap_comp (m : ∀ i, M i ⟶ N i) (n : ∀ i, N i ⟶ L i) (a : Leg F U) :
    legMap (M := M) (N := L) (fun i => m i ≫ n i) a = legMap m a ≫ legMap n a := by
  simp only [legMap,Functor.map_comp]
  rfl

theorem legMap_ext (m n : ∀ i, M i ⟶ N i)
    (h : ∀ {U : Test Y} (a : Leg F U), legMap m a = legMap n a) : m = n := by
  funext i
  apply (allTests (F.U i)).map_injective
  apply rows_ext
  intro T
  exact h (U := (post (F.f i)).obj T) ⟨i,T.into,rfl⟩

namespace Datum

/-- A family of arrows commuting with the overlap isomorphisms,
checked on every affine test of each double overlap. -/
structure Arrow (D E : Datum F) where
  app : ∀ i, D.obj i ⟶ E.obj i
  comm {U : Test Y} (a b : Leg F U) :
    (D.iso.eval a b).hom ≫ legMap app b = legMap app a ≫ (E.iso.eval a b).hom

variable {D E H : Datum F}

theorem Arrow.ext (m n : Arrow D E) (h : m.app = n.app) : m = n := by
  cases m
  cases n
  congr

@[expose] def Arrow.id (D : Datum F) : Arrow D D where
  app i := 𝟙 _
  comm a b := by rw [legMap_id,legMap_id,Category.id_comp,Category.comp_id]

@[expose] def Arrow.comp (m : Arrow D E) (n : Arrow E H) : Arrow D H where
  app i := m.app i ≫ n.app i
  comm a b := by
    rw [legMap_comp,legMap_comp,← Category.assoc,m.comm,Category.assoc,n.comm,Category.assoc]

instance instDatumCategory : Category (Datum F) where
  Hom := Arrow
  id := Arrow.id
  comp := Arrow.comp
  id_comp m := Arrow.ext _ _ (funext fun i => Category.id_comp (m.app i))
  comp_id m := Arrow.ext _ _ (funext fun i => Category.comp_id (m.app i))
  assoc m n l := Arrow.ext _ _ (funext fun i => Category.assoc (m.app i) (n.app i) (l.app i))

@[expose] def member (F : Geometric.Family Y) (i : F.I) : Datum F ⥤ HatCrys (F.U i) where
  obj D := D.obj i
  map {_ _} (m : Arrow _ _) := m.app i
  map_id _ := rfl
  map_comp _ _ := rfl

end Datum

end Masullo.Complete.Crystals.GlobalBasis
