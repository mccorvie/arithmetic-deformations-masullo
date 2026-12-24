module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Category
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_LiftMaps

/-! # Full faithfulness on the covering sieve -/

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
  (t : Reading F Z E.obj) (m : Datum.Arrow D E)

private theorem independent {C : Type*} [Category* C] {A B L L' P Q : C}
    (a : A ≅ L) (b : A ≅ L') (c : B ≅ P) (d : B ≅ Q)
    (u : L ⟶ P) (v : L' ⟶ Q) (p : L ⟶ L') (q : P ⟶ Q)
    (h : a.hom ≫ p = b.hom) (k : c.hom ≫ q = d.hom) (w : p ≫ v = u ≫ q) :
    a.hom ≫ u ≫ c.inv = b.hom ≫ v ≫ d.inv := by
  have e : q ≫ d.inv = c.inv := by
    apply (cancel_epi c.hom).mp
    rw [← Category.assoc,k,d.hom_inv_id,c.hom_inv_id]
  rw [← h,Category.assoc,← Category.assoc p,w,Category.assoc,e]

@[expose] def localMap (a : Leg F U) : (row U).obj X ⟶ (row U).obj Z :=
  (r.iso a).hom ≫ legMap m.app a ≫ (t.iso a).inv

theorem localMap_eq (hr : r.Fits D.iso) (ht : t.Fits E.iso) (a b : Leg F U) :
    localMap r t m a = localMap r t m b :=
  independent (r.iso a) (r.iso b) (t.iso a) (t.iso b) _ _ _ _ (hr a b) (ht a b) (m.comm a b)

theorem localMap_law (a : Leg F U) (f : U ⟶ V) :
    Move.Square (transition X f) (transition Z f) (localMap r t m a) (localMap r t m (a.res f)) :=
  chain (r.law a f) (chain (Rows.natural ((allTests _).map (m.app a.i)) (a.arrow f))
    (reverseSquare (t.law a f)))

theorem extendMap (hr : r.Fits D.iso) (ht : t.Fits E.iso) :
    ∃! l : X ⟶ Z, ∀ {U : Test Y} (a : Leg F U), (row U).map l = localMap r t m a := by
  let k : ∀ T, D.sieve.good T → ((row T).obj X ⟶ (row T).obj Z) :=
    fun _ h => localMap r t m (Classical.choice h)
  have law {U V} (f : U ⟶ V) (u : D.sieve.good U) (v : D.sieve.good V) :
      Move.Square (transition X f) (transition Z f) (k U u) (k V v) := by
    let a : Leg F U := Classical.choice u
    have e : localMap r t m (a.res f) = k V v :=
      localMap_eq r t m hr ht (a.res f) (Classical.choice v)
    exact fun s x => (congrArg (fun z => z.hom.app s ((transition X f).app s x))
      e.symm).trans (localMap_law r t m a f s x)
  obtain ⟨l,hl,ul⟩ := D.sieve.liftRows k law
  exact ⟨l,fun {U} a => (hl U ⟨a⟩).trans
    (localMap_eq r t m hr ht (Classical.choice ⟨a⟩) a),
    fun n hn => ul n fun _ h => hn (Classical.choice h)⟩

end Reading

end Masullo.Complete.Crystals.GlobalBasis
