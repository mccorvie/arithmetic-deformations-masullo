module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Flat

/-! # Descent of the whole diagram of finite quotients

Use a coaction for the two pullbacks of a module over a faithfully
flat algebra. On generators the cocycle is the coassociativity equation.
Keep *all* simplex and precision maps on the objects and on morphisms.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite Masullo.ADII.Site.Lifting ListDescent
open Masullo.ADII.Site (finiteCartesian)
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

open EtaleDescent

section
variable {K : Type} [SmallCategory K] {A B : Kᵒᵖ ⥤ CommRingCat.{0}}

/-- Descent data for a morphism of scalar diagrams. For a finite cover
the algebra in each degree is the product of the covering algebras.
Maps must carry compatible sections to compatible sections. -/
structure EtaleData (f : A ⟶ B) where
  obj : Cart B
  datum : Compatible f obj

namespace EtaleData
variable {f : A ⟶ B}

instance instCategoryEtaleData : Category (EtaleData f) where
  Hom M N := {r : M.obj ⟶ N.obj // ∀ i x, (M.datum.coact i).Fixed x →
    (N.datum.coact i).Fixed (r.hom.app i x)}
  id M := ⟨𝟙 M.obj, fun _ _ h => h⟩
  comp r s := ⟨r.val ≫ s.val, fun i x h => s.property i _ (r.property i x h)⟩
  id_comp r := Subtype.ext (Category.id_comp r.val)
  comp_id r := Subtype.ext (Category.comp_id r.val)
  assoc r s t := Subtype.ext (Category.assoc r.val s.val t.val)

/-- Forget the coactions and keep the cartesian system on the covering. -/
@[expose] def forgetData (f : A ⟶ B) : EtaleData f ⥤ Cart B where
  obj M := M.obj
  map r := r.val
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem canonicalData {X : Cart A} {Y : Cart B} (a : Move f X Y)
    (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    ∃ d : Compatible f Y, (∀ i, Function.Injective (a.app i)) ∧
      ∀ i x, (∃ y, a.app i y = x) ↔ (d.coact i).Fixed x := by
  choose c hi hr using fun i => canonical (h i) (Y.property.2 i) (a.base i)
  refine ⟨⟨c, ?_⟩, hi, hr⟩
  intro i j g x hx
  obtain ⟨z, rfl⟩ := (hr i x).mpr hx
  exact (hr j _).mp ⟨_, (a.nat g z).symm⟩

variable (P : Extension f)

/-- Canonical coactions on an extension of a cartesian system. -/
def induced (h : ∀ i, (f.app i).hom.FaithfullyFlat) (X : Cart A) : EtaleData f :=
  ⟨P.push.obj X, (canonicalData (Move.unit P X) h).choose⟩

def realizesInduced (h : ∀ i, (f.app i).hom.FaithfullyFlat) (X : Cart A) :
    Realizes (induced P h X).datum X :=
  ⟨Move.unit P X, (canonicalData (Move.unit P X) h).choose_spec.1,
    (canonicalData (Move.unit P X) h).choose_spec.2⟩

private theorem respects {X X' : Cart A} {Y Y' : EtaleData f}
    (a : Realizes Y.datum X) (b : Realizes Y'.datum X')
    {l : X ⟶ X'} {r : Y.obj ⟶ Y'.obj} (h : Move.Square a.move b.move l r) :
    ∀ i x, (Y.datum.coact i).Fixed x → (Y'.datum.coact i).Fixed (r.hom.app i x) := by
  intro i x hx
  obtain ⟨z, rfl⟩ := (a.range i x).mpr hx
  exact (b.range i _).mp ⟨_, (h i z).symm⟩

/-- Scalar extension with its comparison on double and triple overlaps. -/
def compare (h : ∀ i, (f.app i).hom.FaithfullyFlat) : Cart A ⥤ EtaleData f where
  obj X := induced P h X
  map {X X'} l := ⟨P.push.map l, respects (realizesInduced P h X)
    (realizesInduced P h X') (l := l) (P.on_maps l)⟩
  map_id X := Subtype.ext (P.push.map_id X)
  map_comp l k := Subtype.ext (P.push.map_comp l k)

theorem compare_forget (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    compare P h ⋙ forgetData f = P.push := by rfl

private theorem uniqueness {X : Cart A} {Y Z : EtaleData f}
    (a : Realizes Y.datum X) (b : Realizes Z.datum X) : Nonempty (Y ≅ Z) := by
  obtain ⟨e, he⟩ := a.move.compare b.move
  have hs : Move.Square b.move a.move (𝟙 X) e.inv := by
    intro i x
    let v := (finiteCartesian B).ι ⋙ PresheafOfModules.evaluation (B ⋙ forget₂ _ RingCat) i
    exact (congrArg (e.inv.hom.app i) (he i x).symm).trans
      (CategoryTheory.congr_fun (v.mapIso e).hom_inv_id _)
  exact ⟨⟨⟨e.hom, respects a b (l := 𝟙 X) he⟩, ⟨e.inv, respects b a hs⟩,
    Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩⟩

/-- Effective descent with unique descent of morphisms, over every
order and simplex simultaneously. -/
theorem compare_isEquivalence (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    (compare P h).IsEquivalence where
  full := ⟨by
    intro X X' r
    let a := realizesInduced P h X
    let b := realizesInduced P h X'
    obtain ⟨l, hl, _⟩ := a.descendMap b r.val r.property
    exact ⟨l, Subtype.ext (a.move.ext _ _ fun i x =>
      (P.on_maps l i x).trans (hl i x).symm)⟩⟩
  faithful := ⟨by
    intro X X' l k w
    let b := realizesInduced P h X'
    have he : P.push.map l = P.push.map k := congrArg (forgetData f).map w
    exact ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun x => b.inj i ((P.on_maps l i x).symm.trans
        ((congrArg (fun r => r.hom.app i ((Move.unit P X).app i x)) he).trans
          (P.on_maps k i x)))))⟩
  essSurj := ⟨fun Y => by
    obtain ⟨X, ⟨a⟩⟩ := Y.datum.effective h
    exact ⟨X, uniqueness (realizesInduced P h X) a⟩⟩

end EtaleData
end
end Masullo.Complete.Crystals
