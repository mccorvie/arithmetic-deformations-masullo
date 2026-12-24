module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Separated

/-! # Comparison of morphisms on smooth affine tests -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

open scoped CategoryTheory.Prod

namespace Rows
section
variable {Y : SmSch} {U V : Test Y}

@[expose] def row (U : Test Y) :
    Cart (rings Y) ⥤ Cart ((opOpEquivalence Shape).functor ⋙ U.pres.levels) :=
  TestPull.restrict (CategoryTheory.Prod.sectR U Shape).op (rings Y)

/-- Transport of the entire system on a test. -/
@[expose] def transition (X : Cart (rings Y)) (f : U ⟶ V) :
    Move (Functor.whiskerLeft (opOpEquivalence Shape).functor (substMod f.val))
      ((row U).obj X) ((row V).obj X) where
  app k x := X.obj.map (f ×ₘ 𝟙 k.unop.unop).op.op x
  base k := (base_iff _ _).mpr (X.property.1 (f ×ₘ 𝟙 k.unop.unop).op.op)
  nat {k m} u x := by
    let t := u.unop.unop
    have w : (f ×ₘ 𝟙 _) ≫ (𝟙 _ ×ₘ t) = (𝟙 _ ×ₘ t) ≫ (f ×ₘ 𝟙 _) :=
      CategoryTheory.Prod.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    refine (PresheafOfModules.map_comp_apply X.obj (f ×ₘ 𝟙 _).op.op (𝟙 _ ×ₘ t).op.op x).symm.trans
      (Eq.trans ?_ (PresheafOfModules.map_comp_apply X.obj (𝟙 _ ×ₘ t).op.op (f ×ₘ 𝟙 _).op.op x))
    exact congrArg (fun g : (U,k.unop.unop) ⟶ (V,m.unop.unop) =>
      (X.obj.map g.op.op x : X.obj.obj (op (op (V,m.unop.unop))))) w

variable {X Z : Cart (rings Y)}

theorem natural (l : X ⟶ Z) (f : U ⟶ V) :
    (transition X f).Square (transition Z f) ((row U).map l) ((row V).map l) :=
  fun i x => PresheafOfModules.naturality_apply l.hom (f ×ₘ 𝟙 i.unop.unop).op.op x

theorem propagate (l m : X ⟶ Z) (f : U ⟶ V)
    (h : (row U).map l = (row U).map m) : (row V).map l = (row V).map m := by
  apply (transition X f).ext
  intro i x
  exact (natural l f i x).trans ((congrArg (fun t => (transition Z f).app i (t.hom.app i x)) h).trans
    (natural m f i x).symm)

theorem revertIndex {A B C : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}} {R : Type} [CommRing R]
    (t : Thickening A R) (r : R) (e : C = A) (f : A ⟶ B)
    (g : (t.reindex e).openRings r ⟶ B)
    (h : (t.reindex e).localize r ≫ g = eqToHom e ≫ f) (hg : Effective g) :
    ∃ z : t.openRings r ⟶ B, t.localize r ≫ z = f ∧ Effective z := by
  subst C
  exact ⟨g,h.trans (Category.id_comp _),hg⟩

/-- Test the equality of two morphisms on any finite family of
localized tests lying over a principal cover. -/
theorem detect (U : Test Y) (l m : X ⟶ Z) (s : Finset U.pres.ring.obj)
    (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (h : ∀ r ∈ s, ∃ (V : Test Y) (f : U ⟶ V),
      (letI := f.val.base.hom.hom.toAlgebra
       IsLocalization.Away r V.pres.ring.obj) ∧ (row V).map l = (row V).map m) :
    (row U).map l = (row U).map m := by
  let d := levelThickening U.pres.ring U.pres.list
  refine d.detect s hs _ _ fun r => ?_
  obtain ⟨V,f,hl,hV⟩ := h r r.property
  have hu : IsUnit (f.val.base.hom r) := by
    let := f.val.base.hom.hom.toAlgebra
    have : IsLocalization.Away r.val V.pres.ring.obj := hl
    exact IsLocalization.Away.algebraMap_isUnit (S := V.pres.ring.obj) r.val
  obtain ⟨g,hg,he⟩ := revertIndex d r (listRings_eq _ _)
    (Functor.whiskerLeft (opOpEquivalence _).functor (substMod f.val))
    (throughOpen f.val r hu) (throughOpen_eq f.val r hu) (throughOpen_effective f.val r hu hl)
  refine ⟨_,g,_,hg,he,_,_,transition X f,transition Z f,fun i x => ?_⟩
  exact (natural l f i x).symm.trans ((congrArg (fun t => t.hom.app i ((transition X f).app i x))
    hV).trans (natural m f i x))

end
end Rows
end Masullo.Complete.Crystals.EtaleDescent
