module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Patch

/-! # Detecting morphisms on a cover by localized presentations -/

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

section
variable {R : Type} [CommRing R]

variable {K : Type} [SmallCategory K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
  {X Y : Cart A} {B : Kᵒᵖ ⥤ CommRingCat.{0}}

private theorem detected {C : Kᵒᵖ ⥤ CommRingCat.{0}} {f : A ⟶ B} {g : B ⟶ C}
    {p : A ⟶ C} (w : f ≫ g = p) (hg : Effective g) {X' Y' : Cart C}
    (a : Move p X X') (b : Move p Y Y') (l m : X ⟶ Y)
    (h : ∀ i x, b.app i (l.hom.app i x) = b.app i (m.hom.app i x)) (i x) :
    gen (f.app i).hom (M := Y.obj.obj i) (l.hom.app i x) =
    gen (f.app i).hom (M := Y.obj.obj i) (m.hom.app i x) := by
  let P := (exists_extension f).some
  let u := Move.unit P X
  let v := Move.unit P Y
  obtain ⟨c,_⟩ := u.factor a w
  obtain ⟨d,hd⟩ := v.factor b w
  obtain ⟨t,ht⟩ := u.push v l
  have hm := u.detectSquare v c d hg m t (fun j y =>
    (congrArg (d.app j) (ht j y)).trans ((hd j _).trans ((h j y).trans (hd j _).symm)))
  obtain ⟨e,he⟩ := v.base i
  exact e.toLinearEquiv.injective ((he _).trans ((ht i x).symm.trans ((hm i x).trans (he _).symm)))

/-- Two morphisms agree if they agree after base change to systems
which are effective over the principal opens of a cover. -/
theorem Thickening.detect (d : Thickening A R) (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤) (l m : X ⟶ Y)
    (h : ∀ r : s, ∃ (C : Kᵒᵖ ⥤ CommRingCat.{0}) (g : d.openRings r ⟶ C) (p : A ⟶ C)
      (_ : d.localize r ≫ g = p) (_ : Effective g) (X' Y' : Cart C) (_ : Move p X X')
      (b : Move p Y Y'), ∀ i x, b.app i (l.hom.app i x) = b.app i (m.hom.app i x)) :
    l = m := by
  refine ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      Patch.unique (M := Y.obj.obj i) (fun r : s => d.rep i r)
        (B := fun r => (d.openRings r).obj i) (fun r => ((d.localize r).app i).hom)
        (D := fun r => (ModuleCat.extendScalars ((d.localize r).app i).hom).obj (Y.obj.obj i))
        (fun r => gen ((d.localize r).app i).hom) (d.span s hs i) (fun r => Patch.loc _)
        (fun _ => ⟨Iso.refl _,fun _ => rfl⟩) _ _ fun r => ?_))
  obtain ⟨C,g,p,w,hg,X',Y',a,b,hb⟩ := h r
  exact detected w hg a b l m hb i x

end
end Masullo.Complete.Crystals.EtaleDescent
