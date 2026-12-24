module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Projective
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Intersection

/-! # Compatible tuples of local modules on all finite thickenings -/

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

namespace Thickening
variable {K : Type} [SmallCategory K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
  {R : Type} [CommRing R] {d : Thickening A R} {s : Finset R}

/-- Local objects with joint extensions on the double opens. The right
leg is explicitly the localization at the first coordinate. -/
structure Parts (d : Thickening A R) (s : Finset R) where
  X (i : s) : Cart (d.openRings i)
  Z (i j : s) : Cart (d.openRings (i.val * j.val))
  l (i j : s) : d.openRings i ⟶ d.openRings (i.val * j.val)
  r (i j : s) : d.openRings j ⟶ d.openRings (i.val * j.val)
  left_eq (i j : s) : d.localize i ≫ l i j = d.localize (i.val * j.val)
  right_eq (i j : s) : d.localize j ≫ r i j = d.localize (i.val * j.val)
  loc (i j : s) (k : Kᵒᵖ) : letI := ((r i j).app k).hom.toAlgebra
                IsLocalization.Away ((d.localize j).app k (d.rep k i))
                  ((d.openRings (i.val * j.val)).obj k)
  left (i j : s) : Move (l i j) (X i) (Z i j)
  right (i j : s) : Move (r i j) (X j) (Z i j)

namespace Parts
variable (D : Parts d s)

@[expose] def Match (k : Kᵒᵖ) (i j : s) (x : (D.X i).obj.obj k) (y : (D.X j).obj.obj k) : Prop :=
  (D.left i j).app k x = (D.right i j).app k y

/-- The triple relation, expressed after clearing the first denominator
on the intersection of the second and third opens. -/
@[expose] def Triple : Prop :=
  ∀ (k : Kᵒᵖ) (i j t : s) x y z, D.Match k i j x y → D.Match k i t x z →
    ∃ n : ℕ, D.Match k j t
      (((d.localize j).app k).hom (d.rep k i ^ n) • y)
      (((d.localize t).app k).hom (d.rep k i ^ n) • z)

theorem mul_left (k : Kᵒᵖ) (i j : s) (a : A.obj k) (x : (D.X i).obj.obj k) :
    (D.left i j).app k (((d.localize i).app k).hom a • x) =
      ((d.localize (i.val*j.val)).app k).hom a • (D.left i j).app k x := by
  rw [Patch.smul ((D.left i j).base k)]
  exact congrArg (· • (D.left i j).app k x)
    (CategoryTheory.congr_fun (NatTrans.congr_app (D.left_eq i j) k) a)

theorem mul_right (k : Kᵒᵖ) (i j : s) (a : A.obj k) (y : (D.X j).obj.obj k) :
    (D.right i j).app k (((d.localize j).app k).hom a • y) =
      ((d.localize (i.val*j.val)).app k).hom a • (D.right i j).app k y := by
  rw [Patch.smul ((D.right i j).base k)]
  exact congrArg (· • (D.right i j).app k y)
    (CategoryTheory.congr_fun (NatTrans.congr_app (D.right_eq i j) k) a)

theorem scale {k : Kᵒᵖ} {i j : s} {x : (D.X i).obj.obj k} {y : (D.X j).obj.obj k}
    (a : A.obj k) (h : D.Match k i j x y) : D.Match k i j
      (((d.localize i).app k).hom a • x) (((d.localize j).app k).hom a • y) := by
  unfold Match
  rw [D.mul_left,D.mul_right,h]

/-- A module of compatible tuples, before any projectivity assumption
on the glued module. -/
def compatible (k : Kᵒᵖ) : Submodule (A.obj k)
    (∀ i : s, (ModuleCat.restrictScalars ((d.localize i).app k).hom).obj ((D.X i).obj.obj k)) where
  carrier := {x | ∀ i j, D.Match k i j (x i) (x j)}
  zero_mem' := by
    intro i j
    obtain ⟨a,ha⟩ := ((D.left i j).base k).hom
    obtain ⟨b,hb⟩ := ((D.right i j).base k).hom
    exact (ha _).symm.trans ((a.hom.map_zero).trans (b.hom.map_zero.symm.trans (hb _)))
  add_mem' := fun {x y} hx hy i j =>
    (Patch.add ((D.left i j).base k) (x i) (y i)).trans
      ((congrArg₂ (· + ·) (hx i j) (hy i j)).trans
        (Patch.add ((D.right i j).base k) (x j) (y j)).symm)
  smul_mem' := fun a _ hx i j => D.scale a (hx i j)

@[expose] def sections (k : Kᵒᵖ) := ModuleCat.of (A.obj k) (D.compatible k)

@[expose] def proj (k : Kᵒᵖ) (i : s) (x : D.sections k) : (D.X i).obj.obj k := x.val i

theorem proj_match (k : Kᵒᵖ) (i j : s) (x : D.sections k) :
    D.Match k i j (D.proj k i x) (D.proj k j x) := x.property i j

def assemble (k : Kᵒᵖ) (x : ∀ i : s, (D.X i).obj.obj k)
    (h : ∀ i j, D.Match k i j (x i) (x j)) : D.sections k := ⟨x,h⟩

theorem proj_assemble (k : Kᵒᵖ) (x : ∀ i : s, (D.X i).obj.obj k)
    (h : ∀ i j, D.Match k i j (x i) (x j)) (i : s) :
    D.proj k i (D.assemble k x h) = x i := by rfl

theorem proj_ext {k : Kᵒᵖ} (x y : D.sections k)
    (h : ∀ i, D.proj k i x = D.proj k i y) : x = y := Subtype.ext (funext h)

end Parts
end Thickening
end Masullo.Complete.Crystals.EtaleDescent
