module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Coactions

/-! # Comparing the three double opens on a triple localization -/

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

theorem restrict_of_dvd {r t : R} (d : Thickening A R) (h : r ∣ t) :
    ∃ f : d.openRings r ⟶ d.openRings t, d.localize r ≫ f = d.localize t := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨f,_,hf,_⟩ := d.intersection r u
  exact ⟨f,hf⟩

namespace Parts
variable (D : Parts d s) (i j t : s)

/-- A cartesian comparison of all three double intersections. -/
structure Triangle where
  Z : Cart (d.openRings (i.val * (j.val*t.val)))
  a : d.openRings (i.val*j.val) ⟶ d.openRings (i.val * (j.val*t.val))
  b : d.openRings (i.val*t.val) ⟶ d.openRings (i.val * (j.val*t.val))
  c : d.openRings (j.val*t.val) ⟶ d.openRings (i.val * (j.val*t.val))
  loc (k : Kᵒᵖ) : letI := (c.app k).hom.toAlgebra
                  IsLocalization.Away ((d.localize (j.val*t.val)).app k (d.rep k i))
                    ((d.openRings (i.val * (j.val*t.val))).obj k)
  u : Move a (D.Z i j) Z
  v : Move b (D.Z i t) Z
  w : Move c (D.Z j t) Z
  first (k x) : u.app k ((D.left i j).app k x) = v.app k ((D.left i t).app k x)
  second (k y) : u.app k ((D.right i j).app k y) = w.app k ((D.left j t).app k y)
  third (k z) : v.app k ((D.right i t).app k z) = w.app k ((D.right j t).app k z)

theorem triple (h : ∀ i j t, Nonempty (D.Triangle i j t)) : D.Triple := by
  intro k i j t x y z hy hz
  obtain ⟨e⟩ := h i j t
  have he : e.w.app k ((D.left j t).app k y) = e.w.app k ((D.right j t).app k z) := by
    rw [← e.second,← e.third,← hy,← hz,e.first]
  obtain ⟨n,hn⟩ := Patch.kill (e.w.base k) _ (e.loc k) _ _ he
  refine ⟨n,?_⟩
  unfold Match
  rw [D.mul_left,D.mul_right,map_pow]
  exact hn

end Parts
end Thickening
end Masullo.Complete.Crystals.EtaleDescent
