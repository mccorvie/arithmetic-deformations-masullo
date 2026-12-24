module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Glue

/-! # Double opens on all the actual finite thickenings -/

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
section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

private theorem nested (x y : R) [IsLocalization.Away x S] [IsLocalization.Away (y*x) T]
    (p : S →+* T) (h : p.comp (algebraMap R S) = algebraMap R T) :
    letI := p.toAlgebra
    IsLocalization.Away (algebraMap R S y) T := by
  let B := Localization.Away (algebraMap R S y)
  have : IsLocalization.Away (y*x) B := IsLocalization.Away.mul S B x y
  let e := IsLocalization.algEquiv (Submonoid.powers (y*x)) B T
  have he : e.toRingEquiv.toRingHom.comp (algebraMap S B) = p := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, h]
    exact RingHom.ext (fun r => e.commutes r)
  let := p.toAlgebra
  let u : B ≃ₐ[S] T := { e.toRingEquiv with
    map_smul' := fun s z => by
      have hs : e.toRingEquiv (algebraMap S B s) = algebraMap S T s := DFunLike.congr_fun he s
      rw [Algebra.smul_def, Algebra.smul_def]
      exact (map_mul e.toRingEquiv _ z).trans (congrArg (· * e.toRingEquiv z) hs) }
  exact IsLocalization.isLocalization_of_algEquiv _ u
end

variable {R : Type} [CommRing R] {K : Type} [SmallCategory K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
  (d : Thickening A R) (r t : R)

private theorem productLoc (i : Kᵒᵖ) {u : R} (h : u = r*t) :
    IsLocalization.Away (d.rep i r * d.rep i t) (Localization.Away (d.rep i u)) := by
  apply OpenNerve.away_nil _ (d.rep i u)
  exact d.nil i _ (by rw [map_sub,map_mul,d.aug_rep,d.aug_rep,d.aug_rep,h,sub_self])

private theorem unit (i : Kᵒᵖ) {u : R} (h : u = r*t) :
    IsUnit ((d.localize u).app i (d.rep i t)) := by
  have := d.productLoc r t i h
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (d.rep i u))
    (d.rep i r * d.rep i t)
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- Both legs on a double open, with the unit and localization
properties computed using lifts in the original diagram. -/
theorem intersection :
    ∃ (f : d.openRings r ⟶ d.openRings (r*t)) (g : d.openRings t ⟶ d.openRings (r*t)),
      d.localize r ≫ f = d.localize (r*t) ∧ d.localize t ≫ g = d.localize (r*t) ∧
      ∀ i, letI := (g.app i).hom.toAlgebra
           IsLocalization.Away ((d.localize t).app i (d.rep i r)) ((d.openRings (r*t)).obj i) := by
  let u := d.localize (r*t)
  let f := d.lift r u (fun i => d.unit t r i (mul_comm _ _))
  let g := d.lift t u (fun i => d.unit r t i rfl)
  have hg : d.localize t ≫ g = u := d.localize_lift _ _ _
  refine ⟨f,g,d.localize_lift _ _ _,hg,fun i => ?_⟩
  have := d.productLoc r t i rfl
  exact nested (S := Localization.Away (d.rep i t))
    (T := Localization.Away (d.rep i (r*t))) (d.rep i t) (d.rep i r)
    (g.app i).hom (congrArg CommRingCat.Hom.hom (NatTrans.congr_app hg i))

end Thickening
end Masullo.Complete.Crystals.EtaleDescent
