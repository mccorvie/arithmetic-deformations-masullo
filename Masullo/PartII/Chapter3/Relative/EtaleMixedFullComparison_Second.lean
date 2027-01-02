module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Point
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Coefficients

/-!
# Order two on the completed chart rings
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory AlgebraicGeometry Crystalline DividedPowers
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SmoothLift
open scoped Simplicial Pointwise

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g] (C : Chart g)
  (v : Derivation (A ⧸ G.I) (baseChartRing C) (baseChartRing C))

open PerfectTower CoefficientIdentification
variable {X : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
  (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

local notation "R" => baseChartRing C
local notation "targetD" => dualTarget R
local notation "P(" a ")" => basePresentation C a

/-- Comparison of the order-two residue and the given transition to order one. -/
theorem second_residue (x : levelRing C ⦋0⦌ 2) :
    truncReduction C 0 2 x =
      firstResidue C ⦋0⦌ ((levelMap C ⦋0⦌ (show (1 : ℕ+) ≤ 2 by decide)).hom x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  erw [chartReduction_mk, PerfectTower.levelMap_mk]
  rfl

/-- The projection from the completed chart ring to order two. -/
@[expose] def secondProjection (a : SimplexCategory) :
    completedBaseRing N k C a →+* levelRing C a 2 :=
  (ringProjection f C a 2).hom.toRingHom.comp (completedReduction N k f C a)

/-- Naturality on the actual coefficient maps of the completed complex. -/
theorem secondProjection_map {a b : SimplexCategory} (θ : a ⟶ b)
    (x : completedBaseRing N k C a) :
    secondProjection C f N k b (completedBaseMap N k (𝟙 C) θ x) =
      (baseTruncationMap (𝟙 C) θ (le_refl 2)).toRingHom (secondProjection C f N k a x) := by
  have h := RingHom.congr_fun (completedReduction_baseMap N k f (𝟙 C) θ) x
  have e := ConcreteCategory.congr_hom (ringProjection_change f (𝟙 C) θ 2)
    (completedReduction N k f C a x)
  exact (congrArg (ringProjection f C b 2).hom h).trans e

theorem secondProjection_augmentation (x : completedBaseRing N k C ⦋0⦌) :
    truncReduction C 0 2 (secondProjection C f N k ⦋0⦌ x) =
      towerAugmentation N k C ⦋0⦌ x := by
  have h := ConcreteCategory.congr_hom
    (ringProjection_map f C ⦋0⦌ (show (1 : ℕ+) ≤ 2 by decide))
    (completedReduction N k f C ⦋0⦌ x)
  exact (second_residue C _).trans ((congrArg (firstResidue C ⦋0⦌) h).trans
    (RingHom.congr_fun (residue_square N k f C ⦋0⦌) x))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
