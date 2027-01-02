module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalMarked
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalRecovery

/-! Complete II.3.8.4.1, p. 211. The unit under integral and reduced recovery. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open FixedRecovery Generic AlgebraicTopology LiftConstants
attribute [local instance] AffineCris.cochainSigns ResidueFibre.enough

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

local notation "J" => testTopology p R
local notation "M" => FixedRecovery.coefficients p R e

local notation "G" => ResidueFibre.sections p R
local notation "φ" => operator p R e
local notation "Δ" => ResidueFibre.sheafSequence p R e



/-- The integral fixed unit maps to the augmented compatible family of units. -/
theorem recovery_one (he : H = Ideal.span {e}) (D : RelativeCech p R) (W : Model p R e) :
    diagramOne e (simplices he D) ≫ recovery he D = markedOne W := by
  have := right_iso W he D
  apply (cancel_mono (right W (simplices he D))).mp
  erw [assoc, recovery_square]
  exact unit_square W _

theorem markedOne_independent (W Z : Model p R e) (he : H = Ideal.span {e})
    (D : RelativeCech p R) : markedOne W = markedOne Z :=
  (recovery_one he D W).symm.trans (recovery_one he D Z)

section
variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

theorem comparison_one (he : P.ideal = Ideal.span {e}) (D : RelativeCech p B)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ)
    (W : Model p B e) :
    (FiniteFixed.derivedReduction (p.val ^ r)).map (markedOne W) ≫
      (comparison P he D hp r).hom =
    (FiniteFixed.derivedReduction (p.val ^ r)).map (diagramOne e (simplices he D)) := by
  apply (cancel_mono (comparison P he D hp r).inv).mp
  rw [assoc, Iso.hom_inv_id, comp_id]
  exact (congrArg (FiniteFixed.derivedReduction (p.val ^ r)).map (recovery_one he D W)).symm.trans
    (Functor.map_comp _ _ _)
end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
