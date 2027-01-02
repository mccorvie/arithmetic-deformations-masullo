module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalRecovery
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericSections

/-! Complete II.3.8.4.1, p. 211. The two original integral maps out of the tilt. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
local notation "red" => FiniteFixed.derivedReduction

/-- The constants span with the generic leg inverted at finite level.
The formula agrees with the marked comparison on the affine side. -/
@[expose] def fromGeneric (R : CommAlgCat.{u} (T ⧸ P.ideal)) (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (red (p.val ^ r)).obj (GenericZero.sections p R) ≅
      (red (p.val ^ r)).obj (ResidueFibre.fixed p R e) :=
  have := GenericZero.lift_pow (B := R) P he hp r
  have := ResidueFibre.restriction_pow (B := R) P he hp r
  (asIso ((red (p.val ^ r)).map (GenericZero.lift he))).symm ≪≫
    asIso ((red (p.val ^ r)).map (ResidueFibre.restriction p R e))

theorem fromGeneric_under (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (red (p.val ^ r)).map (GenericZero.lift he) ≫ (fromGeneric P R he hp r).hom =
      (red (p.val ^ r)).map (ResidueFibre.restriction p R e) := by
  have := GenericZero.lift_pow (B := R) P he hp r
  exact IsIso.hom_inv_id_assoc _ _

theorem fromGeneric_coefficients (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    (derivedCoefficientMap h).app (GenericZero.sections p R) ≫ (fromGeneric P R he hp r).hom =
      (fromGeneric P R he hp s).hom ≫ (derivedCoefficientMap h).app (ResidueFibre.fixed p R e) := by
  have := GenericZero.lift_pow (B := R) P he hp s
  apply (cancel_epi ((red (p.val ^ s)).map (GenericZero.lift (R := R) he))).mp
  rw [← assoc, (derivedCoefficientMap h).naturality, assoc, fromGeneric_under,
    ← assoc, fromGeneric_under, (derivedCoefficientMap h).naturality]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
