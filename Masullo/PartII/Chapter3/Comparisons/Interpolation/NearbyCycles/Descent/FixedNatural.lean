module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalFamily
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalGeneric
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalRoof
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalCompleted

/-! Complete II.3.8.4.1, p. 211. From the marked generic complex to affine finite fixed points. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open Coherent ArtinSchreier
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
    [Algebra.Smooth (T ⧸ P.ideal) R]
    {D : RelativeCech p R}
local notation "red" => FiniteFixed.derivedReduction

/-- Paper: Complete II.3.8.4.1, p. 211. Starting on the generic marked
site, invert the constants augmentation at the chosen precision, then
use the same integral fixed comparison at every level. -/
@[expose] def endpoint (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e) (r : ℕ) :
    (red (p.val ^ r)).obj (GenericZero.sections p R) ≅ value L.frob (p.val ^ r) :=
  fromGeneric P R he hp r ≪≫ affine P he hb hp L r

/-- The square over the constants of the tilt uses both original integral
arrows, with no choice of a new common target. -/
theorem endpoint_under (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e) (r : ℕ) :
    (red (p.val ^ r)).map (GenericZero.lift he) ≫ (endpoint P he hb hp L r).hom =
      (red (p.val ^ r)).map (ResidueFibre.restriction p R e) ≫ (affine P he hb hp L r).hom := by
  rw [endpoint, Iso.trans_hom, ← assoc, fromGeneric_under]

theorem endpoint_coefficients (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e)
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    (derivedCoefficientMap h).app (GenericZero.sections p R) ≫ (endpoint P he hb hp L r).hom =
      (endpoint P he hb hp L s).hom ≫
        FiniteFixed.lift.map (finiteCoefficient (cochains.map L.frob) h) := by
  simp only [endpoint, Iso.trans_hom]
  erw [← assoc, fromGeneric_coefficients, assoc, affine_coefficients,
    assoc (fromGeneric P R he hp s).hom]
  rfl

theorem endpoint_step (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e) (r : ℕ) :
    (derivedCoefficientMap (adjacent_powers p.val r)).app (GenericZero.sections p R) ≫
        (endpoint P he hb hp L r).hom =
      (endpoint P he hb hp L (r+1)).hom ≫
        FiniteFixed.lift.map ((powers (cochains.map L.frob) p.val).projection r) := by
  exact (endpoint_coefficients P he hb hp L (adjacent_powers p.val r)).trans
    (congrArg (fun t ↦ (endpoint P he hb hp L (r+1)).hom ≫ FiniteFixed.lift.map t)
      (finite_step _ _ _))

/-- The transported fixed unit on the marked generic side maps to
the section of the finite fibre. -/
theorem endpoint_one (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e)
    (r : ℕ) (W : Model p R e) :
    ((red (p.val ^ r)).map (markedOne W) ≫ (fromGeneric P R he hp r).inv) ≫
        (endpoint P he hb hp L r).hom = valueOne L.frob (p.val ^ r) := by
  rw [endpoint, Iso.trans_hom, assoc, Iso.inv_hom_id_assoc, affine_one]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
