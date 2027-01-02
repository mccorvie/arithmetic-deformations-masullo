module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalDirect
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalSmooth
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalValue

/-! Complete II.3.8.4.1, p. 211. Comparison on smooth affine presentations. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open Coherent ArtinSchreier
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R B : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
    {D : RelativeCech p R} {E : RelativeCech p B}
local notation "red" => FiniteFixed.derivedReduction

section
variable {C : Type*} [Category* C] {U V W X Y Z : C}

private theorem cancelSquare {x : U ⟶ V} {y : W ⟶ X} {z : Y ⟶ Z}
    {a : U ⟶ W} {b : V ⟶ X} (i : Y ≅ W) (j : Z ≅ X)
    (h : x ≫ b = a ≫ y) (k : z ≫ j.hom = i.hom ≫ y) :
    x ≫ b ≫ j.inv = (a ≫ i.inv) ≫ z := by
  rw [← assoc, h, assoc, assoc, ← cancel_mono j.hom]
  simp only [assoc, Iso.inv_hom_id, comp_id, k, Iso.inv_hom_id_assoc]

private theorem exchange {x : U ⟶ V} {y : W ⟶ X} {z : Y ⟶ Z}
    (i : W ≅ U) (j : X ≅ V) {a : W ⟶ Y} {b : X ⟶ Z}
    (h : y ≫ j.hom = i.hom ≫ x) (k : y ≫ b = a ≫ z) :
    x ≫ j.inv ≫ b = (i.inv ≫ a) ≫ z := by
  rw [← cancel_epi i.hom, ← assoc, ← h, assoc, Iso.hom_inv_id_assoc, ← assoc,
    Iso.hom_inv_id_assoc, k]

private theorem toUnit (i : V ≅ W) {v : U ⟶ V} {w : U ⟶ W} (t : V ⟶ X)
    (h : v ≫ i.hom = w) : w ≫ i.inv ≫ t = v ≫ t := by
  rw [← h, assoc, Iso.hom_inv_id_assoc]
end

/-- The entire integral comparison commutes with restriction after reduction. -/
theorem toMarked_natural (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : R ⟶ B) (a : chart D ⟶ chart E ⋙ forgetMark f)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (r : ℕ) :
    (red (p.val ^ r)).map (laurentRestriction f a L K) ≫ (red (p.val ^ r)).map (toMarked he K) =
      (red (p.val ^ r)).map (toMarked he L) ≫ markedRestriction P f E he hp r := by
  have t := congrArg (red (p.val ^ r)).map (direct_square f a he L K)
  simp only [Functor.map_comp] at t
  simp only [toMarked, Functor.map_comp]
  exact cancelSquare (comparison P he D hp r) (comparison P he E hp r) t
    (natural P f he hp r a)

variable [Algebra.Smooth (T ⧸ P.ideal) R] [Algebra.Smooth (T ⧸ P.ideal) B]

/-- Paper: Complete II.3.8.4.1, p. 211. The fixed-side comparison from
marked sections to the actual affine finite fibre. -/
@[expose] def affine (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e) (r : ℕ) :
    (red (p.val ^ r)).obj (ResidueFibre.fixed p R e) ≅ value L.frob (p.val ^ r) :=
  have := toMarked_iso P he hb hp L r
  (asIso ((red (p.val ^ r)).map (toMarked he L))).symm ≪≫
    finiteIso (cochains.map L.frob) (p.val ^ r)

theorem affine_natural (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : R ⟶ B) (a : chart D ⟶ chart E ⋙ forgetMark f)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (r : ℕ) :
    markedRestriction P f E he hp r ≫ (affine P he hb hp K r).hom =
      (affine P he hb hp L r).hom ≫ valueMap _ _ _ (laurent_comm f a L K) (p.val ^ r) := by
  have := toMarked_iso P he hb hp L r
  have := toMarked_iso P he hb hp K r
  exact exchange (asIso ((red (p.val ^ r)).map (toMarked he L)))
    (asIso ((red (p.val ^ r)).map (toMarked he K))) (toMarked_natural P he hp f a L K r)
    (value_natural _ _ _ (laurent_comm f a L K) _)

theorem affine_coefficients (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e)
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    (derivedCoefficientMap h).app (ResidueFibre.fixed p R e) ≫ (affine P he hb hp L r).hom =
      (affine P he hb hp L s).hom ≫ FiniteFixed.lift.map (finiteCoefficient (cochains.map L.frob) h) := by
  have := toMarked_iso P he hb hp L r
  have := toMarked_iso P he hb hp L s
  exact exchange (asIso ((red (p.val ^ s)).map (toMarked he L)))
    (asIso ((red (p.val ^ r)).map (toMarked he L)))
    ((derivedCoefficientMap h).naturality (toMarked he L)).symm
    (finite_coefficients (cochains.map L.frob) h)

theorem affine_one (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e)
    (r : ℕ) (W : Model p R e) :
    (red (p.val ^ r)).map (markedOne W) ≫ (affine P he hb hp L r).hom =
      valueOne L.frob (p.val ^ r) := by
  have := toMarked_iso P he hb hp L r
  have h := congrArg (red (p.val ^ r)).map (toMarked_one he L W)
  rw [Functor.map_comp] at h
  exact toUnit (asIso ((red (p.val ^ r)).map (toMarked he L))) _ h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
