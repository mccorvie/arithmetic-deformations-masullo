module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalRecovery
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalChart

/-! Complete II.3.8.4.1, p. 211. Restriction along changes of the smooth algebra. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open FixedRecovery Generic AlgebraicTopology LiftConstants
attribute [local instance] AffineCris.cochainSigns ResidueFibre.enough

open Coherent
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R B : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
local notation "red" => FiniteFixed.derivedReduction

section
variable (W : Model p R e)
    (S : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ)

/-- Evaluate a family on a diagram, then invert the coefficient edge.
This construction does not use a map from the source presentation. -/
def evaluate (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (red (p.val ^ r)).obj (ResidueFibre.fixed p R e) ⟶
    (red (p.val ^ r)).obj (diagramFixed e S) :=
  have := isIso_derivedReduction_pow (left W S) p.val (left_iso P W he hp S) r
  let i := asIso ((red (p.val ^ r)).map (left W S))
  (red (p.val ^ r)).map (right W S) ≫ i.inv

theorem evaluate_eq (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ)
    (f : simplices he D ⟶ S) :
    evaluate P W S he hp r =
      (comparison P he D hp r).hom ≫ (red (p.val ^ r)).map (restrict f e) := by
  have := isIso_derivedReduction_pow (left W S) p.val (left_iso P W he hp S) r
  apply (Iso.inv_comp_eq (comparison P he D hp r)).mp
  simp only [evaluate, asIso_inv]
  change (red (p.val ^ r)).map (recovery he D) ≫ _ = _
  erw [← assoc, ← Functor.map_comp, recovery_change, Functor.map_comp, assoc,
    IsIso.hom_inv_id, comp_id]
end

variable (f : R ⟶ B) {D : RelativeCech p R} (E : RelativeCech p B)

/-- Restrict marked sections along an algebra homomorphism by evaluating
the compatible family on the target's perfect Čech terms. -/
def markedRestriction (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (red (p.val ^ r)).obj (ResidueFibre.fixed p R e) ⟶
    (red (p.val ^ r)).obj (ResidueFibre.fixed p B e) :=
  evaluate P (model p R e) (simplices he E ⋙ (forgetPerfect f).op.op) he hp r ≫
    (comparison P he E hp r).inv

variable {E}
theorem natural (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ)
    (a : chart D ⟶ chart E ⋙ forgetMark f) :
    markedRestriction P f E he hp r ≫ (comparison P he E hp r).hom =
      (comparison P he D hp r).hom ≫ (red (p.val ^ r)).map (restrict (testLift f he a) e) := by
  unfold markedRestriction
  erw [assoc, Iso.inv_hom_id, comp_id]
  exact evaluate_eq P _ _ he D hp r (testLift f he a)

theorem lift_independent (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ)
    (a b : chart D ⟶ chart E ⋙ forgetMark f) :
    (red (p.val ^ r)).map (restrict (testLift f he a) e) =
      (red (p.val ^ r)).map (restrict (testLift f he b) e) := by
  apply (cancel_epi (comparison P he D hp r).hom).mp
  exact (natural P f he hp r a).symm.trans (natural P f he hp r b)

theorem marked_coefficients (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (E : RelativeCech p B) (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    (derivedCoefficientMap h).app (ResidueFibre.fixed p R e) ≫ markedRestriction P f E he hp r =
      markedRestriction P f E he hp s ≫ (derivedCoefficientMap h).app (ResidueFibre.fixed p B e) := by
  let t := chartLift f D E
  apply (cancel_mono (comparison P he E hp r).hom).mp
  erw [assoc, natural P f he hp r t, ← assoc, comparison_coefficients, assoc,
    ← (derivedCoefficientMap h).naturality (restrict (testLift f he t) e), ← assoc,
    ← natural P f he hp s t, assoc (markedRestriction P f E he hp s),
    assoc (markedRestriction P f E he hp s), comparison_coefficients]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
