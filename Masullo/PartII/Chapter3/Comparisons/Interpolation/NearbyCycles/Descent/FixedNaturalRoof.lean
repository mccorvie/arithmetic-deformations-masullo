module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalRecovery

/-! Complete II.3.8.4.1, p. 211. The specified integral common target on the chosen resolution. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open FixedRecovery LiftConstants
attribute [local instance] AffineCris.cochainSigns
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
local notation "red" => FiniteFixed.derivedReduction

/-- Keep the actual total cochains target and both integral arrows, oriented
from sheaf fixed points to completed Laurent fixed points. -/
@[expose] def roof (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (W : Model p R e) :
    CommonTarget p.val (ResidueFibre.fixed p R e) (diagramFixed e (simplices he D)) :=
  have := right_iso W he D
  ⟨_, right W (simplices he D), left W (simplices he D), by infer_instance,
    left_iso P W he hp _⟩

private theorem unique {C : Type*} [Category* C] {A B X : C} (i : A ≅ B)
    (f : A ⟶ X) (g : B ⟶ X) [ig : IsIso g] (h : i.inv ≫ f = g) :
    f ≫ inv g = i.hom := by
  rw [← cancel_epi i.inv, ← assoc, h, IsIso.hom_inv_id, Iso.inv_hom_id]

theorem roof_eq (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (W : Model p R e) (r : ℕ) :
    ((roof P he D hp W).reduction r).hom = (comparison P he D hp r).hom := by
  have h := congrArg (red (p.val ^ r)).map (recovery_square he D W)
  erw [Functor.map_comp] at h
  have z := isIso_derivedReduction_pow _ _ (left_iso P W he hp (simplices he D)) r
  exact unique (ig := z) (comparison P he D hp r) ((red (p.val ^ r)).map (right W (simplices he D)))
    ((red (p.val ^ r)).map (left W (simplices he D))) h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
