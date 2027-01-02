module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalPreserve

/-! Complete II.3.8.4.1, p. 211. The completed complex in the original recovery statement. -/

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


/-- The cone on the diagram endomorphism is literally the original completed complex. -/
theorem completed_eq (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    diagramFixed e (simplices he D) = Q.obj (completedFixed p (Reflection.action he D)) := rfl

/-- The integral arrow, written with the input type of FixedRecovery.common. -/
def completedRecovery (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    Q.obj (completedFixed p (Reflection.action he D)) ⟶ ResidueFibre.fixed p R e :=
  eqToHom (completed_eq he D).symm ≫ recovery he D

/-- The Laurent cocycle on the completed complex. -/
def completedOne (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    scalar.{u} ⟶ Q.obj (completedFixed p (Reflection.action he D)) :=
  diagramOne e (simplices he D) ≫ eqToHom (completed_eq he D)

theorem completedRecovery_one (he : H = Ideal.span {e}) (D : RelativeCech p R) (W : Model p R e) :
    completedOne he D ≫ completedRecovery he D = markedOne W := by
  unfold completedOne completedRecovery
  erw [assoc, (eqToIso (completed_eq he D)).hom_inv_id_assoc]
  exact recovery_one he D W

section
variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

theorem completedRecovery_iso (he : P.ideal = Ideal.span {e}) (D : RelativeCech p B)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ r)).map (completedRecovery he D)) := by
  rw [completedRecovery, Functor.map_comp]
  exact IsIso.comp_isIso' (by infer_instance) (isIso_derivedReduction_pow _ _ (recovery_mod P he D hp) r)
end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
