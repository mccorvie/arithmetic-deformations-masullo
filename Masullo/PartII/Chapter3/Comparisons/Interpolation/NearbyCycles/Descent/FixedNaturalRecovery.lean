module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalChange

/-! Complete II.3.8.4.1, p. 211. Integral recovery and its coefficient transitions. -/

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

local notation "φ" => operator p R e

/-- Completed fixed points of any diagram of perfect marked tests. -/
@[expose] def diagramFixed (e : T)
    (S : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ) :=
  FixedRecovery.fixed ((alternatingCofaceMapComplex _).map (Functor.whiskerLeft S (operator p R e)))

/-- One resolution and one lift, used only to specify a representative. -/
def model (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T]
    (R : CommAlgCat.{u} (T ⧸ H)) (e : T) : Model p R e :=
  let I := InjectiveResolution.of ((presheafToSheaf (testTopology p R) _).obj
    (FixedRecovery.coefficients p R e))
  let g := (presheafToSheaf (testTopology p R) _).map (operator p R e)
  ⟨I, InjectiveResolution.desc g I I,
    congrArg (fun x ↦ x.f 0) (InjectiveResolution.desc_commutes g I I)⟩



/-- The integral comparison is a genuine arrow because descent for the resolution
already holds integrally. -/
@[expose] def recoverWith (he : H = Ideal.span {e}) (D : RelativeCech p R) (W : Model p R e) :
    diagramFixed e (simplices he D) ⟶ ResidueFibre.fixed p R e :=
  have := right_iso W he D
  left W (simplices he D) ≫ inv (right W (simplices he D))

theorem recoverWith_square (he : H = Ideal.span {e}) (D : RelativeCech p R) (W : Model p R e) :
    recoverWith he D W ≫ right W (simplices he D) = left W (simplices he D) := by
  have := right_iso W he D
  unfold recoverWith
  erw [assoc, IsIso.inv_hom_id, comp_id]

private theorem along (he : H = Ideal.span {e}) (D : RelativeCech p R) (W Z : Model p R e) (x : W.I.cocomplex ⟶ Z.I.cocomplex)
    (hx : W.I.ι ≫ x = Z.I.ι) (h : W.v.hom ≫ x = x ≫ Z.v.hom) :
    recoverWith he D W = recoverWith he D Z := by
  obtain ⟨y, hy, hz⟩ := refine_square W Z (simplices he D) x hx h
  have := right_iso Z he D
  apply (cancel_mono (right Z (simplices he D))).mp
  erw [recoverWith_square, ← hz, ← assoc, recoverWith_square, hy]

/-- Any two strict Frobenius lifts on any two injective resolutions give equal
integral arrows. -/
theorem independent (he : H = Ideal.span {e}) (D : RelativeCech p R) (W Z : Model p R e) : recoverWith he D W = recoverWith he D Z := by
  have : EssentiallySmall.{u+1} ((Reflection.tests p R).FullSubcategory)ᵒᵖ := inferInstance
  have : IsGrothendieckAbelian.{u+1} (Sheaf J AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u+1} J AddCommGrpCat.{u+1}
  obtain ⟨I, v, hv⟩ := refinement ((presheafToSheaf J _).map φ)
  let Y : Model p R e := ⟨I, v⟩
  obtain ⟨x, hx, ax⟩ := hv W.I W.v
  obtain ⟨y, hy, ay⟩ := hv Z.I Z.v
  exact (along he D W Y x hx ax).trans (along he D Z Y y hy ay).symm

/-- The specified integral map out of the completed fixed points. -/
@[expose] def recovery (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    diagramFixed e (simplices he D) ⟶ ResidueFibre.fixed p R e :=
  recoverWith he D (model p R e)

theorem recovery_square (he : H = Ideal.span {e}) (D : RelativeCech p R) (W : Model p R e) :
    recovery he D ≫ right W (simplices he D) = left W (simplices he D) := by
  rw [recovery, independent he D _ W]
  exact recoverWith_square he D W


/-- This square also applies when the second diagram is pulled back along an
algebra map. Its right edge is evaluation of the original compatible families. -/
theorem recovery_change (he : H = Ideal.span {e}) (D : RelativeCech p R) (W : Model p R e) {U : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ}
    (f : simplices he D ⟶ U) :
    recovery he D ≫ right W U = restrict f e ≫ left W U := by
  obtain ⟨y, hy, hz⟩ := change_square W f
  erw [← hz, ← assoc, recovery_square, hy]

section
variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

theorem recovery_mod (he : P.ideal = Ideal.span {e}) (D : RelativeCech p B)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    IsIso ((FiniteFixed.derivedReduction p.val).map (recovery he D)) := by
  have := right_iso (model p B e) he D
  have hl := left_iso P (model p B e) he hp (simplices he D)
  unfold recovery recoverWith
  erw [Functor.map_comp]
  exact IsIso.comp_isIso' hl (by infer_instance)

/-- The fixed half of the comparison, oriented from marked sections to the
affine formula, at every precision. -/
@[expose] def comparison (he : P.ideal = Ideal.span {e}) (D : RelativeCech p B)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (FiniteFixed.derivedReduction (p.val ^ r)).obj (ResidueFibre.fixed p B e) ≅
    (FiniteFixed.derivedReduction (p.val ^ r)).obj
      (diagramFixed e (simplices he D)) :=
  have := isIso_derivedReduction_pow _ _ (recovery_mod P he D hp) r
  (asIso ((FiniteFixed.derivedReduction (p.val ^ r)).map (recovery he D))).symm

theorem comparison_coefficients (he : P.ideal = Ideal.span {e}) (D : RelativeCech p B)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    (derivedCoefficientMap h).app (ResidueFibre.fixed p B e) ≫ (comparison P he D hp r).hom =
      (comparison P he D hp s).hom ≫ (derivedCoefficientMap h).app (diagramFixed e (simplices he D)) := by
  rw [← cancel_epi (comparison P he D hp s).inv, Iso.inv_hom_id_assoc,
    ← assoc, ← cancel_mono (comparison P he D hp r).inv, assoc, Iso.hom_inv_id, comp_id]
  exact (derivedCoefficientMap h).naturality (recovery he D)
end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
