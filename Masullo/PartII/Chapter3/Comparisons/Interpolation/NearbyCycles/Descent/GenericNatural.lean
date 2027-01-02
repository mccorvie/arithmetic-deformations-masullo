module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNaturalFinite
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Crystalline

/-! Complete II.3.8.4.1, p. 211. The affine étale end of the comparison.
Use one integral arrow to marked sections at all precisions. The small-site maps
are written in the simultaneous big-site cochain model via `Generic.finiteIso`. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural

open CategoryTheory Limits Opposite
open TauCeti (Prism DeltaRing)
open PrimeComparison PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
universe u

local notation "N" => ComplexShape.embeddingUpNat

open DerivedCategory AlgebraicGeometry EtaleCoefficients
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B C D : CommAlgCat.{u} (T ⧸ P.ideal)}

local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)
local notation:max "cmp" A:arg => GenericUnit.comparison p A
local notation:max "src" A:arg => DerivedCategory.Q.obj (GenericUnit.affine p A)
local notation:max "tgt" A:arg => GenericZero.sections p A

/-- The scheme on the left side of the affine formula. -/
@[expose] def fibre (q : ℕ) (A : CommRingCat.{u}) : Scheme.{u} :=
  let W := AdicCompletion (Ideal.span {(q : A)}) A
  Spec (CommRingCat.of (Localization.Away (q : W)))

local notation:max "η" A:arg => fibre (Subtype.val p) (CommRingCat.of A)
local notation:max "valAt" A:arg r:arg => value (η A) ((Subtype.val p) ^ r)
local notation:max "big" A:arg => Generic.integralIso (Subtype.val p) (CommRingCat.of A)
local notation:max "fin" A:arg r:arg => Generic.finiteIso (Subtype.val p) ((Subtype.val p) ^ r)
  (CommRingCat.of A)

section
variable (B)

/-- The integral arrow from small étale sections. -/
@[expose] def integral : integralSections (η B) ⟶ tgt B :=
  (big B).inv ≫ cmp B

theorem integral_isIso (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    IsIso ((red r).map (integral P B)) := by
  erw [integral, Functor.map_comp]
  let j := ((red r).mapIso (big B)).symm ≪≫ comparison P B hp r
  exact inferInstanceAs (IsIso j.hom)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The specified isomorphism from
the affine étale value with finite coefficients to reduced generic sections on tests. -/
@[expose] def etaleComparison (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    valAt B r ≅ (red r).obj (tgt B) :=
  (fin B r).symm ≪≫ comparison P B hp r

theorem etaleComparison_integral (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (r : ℕ) :
    (integralReductionIso (η B) (p.val ^ r)).hom ≫ (etaleComparison P B hp r).hom =
      (red r).map (integral P B) := by
  change _ ≫ ((integralReductionIso (η B) (p.val ^ r)).inv ≫ (red r).map (big B).inv) ≫
    (red r).map (cmp B) = _
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  exact ((red r).map_comp (big B).inv (cmp B)).symm

/-- All changes of exponent agree with the actual maps of small étale coefficients. -/
theorem etaleComparison_transition (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r : ℕ} (h : r ≤ s) :
    transitionMap (η B) p.val h ≫ (etaleComparison P B hp r).hom =
      (etaleComparison P B hp s).hom ≫
        (derivedCoefficientMap (show p.val ^ s * 1 = p.val ^ (s - r) * p.val ^ r by
          rw [mul_one, ← pow_add, Nat.sub_add_cancel h])).app (tgt B) := by
  apply (cancel_epi (integralReductionIso (η B) (p.val ^ s)).hom).mp
  rw [← Category.assoc, ← integralReductionIso_transition, Category.assoc,
    etaleComparison_integral, ← Category.assoc, etaleComparison_integral]
  exact ((derivedCoefficientMap _).naturality (integral P B)).symm

theorem etaleComparison_step (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (r : ℕ) :
    transitionMap (η B) p.val (Nat.le_succ r) ≫ (etaleComparison P B hp r).hom =
      (etaleComparison P B hp (r + 1)).hom ≫
        (derivedCoefficientMap (adjacent_powers p.val r)).app (tgt B) := by
  have h := etaleComparison_transition P B hp (Nat.le_succ r)
  simpa only [show r.succ - r = 1 by omega, pow_one] using h

/-- The class of the integer one on the small site, represented using the big-site resolution. -/
@[expose] def etaleOne (r : ℕ) :
    (red r).obj (Q.obj (integers.extend N)) ⟶ valAt B r :=
  (red r).map (Q.map ((one p.val).app (CommRingCat.of B))) ≫ (fin B r).hom

theorem etaleComparison_one (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    etaleOne P B r ≫ (etaleComparison P B hp r).hom = (red r).map (markedOne p B) := by
  change (_ ≫ (fin B r).hom) ≫ (fin B r).inv ≫ (comparison P B hp r).hom = _
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  exact comparison_unit P r

/-- The classes of one form a compatible system for the étale transitions. -/
theorem etaleOne_transition (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r : ℕ} (h : r ≤ s) :
    etaleOne P B s ≫ transitionMap (η B) p.val h =
      (derivedCoefficientMap (show p.val ^ s * 1 = p.val ^ (s - r) * p.val ^ r by
        rw [mul_one, ← pow_add, Nat.sub_add_cancel h])).app (Q.obj (integers.extend N)) ≫
          etaleOne P B r := by
  apply (cancel_mono (etaleComparison P B hp r).hom).mp
  rw [Category.assoc, etaleComparison_transition, ← Category.assoc,
    etaleComparison_one, Category.assoc, etaleComparison_one]
  exact (derivedCoefficientMap _).naturality (markedOne p B)

/-- Empty generic fibres have zero marked values at all precisions. -/
theorem empty (h : IsEmpty (η B)) (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    IsZero (valAt B r) ∧ IsZero ((red r).obj (tgt B)) := by
  have hz := LaurentChart.sections_zero (η B) h (p.val ^ r)
  exact ⟨hz, hz.of_iso (etaleComparison P B hp r).symm⟩

end

/-- Pullback on small étale values computed by restriction of the big-site cochains. -/
@[expose] def etaleMap (f : B ⟶ C) (r : ℕ) : valAt B r ⟶ valAt C r :=
  (fin B r).inv ≫ (red r).map (affineMap P f) ≫ (fin C r).hom

theorem etaleComparison_natural (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : B ⟶ C) (r : ℕ) :
    etaleMap P f r ≫ (etaleComparison P C hp r).hom =
      (etaleComparison P B hp r).hom ≫ restriction P hp f r := by
  apply (cancel_epi (fin B r).hom).mp
  change (fin B r).hom ≫ ((fin B r).inv ≫ (red r).map (affineMap P f) ≫ (fin C r).hom) ≫
      (fin C r).inv ≫ (comparison P C hp r).hom =
    (fin B r).hom ≫ ((fin B r).inv ≫ (comparison P B hp r).hom) ≫ restriction P hp f r
  erw [Category.assoc (fin B r).inv, Iso.hom_inv_id_assoc, Category.assoc,
    Iso.hom_inv_id_assoc, Category.assoc (fin B r).inv, Iso.hom_inv_id_assoc]
  exact (comparison_natural P hp f r).symm

theorem etaleMap_one (f : B ⟶ C) (r : ℕ) :
    etaleOne P B r ≫ etaleMap P f r = etaleOne P C r := by
  erw [etaleOne, etaleMap, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← Functor.map_comp, affineMap_one]
  rfl

theorem etaleMap_id (r : ℕ) : etaleMap P (𝟙 B) r = 𝟙 _ := by
  erw [etaleMap, affineMap_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

section
private theorem transport_comp {V : Type*} [Category* V] {A B C U V₁ W : V}
    (j : A ≅ U) (k : B ≅ V₁) (l : C ≅ W) (f : A ⟶ B) (g : B ⟶ C) :
    j.inv ≫ (f ≫ g) ≫ l.hom = (j.inv ≫ f ≫ k.hom) ≫ k.inv ≫ g ≫ l.hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
end

theorem etaleMap_comp (f : B ⟶ C) (g : C ⟶ D) (r : ℕ) :
    etaleMap P (f ≫ g) r = etaleMap P f r ≫ etaleMap P g r := by
  erw [etaleMap, affineMap_comp P f g, (red r).map_comp (affineMap P f) (affineMap P g)]
  exact transport_comp (fin B r) (fin C r) (fin D r) _ _

theorem etaleMap_transition (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : B ⟶ C) {s r : ℕ} (h : r ≤ s) :
    transitionMap (η B) p.val h ≫ etaleMap P f r =
      etaleMap P f s ≫ transitionMap (η C) p.val h := by
  apply (cancel_mono (etaleComparison P C hp r).hom).mp
  rw [Category.assoc, etaleComparison_natural, ← Category.assoc, etaleComparison_transition,
    Category.assoc, restriction_coefficients, ← Category.assoc, ← etaleComparison_natural,
    Category.assoc, Category.assoc (etaleMap P f s), etaleComparison_transition]

/-- Compatibility with all coefficient maps represented by a commuting scalar square. -/
theorem etaleComparison_coefficients (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r)
    (g : AddCommGrpCat.of (ZMod (p.val ^ s)) ⟶ AddCommGrpCat.of (ZMod (p.val ^ r)))
    (hg : ∀ z : ℤ, g (z : ZMod (p.val ^ s)) = (((b : ℤ) * z : ℤ) : ZMod (p.val ^ r))) :
    (derivedSections (η B)).map
      ((constantSheaf (η B).smallEtaleTopology AddCommGrpCat.{u+1}).map
        (AddCommGrpCat.uliftFunctor.{u+1, 0}.map g)) ≫ (etaleComparison P B hp r).hom =
      (etaleComparison P B hp s).hom ≫ (derivedCoefficientMap h).app (tgt B) := by
  apply (cancel_epi (integralReductionIso (η B) (p.val ^ s)).hom).mp
  erw [← Category.assoc, ← integralReductionIso_naturality (η B) h g hg, Category.assoc,
    etaleComparison_integral, ← Category.assoc, etaleComparison_integral]
  exact ((derivedCoefficientMap h).naturality (integral P B)).symm

section
variable {e : T}

/-- The class on tilted constants specified by the image of one under the generic lift. -/
@[expose] def constantsOne (B : CommAlgCat.{u} (T ⧸ P.ideal)) (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (red r).obj (Q.obj (integers.extend N)) ⟶ (red r).obj (ResidueFibre.constants p B e) :=
  have := GenericZero.lift_pow (B := B) P he hp r
  (red r).map (markedOne p B) ≫ inv ((red r).map (GenericZero.lift he))

theorem constantsOne_lift (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    constantsOne P B he hp r ≫ (red r).map (GenericZero.lift he) = (red r).map (markedOne p B) := by
  have := GenericZero.lift_pow (B := B) P he hp r
  erw [constantsOne, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem constantsMap_one (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (f : B ⟶ C) (r : ℕ) :
    constantsOne P B he hp r ≫ constantsMap P he hp f r = constantsOne P C he hp r := by
  have := GenericZero.lift_pow (B := C) P he hp r
  apply (cancel_mono ((red r).map (GenericZero.lift (p := p) (R := C) he))).mp
  rw [Category.assoc, constantsMap_lift, ← Category.assoc, constantsOne_lift, restriction_one,
    constantsOne_lift]

theorem constantsOne_coefficients (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    constantsOne P B he hp s ≫ (derivedCoefficientMap h).app (ResidueFibre.constants p B e) =
      (derivedCoefficientMap h).app (Q.obj (integers.extend N)) ≫ constantsOne P B he hp r := by
  have := GenericZero.lift_pow (B := B) P he hp r
  apply (cancel_mono ((red r).map (GenericZero.lift (p := p) (R := B) he))).mp
  rw [Category.assoc, ← (derivedCoefficientMap h).naturality, ← Category.assoc,
    constantsOne_lift, Category.assoc, constantsOne_lift]
  exact (derivedCoefficientMap h).naturality (markedOne p B)

/-- Compose with any marked comparison satisfying the square under tilted constants.
The resulting unit equation uses the actual restriction to the Frobenius fibre. -/
theorem under_constants (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ)
    (j : (red r).obj (tgt B) ≅ (red r).obj (ResidueFibre.fixed p B e))
    (hj : (red r).map (GenericZero.lift he) ≫ j.hom =
      (red r).map (ResidueFibre.restriction p B e)) :
    etaleOne P B r ≫ (etaleComparison P B hp r ≪≫ j).hom =
      constantsOne P B he hp r ≫ (red r).map (ResidueFibre.restriction p B e) := by
  rw [Iso.trans_hom, ← Category.assoc, etaleComparison_one, ← hj,
    ← Category.assoc, constantsOne_lift]

end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural
