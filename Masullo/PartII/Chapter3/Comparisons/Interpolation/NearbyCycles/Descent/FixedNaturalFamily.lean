module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalFunctor

/-! Complete II.3.8.4.1, p. 211. The natural isomorphism and units on a family of smooth affines. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open Coherent ArtinSchreier
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} {C : Type*} [Category* C]
    (A : C ⥤ CommAlgCat.{u} (T ⧸ P.ideal)) [∀ i, Algebra.Smooth (T ⧸ P.ideal) (A.obj i)]
    (D : ∀ i, RelativeCech p (A.obj i)) (L : ∀ i, RelativeLaurent (D i) e)
local notation "red" => FiniteFixed.derivedReduction

/-- Marked fixed sections on any family of smooth affine presentations. -/
@[expose] def markedValues (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    C ⥤ DerivedCategory AddCommGrpCat.{u+1} where
  obj i := (red (p.val ^ r)).obj (ResidueFibre.fixed p (A.obj i) e)
  map {i j} f := markedRestriction P (A.map f) (D j) he hp r
  map_id i := by
    rw [CategoryTheory.Functor.map_id]
    exact markedRestriction_id P he hb hp (L i) r
  map_comp {i j k} f g := by
    rw [Functor.map_comp]
    exact (markedRestriction_comp P _ _ he hb hp (L i) (L j) (L k) r).symm

/-- The finite affine formula with maps induced by actual lifts of
the algebra homomorphisms. -/
@[expose] def affineValues (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    C ⥤ DerivedCategory AddCommGrpCat.{u+1} where
  obj i := value (L i).frob (p.val ^ r)
  map {i j} f := valueMap _ _ _ (laurent_comm (A.map f)
    (chartLift (A.map f) (D i) (D j)) (L i) (L j)) (p.val ^ r)
  map_id i := by
    apply (cancel_epi (affine P he hb hp (L i) r).hom).mp
    rw [← affine_natural P he hb hp, CategoryTheory.Functor.map_id,
      markedRestriction_id P he hb hp (L i), id_comp, comp_id]
  map_comp {i j k} f g := by
    apply (cancel_epi (affine P he hb hp (L i) r).hom).mp
    rw [← affine_natural P he hb hp, ← assoc, ← affine_natural P he hb hp, assoc,
      ← affine_natural P he hb hp, ← assoc, markedRestriction_comp P _ _ he hb hp (L i) (L j) (L k),
      Functor.map_comp]

/-- Paper: Complete II.3.8.4.1, p. 211. The fixed-side comparison
is natural on smooth affine charts with their Laurent data. -/
@[expose] def affineNatIso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    markedValues P A D L he hb hp r ≅ affineValues P A D L he hb hp r :=
  NatIso.ofComponents (fun i ↦ affine P he hb hp (L i) r) fun {i j} f ↦
    affine_natural P he hb hp (A.map f) (chartLift _ (D i) (D j)) (L i) (L j) r

/-- Laurent units as a natural section of the finite formula. -/
def affineUnits (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (Functor.const C).obj ((red (p.val ^ r)).obj scalar.{u}) ⟶ affineValues P A D L he hb hp r where
  app i := valueOne (L i).frob (p.val ^ r)
  naturality i j f := (id_comp _).trans (valueMap_one _ _ _ (laurent_comm (A.map f)
    (chartLift _ (D i) (D j)) (L i) (L j)) _).symm

/-- Compatible families of units viewed in the marked sheaf fibre. -/
def markedUnits (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (Functor.const C).obj ((red (p.val ^ r)).obj scalar.{u}) ⟶ markedValues P A D L he hb hp r where
  app i := (red (p.val ^ r)).map (markedOne (model p (A.obj i) e))
  naturality i j f := (id_comp _).trans
    (markedRestriction_one P (A.map f) he hp (L i) (L j) _ _ r).symm

theorem affineNatIso_one (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    markedUnits P A D L he hb hp r ≫ (affineNatIso P A D L he hb hp r).hom =
      affineUnits P A D L he hb hp r :=
  NatTrans.ext (funext fun i ↦ affine_one P he hb hp (L i) r (model p (A.obj i) e))


/-- Every pair of compatible scalar maps gives a transformation of the marked values. -/
def markedTransition (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    markedValues P A D L he hb hp s ⟶ markedValues P A D L he hb hp r where
  app i := (derivedCoefficientMap h).app (ResidueFibre.fixed p (A.obj i) e)
  naturality i j f := (marked_coefficients P (A.map f) he (D i) (D j) hp h).symm

/-- The corresponding natural transformation of finite fixed fibres. -/
def affineTransition (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    affineValues P A D L he hb hp s ⟶ affineValues P A D L he hb hp r :=
  (affineNatIso P A D L he hb hp s).inv ≫ markedTransition P A D L he hb hp h ≫
    (affineNatIso P A D L he hb hp r).hom

theorem affineTransition_app (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) (i : C) :
    (affineTransition P A D L he hb hp h).app i =
      FiniteFixed.lift.map (finiteCoefficient (cochains.map (L i).frob) h) :=
  (Iso.inv_comp_eq (affine P he hb hp (L i) s)).mpr (affine_coefficients P he hb hp (L i) h)

theorem affineNatIso_coefficients (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    markedTransition P A D L he hb hp h ≫ (affineNatIso P A D L he hb hp r).hom =
      (affineNatIso P A D L he hb hp s).hom ≫ affineTransition P A D L he hb hp h := by
  rw [affineTransition, Iso.hom_inv_id_assoc]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
