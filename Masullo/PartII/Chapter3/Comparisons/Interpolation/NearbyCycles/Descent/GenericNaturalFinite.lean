module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNaturalChange
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNaturalUnit

/-! Complete II.3.8.4.1, p. 211. Restrictions and constant classes at every
precision. The map of marked values is characterized by its square with the affine map. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural

open CategoryTheory Limits Opposite
open TauCeti (Prism DeltaRing)
open PrimeComparison PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
universe u

open DerivedCategory
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B C D : CommAlgCat.{u} (T ⧸ P.ideal)}

local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)
local notation:max "cmp" A:arg => GenericUnit.comparison p A
local notation:max "src" A:arg => DerivedCategory.Q.obj (GenericUnit.affine p A)
local notation:max "tgt" A:arg => GenericZero.sections p A

/-- The actual affine comparison reduced modulo a power of p. -/
@[expose] def comparison (B : CommAlgCat.{u} (T ⧸ P.ideal))
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (red r).obj (src B) ≅ (red r).obj (tgt B) :=
  have := comparison_isIso P B hp r
  asIso ((red r).map (cmp B))

/-- Restrict generic sections on perfect marked tests. -/
@[expose] def restriction (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : B ⟶ C) (r : ℕ) : (red r).obj (tgt B) ⟶ (red r).obj (tgt C) :=
  (comparison P B hp r).inv ≫ (red r).map (affineMap P f) ≫ (comparison P C hp r).hom

theorem comparison_natural (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : B ⟶ C) (r : ℕ) :
    (red r).map (cmp B) ≫ restriction P hp f r =
      (red r).map (affineMap P f) ≫ (red r).map (cmp C) :=
  (comparison P B hp r).hom_inv_id_assoc _

theorem restriction_unique (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : B ⟶ C) (r : ℕ) (g : (red r).obj (tgt B) ⟶ (red r).obj (tgt C))
    (h : (red r).map (cmp B) ≫ g = (red r).map (affineMap P f) ≫ (red r).map (cmp C)) :
    g = restriction P hp f r :=
  (cancel_epi (comparison P B hp r).hom).mp (h.trans (comparison_natural P hp f r).symm)

/-- For every resolution the integral change of markings induces precisely this restriction. -/
theorem change_reduction (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}
    [∀ n, Injective (I.X n)] (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t)
    (f : B ⟶ C) (r : ℕ) :
    (red r).map (change P hp t ht f) = restriction P hp f r := by
  apply restriction_unique
  erw [← Functor.map_comp, ← Functor.map_comp, natural P hp t ht]

theorem restriction_id (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    restriction P hp (𝟙 B) r = 𝟙 _ := by
  symm
  apply restriction_unique
  erw [affineMap_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

theorem restriction_comp (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : B ⟶ C) (g : C ⟶ D) (r : ℕ) :
    restriction P hp (f ≫ g) r = restriction P hp f r ≫ restriction P hp g r := by
  symm
  apply restriction_unique
  rw [← Category.assoc, comparison_natural, Category.assoc, comparison_natural,
    affineMap_comp P f g, Functor.map_comp, Category.assoc]

theorem comparison_coefficients {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    (derivedCoefficientMap h).app (src B) ≫ (red r).map (cmp B) =
      (red s).map (cmp B) ≫ (derivedCoefficientMap h).app (tgt B) :=
  ((derivedCoefficientMap h).naturality (cmp B)).symm

theorem restriction_coefficients (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : B ⟶ C) {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    (derivedCoefficientMap h).app (tgt B) ≫ restriction P hp f r =
      restriction P hp f s ≫ (derivedCoefficientMap h).app (tgt C) := by
  obtain ⟨I, hi, t, ht⟩ := ArcResolution.exists_injective.{u} p.val
  erw [← change_reduction P hp t ht, ← change_reduction P hp t ht]
  exact ((derivedCoefficientMap h).naturality _).symm

theorem comparison_unit (r : ℕ) :
    (red r).map (Q.map ((one p.val).app (CommRingCat.of B))) ≫ (red r).map (cmp B) =
      (red r).map (markedOne p B) := by
  erw [← Functor.map_comp, comparison_one]

theorem affineMap_one (f : B ⟶ C) :
    Q.map ((one p.val).app (CommRingCat.of B)) ≫ affineMap P f =
      Q.map ((one p.val).app (CommRingCat.of C)) := by
  have h := (one p.val).naturality (CommRingCat.ofHom f.hom.toRingHom)
  change 𝟙 _ ≫ _ = _ at h
  erw [Category.id_comp] at h
  erw [affineMap, ← Functor.map_comp, ← h]
  rfl

theorem restriction_one (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (f : B ⟶ C) (r : ℕ) :
    (red r).map (markedOne p B) ≫ restriction P hp f r = (red r).map (markedOne p C) := by
  erw [← comparison_unit P (B := B), Category.assoc, comparison_natural,
    ← Category.assoc, ← Functor.map_comp, affineMap_one, comparison_unit]

section Constants
variable {e : T}

/-- The induced map on the reduced tilted constants, specified under the actual lift. -/
@[expose] def constantsMap (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (f : B ⟶ C) (r : ℕ) :
    (red r).obj (ResidueFibre.constants p B e) ⟶ (red r).obj (ResidueFibre.constants p C e) :=
  have := GenericZero.lift_pow (B := C) P he hp r
  (red r).map (GenericZero.lift he) ≫ restriction P hp f r ≫ inv ((red r).map (GenericZero.lift he))

theorem constantsMap_lift (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (f : B ⟶ C) (r : ℕ) :
    constantsMap P he hp f r ≫ (red r).map (GenericZero.lift he) =
      (red r).map (GenericZero.lift he) ≫ restriction P hp f r := by
  have := GenericZero.lift_pow (B := C) P he hp r
  erw [constantsMap, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem constantsMap_coefficients (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (f : B ⟶ C)
    {s r a b : ℕ} (h : p.val ^ s * b = a * p.val ^ r) :
    (derivedCoefficientMap h).app (ResidueFibre.constants p B e) ≫ constantsMap P he hp f r =
      constantsMap P he hp f s ≫ (derivedCoefficientMap h).app (ResidueFibre.constants p C e) := by
  have := GenericZero.lift_pow (B := C) P he hp r
  apply (cancel_mono ((red r).map (GenericZero.lift (p := p) (R := C) he))).mp
  erw [Category.assoc, constantsMap_lift, ← Category.assoc, ← (derivedCoefficientMap h).naturality,
    Category.assoc, restriction_coefficients, Category.assoc (constantsMap P he hp f s),
    ← (derivedCoefficientMap h).naturality, ← Category.assoc (constantsMap P he hp f s),
    constantsMap_lift]
  exact (Category.assoc _ _ _).symm

end Constants

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural
