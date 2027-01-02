module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericComparison

/-!
# The étale side up to the first lost equality

Complete, Theorem II.3.8.4.1, p. 211. On the site of marked tests the integral constants of the tilt map to
the generic cochains by `GenericZero.lift` and to the completed Frobenius fibre by
`ResidueFibre.restriction`. The theorem `GenericZero.common` completes this span to a commutative square.

At every precision we construct the comparison of the two reductions explicitly from this span. It is the
only isomorphism under the constants, it commutes with all maps of coefficients, and every common target
with the commutative square induces it.

The next theorem, `GenericZero.presentation`, takes and returns only the existence of a common target,
through `GenericZero.recovery_iff`. The commutative square is not part of its conclusion, so the
compatibility of the constants is lost in passing from `common` to `presentation`. We do not assert the
compatibility after that step.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyIntegral

open CategoryTheory CategoryTheory.Limits TauCeti
open Masullo.ADIV.PrimeComparison
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Masullo.ADIV.PrimeComparison.FiniteFixed

universe u

section Abstract

variable {p : ℕ} {K A B : DerivedCategory AddCommGrpCat.{u}} {a : K ⟶ A} {b : K ⟶ B}

/-- A common target that completes a span to a commutative square gives a comparison under the source
of the span. -/
theorem reduction_under (w : CommonTarget p A B) (h : a ≫ w.left = b ≫ w.right) (r : ℕ) :
    (derivedReduction (p ^ r)).map a ≫ (w.reduction r).hom = (derivedReduction (p ^ r)).map b := by
  have := isIso_derivedReduction_pow w.right p w.right_iso r
  rw [← cancel_mono ((derivedReduction (p ^ r)).map w.right), CommonTarget.reduction, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, ← Functor.map_comp, ← Functor.map_comp, h]

/-- The comparison determined by a span of maps that are invertible at the given precision. -/
@[expose] def spanComparison (a : K ⟶ A) (b : K ⟶ B) (m : ℕ) (ha : IsIso ((derivedReduction m).map a))
    (hb : IsIso ((derivedReduction m).map b)) :
    (derivedReduction m).obj A ≅ (derivedReduction m).obj B :=
  (asIso ((derivedReduction m).map a)).symm ≪≫ asIso ((derivedReduction m).map b)

theorem spanComparison_under (m : ℕ) (ha : IsIso ((derivedReduction m).map a))
    (hb : IsIso ((derivedReduction m).map b)) :
    (derivedReduction m).map a ≫ (spanComparison a b m ha hb).hom = (derivedReduction m).map b :=
  IsIso.hom_inv_id_assoc _ _

/-- The comparison is the only map under the source of the span. -/
theorem spanComparison_unique (m : ℕ) (ha : IsIso ((derivedReduction m).map a))
    (hb : IsIso ((derivedReduction m).map b)) (c : (derivedReduction m).obj A ⟶ (derivedReduction m).obj B)
    (hc : (derivedReduction m).map a ≫ c = (derivedReduction m).map b) :
    c = (spanComparison a b m ha hb).hom :=
  (cancel_epi ((derivedReduction m).map a)).mp (hc.trans (spanComparison_under m ha hb).symm)

/-- The comparison commutes with the maps of coefficients. -/
theorem spanComparison_coefficients {m n c d : ℕ} (h : m * d = c * n)
    (ha : IsIso ((derivedReduction m).map a)) (hb : IsIso ((derivedReduction m).map b))
    (ha' : IsIso ((derivedReduction n).map a)) (hb' : IsIso ((derivedReduction n).map b)) :
    (derivedCoefficientMap h).app A ≫ (spanComparison a b n ha' hb').hom =
      (spanComparison a b m ha hb).hom ≫ (derivedCoefficientMap h).app B := by
  rw [← cancel_epi ((derivedReduction m).map a), ← Category.assoc, ← Category.assoc,
    spanComparison_under, (derivedCoefficientMap h).naturality a, Category.assoc, spanComparison_under,
    (derivedCoefficientMap h).naturality b]

end Abstract

section Marked

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) (B : CommAlgCat.{u} (T ⧸ P.ideal)) {e : T}

/-- The explicit comparison, modulo `pʳ`, of the sections of the generic cochains with the completed
Frobenius fibre on the site of marked tests. -/
@[expose] def markedComparison (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (derivedReduction (p.val ^ r)).obj (GenericZero.sections p B) ≅
      (derivedReduction (p.val ^ r)).obj (ResidueFibre.fixed p B e) :=
  spanComparison (GenericZero.lift he) (ResidueFibre.restriction p B e) _
    (GenericZero.lift_pow P he hp r) (ResidueFibre.restriction_pow P he hp r)

/-- The explicit comparison is compatible with the two maps out of the constants of the tilt. -/
theorem markedComparison_constants (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    (derivedReduction (p.val ^ r)).map (GenericZero.lift he) ≫ (markedComparison P B he hp r).hom =
      (derivedReduction (p.val ^ r)).map (ResidueFibre.restriction p B e) :=
  spanComparison_under _ _ _

/-- The explicit comparison commutes with all maps of coefficients, in particular with the reduction
from `pʳ⁺¹` to `pʳ`. -/
theorem markedComparison_coefficients (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {s r c d : ℕ} (h : p.val ^ s * d = c * p.val ^ r) :
    (derivedCoefficientMap h).app (GenericZero.sections p B) ≫ (markedComparison P B he hp r).hom =
      (markedComparison P B he hp s).hom ≫ (derivedCoefficientMap h).app (ResidueFibre.fixed p B e) :=
  spanComparison_coefficients h _ _ _ _

/-- Every common target with the commutative square of `GenericZero.common` induces the explicit
comparison at every precision. -/
theorem reduction_eq_markedComparison (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (w : CommonTarget p.val (GenericZero.sections p B) (ResidueFibre.fixed p B e))
    (h : GenericZero.lift he ≫ w.left = ResidueFibre.restriction p B e ≫ w.right) (r : ℕ) :
    w.reduction r = markedComparison P B he hp r :=
  Iso.ext (spanComparison_unique _ _ _ _ (reduction_under w h r))

/-- Used for Complete, Theorem II.3.8.4.1, p. 211. There is an integral common target that induces the
explicit comparison at all precisions simultaneously. This is the last statement on the étale side in which
the maps out of the constants are recorded. -/
theorem exists_common_markedComparison (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    ∃ w : CommonTarget p.val (GenericZero.sections p B) (ResidueFibre.fixed p B e),
      GenericZero.lift he ≫ w.left = ResidueFibre.restriction p B e ≫ w.right ∧
        ∀ r, w.reduction r = markedComparison P B he hp r := by
  obtain ⟨w, hw⟩ := GenericZero.common (B := B) P he hp
  exact ⟨w, hw, reduction_eq_markedComparison P B he hp w hw⟩

end Marked

end Masullo.Foundations.PrismaticSite.NearbyIntegral
