module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsCompletion_Fibre
public import Masullo.PartII.Chapter1.Adams.DivisionsExact
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.QuotSMulTop

/-!
# Regularity along the closed fibre

Paper: Complete Theorem II.3.6.4.1, p. 197. Flatness of the first reduction suffices for regularity of p on all powers.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A]

open RingTheory.Sequence

/-- An element regular modulo the divisor acts regularly at every infinitesimal order. -/
theorem powers {M : Type*} [AddCommGroup M] [Module A M] (I : Ideal A) (p : A)
    (hI : I = ⊥ ∨ ∃ h : A, IsSMulRegular M h ∧ I = Ideal.span {h})
    (hp : IsSMulRegular (M ⧸ (I • ⊤ : Submodule A M)) p) (n : ℕ) :
    IsSMulRegular (M ⧸ (I ^ n • ⊤ : Submodule A M)) p := by
  cases n with
  | zero =>
    rw [pow_zero, one_smul, isSMulRegular_quotient_iff_mem_of_smul_mem]
    exact fun _ _ => Submodule.mem_top
  | succ n =>
    rcases hI with rfl | ⟨h,hh,rfl⟩
    · rwa [← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero _)]
    · rw [Submodule.ideal_span_singleton_smul] at hp
      have hr : IsWeaklyRegular M [h,p] := by
        rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
        exact ⟨hh,hp⟩
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      simpa only [pow_one] using hr.isSMulRegular_quotSMulTop_pow (n+1) 1

/-- Flatness of the special fibre transports regularity of a rational prime. -/
theorem regular_fibre {F : Type*} [CommRing F] [Algebra A F] (I : Ideal A) (p : Nat.Primes)
    (h : Module.Flat ℤ (A ⧸ I))
    (hF : (Ideal.quotientMap (I.map (algebraMap A F)) (algebraMap A F) Ideal.le_comap_map).Flat) :
    IsSMulRegular (F ⧸ (I • ⊤ : Submodule A F)) (p.val : A) := by
  let J := I.map (algebraMap A F)
  let c := Ideal.quotientMap J (algebraMap A F) Ideal.le_comap_map
  have hp : IsSMulRegular ℤ (p.val : ℤ) :=
    (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero)).isSMulRegular
  have hpI : IsSMulRegular (A ⧸ I) (p.val : A ⧸ I) := by
    simpa only [map_natCast] using (hp.of_flat (S := A ⧸ I))
  have hpJ : IsSMulRegular (F ⧸ J) (p.val : F ⧸ J) := by
    let := c.toAlgebra
    have : Module.Flat (A ⧸ I) (F ⧸ J) := hF
    simpa only [map_natCast] using (hpI.of_flat (S := F ⧸ J))
  rw [Ideal.smul_top_eq_map]
  apply ((Submodule.Quotient.restrictScalarsEquiv A J).isSMulRegular_congr _).mpr
  simpa only [IsSMulRegular, Nat.cast_smul_eq_nsmul] using hpJ

end Masullo.ADIV.AllOrders.AdamsCompletion
