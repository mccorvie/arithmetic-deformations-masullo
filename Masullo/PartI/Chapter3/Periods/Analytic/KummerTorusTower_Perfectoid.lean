module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Lattice
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Perfectoid_Imports

/-!
# Relative Frobenius on a torus with all p-power roots

BS Theorem 17.2, p. 118. The relative Frobenius calculation takes
place before completion, so only finite sums are involved.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open Ideal AddMonoidAlgebra TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] (M : Type) [AddCommMonoid M]
  {π : R}

local notation "S" => AddMonoidAlgebra R M
local notation "ι" => algebraMap R S

theorem constant_regular (h : π ∈ R⁰) : ι π ∈ S⁰ := by
  rw [← isRegular_iff_mem_nonZeroDivisors]
  exact TauCeti.AddMonoidAlgebra.isRegular_single_zero_iff.mpr
    (isRegular_iff_mem_nonZeroDivisors.mpr h)

theorem prime_regular (h : (p : R) ∈ R⁰) : (p : Torus(p, R, M)) ∈ (Torus(p, R, M))⁰ := by
  have h' := constant_regular M h
  rw [map_natCast, ← isRegular_iff_mem_nonZeroDivisors] at h'
  simpa only [map_natCast] using
    isRegular_iff_mem_nonZeroDivisors.mp h'.adicCompletion

theorem constant_pow (h : π ^ p = p) : (ι π) ^ p = p := by
  rw [← map_pow, h, map_natCast]

/-- Quotient by the p-th power of a constant, in coefficient coordinates. -/
def coeffPow (π : R) (p : ℕ) :
    (S ⧸ span {ι π ^ p}) ≃+* AddMonoidAlgebra (R ⧸ span {π ^ p}) M :=
  (quotEquivOfEq (by rw [map_pow])).trans (coeffQuot M (π ^ p))

theorem coeffPow_mk (π : R) (p : ℕ) (x : S) :
    coeffPow M π p (Ideal.Quotient.mk _ x) = mapRingHom M (Ideal.Quotient.mk _) x := by
  rw [coeffPow, RingEquiv.trans_apply, quotEquivOfEq_mk, coeffQuot_mk]

/-- Relative Frobenius scales the exponents by p and acts on the coefficients
by the relative Frobenius of the ground ring. -/
theorem relative_formula (h : π ^ p ∣ (p : R)) (h' : ι π ^ p ∣ (p : S))
    (e : M ≃+ M) (he : ∀ g, e g = p • g) (x : S ⧸ span {ι π}) :
    coeffPow M π p (frobeniusModPow p h' x) =
      domCongr (R ⧸ span {π ^ p}) _ e
        (mapRingHom M (frobeniusModPow p h) (coeffQuot M π x)) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single g r =>
    rw [frobeniusModPow_mk, coeffPow_mk, single_pow, mapRingHom_single, coeffQuot_mk,
      mapRingHom_single, mapRingHom_single, frobeniusModPow_mk, domCongr_single, he]

theorem relative_bijective (h : π ^ p ∣ (p : R)) (h' : ι π ^ p ∣ (p : S))
    (e : M ≃+ M) (he : ∀ g, e g = p • g)
    (hb : Function.Bijective (frobeniusModPow p h)) :
    Function.Bijective (frobeniusModPow p h') := by
  let b := RingEquiv.ofBijective (frobeniusModPow p h) hb
  let a := (coeffQuot M π).trans ((mapRingEquiv M b).trans
    (domCongr (R ⧸ span {π ^ p}) _ e).toRingEquiv)
  have eq : ⇑(frobeniusModPow p h') = ⇑(a.trans (coeffPow M π p).symm) := by
    funext x
    exact (coeffPow M π p).eq_symm_apply.mpr (relative_formula M h h' e he x)
  rw [eq]
  exact RingEquiv.bijective _

variable [IsDomain R] [IsAbsolutelyIntegrallyClosed R]

theorem coefficient_bijective (h : π ^ p ∣ (p : R)) :
    Function.Bijective (frobeniusModPow p h) := by
  refine ⟨(frobeniusModPow_injective_iff h).mpr fun _ =>
    (IsIntegrallyClosed.pow_dvd_pow_iff hp.out.ne_zero).mp,
    (frobeniusModPow_surjective_iff h).mpr fun x => ?_⟩
  obtain ⟨y, hy⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x hp.out.pos
  exact ⟨y, by rw [hy, sub_self]; exact dvd_zero _⟩

section

private theorem perfectoid_completion {A : Type} [CommRing A] {a : A}
    (ha : a ∈ A⁰) (h : a ^ p = p)
    (hb : Function.Bijective (frobeniusModPow p (dvd_of_eq h))) :
    IsIntegralPerfectoid p PComp(p, A) := by
  have := isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow ha (dvd_of_eq h) hb
  refine .of_ringEquiv (AdicCompletion.equivOfPowLe (I := span {a})
    (J := span {(p : A)}) ⟨p, ?_⟩ ⟨1, ?_⟩).toRingEquiv
  · rw [span_singleton_pow, h]
  · rw [pow_one, span_singleton_le_span_singleton]
    exact (dvd_pow_self _ hp.out.ne_zero).trans (dvd_of_eq h)

end

/-- Paper: BS Theorem 17.2, p. 118. The integral perfectoid ring of the
standard torus is the p-adic completion of the group algebra on ℤ[1/p]^d. -/
theorem integralPerfectoid (d : ℕ) (h0 : (p : R) ≠ 0) :
    IsIntegralPerfectoid p Torus(p, R, lattice p d) := by
  obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p : R) hp.out.pos
  have ha0 : a ≠ 0 := fun h => h0 (ha.symm.trans (by rw [h, zero_pow hp.out.ne_zero]))
  have h := constant_pow (lattice p d) ha
  have hb := relative_bijective (lattice p d) (dvd_of_eq ha) (dvd_of_eq h)
    (timesPrime p d) (timesPrime_apply p d) (coefficient_bijective (dvd_of_eq ha))
  exact perfectoid_completion
    (constant_regular (lattice p d) (mem_nonZeroDivisors_of_ne_zero ha0)) h hb

end Masullo.Foundations.PrismaticSite.KummerTorus
