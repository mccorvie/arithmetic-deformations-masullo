module

public import Mathlib.RingTheory.WittVector.Complete
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FixedComparison

/-!
# The prime quotient of the coefficient ring

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use Witt Frobenius and the first coefficient on the lifted period ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TauCeti

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [CharP O p] [PerfectRing O p]

local notation "W" => WittVector p O
local notation "A" => (ULift W : Type 1)
local notation "τ" => WittVector.teichmuller p

/-- Reduction of the large scalar ring to the first Witt coordinate. -/
@[expose] def reduction : A →+* O :=
  WittVector.constantCoeff.comp ULift.ringEquiv.toRingHom

/-- Witt Frobenius on the large scalar ring. -/
@[expose] def wittPhi : A →+* A :=
  ULift.ringEquiv.symm.toRingHom.comp
    (WittVector.frobenius.comp ULift.ringEquiv.toRingHom)

/-- The lifted Witt Frobenius is bijective. -/
theorem wittPhi_bijective : Function.Bijective (wittPhi (p := p) O) := by
  exact ULift.ringEquiv.symm.bijective.comp
    ((WittVector.frobenius_bijective p O).comp ULift.ringEquiv.bijective)

theorem reduction_tau (x : O) : reduction (p := p) O (ULift.up (τ x)) = x :=
  WittVector.teichmuller_coeff_zero p x

theorem wittPhi_tau (x : O) :
    wittPhi (p := p) O (ULift.up (τ x)) = (ULift.up (τ x) : A) ^ p := by
  apply ULift.ext
  change WittVector.frobenius (τ x) = (τ x) ^ p
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller,
    frobenius_def, map_pow]

theorem reduction_kernel (a : A) (ha : reduction (p := p) O a = 0) : (p : A) ∣ a := by
  have h : a.down ∈ RingHom.ker WittVector.constantCoeff := ha
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at h
  obtain ⟨b,hb⟩ := h
  exact ⟨ULift.up b, ULift.ext hb⟩

theorem reduction_phi (a : A) :
    reduction (p := p) O (wittPhi (p := p) O a) = reduction (p := p) O a ^ p := by
  change (WittVector.frobenius a.down).coeff 0 = a.down.coeff 0 ^ p
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_coeff, frobenius_def]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
