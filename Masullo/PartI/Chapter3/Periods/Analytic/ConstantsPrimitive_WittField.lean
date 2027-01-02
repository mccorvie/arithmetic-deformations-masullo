module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittScalars

/-!
# The first Witt coordinate in the fraction field

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
An element dividing a power of the chosen parameter gives a uniform
presentation of each fraction with a power denominator.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TauCeti

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [CharP O p] [PerfectRing O p]

local notation "W" => WittVector p O
local notation "A" => (ULift W : Type 1)
local notation "τ" => WittVector.teichmuller p

variable [IsDomain O]

local notation "K" => FractionRing O
local notation "r" => reduction (p := p) O

/-- The map from the coefficient ring to the field obtained by first reducing
modulo p and then inverting a nonzero nonunit in a rank-one valuation ring. -/
@[expose] def fieldReduction : A →+* K :=
  (algebraMap O K).comp r

theorem fieldReduction_tau (x : O) :
    fieldReduction (p := p) O (ULift.up (τ x)) = algebraMap O K x := by
  rw [fieldReduction, RingHom.comp_apply, reduction_tau]

theorem fieldReduction_kernel (a : A) (ha : fieldReduction (p := p) O a = 0) :
    (p : A) ∣ a := by
  apply reduction_kernel O
  exact IsFractionRing.injective O K (ha.trans (map_zero _).symm)

theorem fieldReduction_ne (x : O) (hx : x ≠ 0) :
    fieldReduction (p := p) O (ULift.up (τ x)) ≠ 0 := by
  rw [fieldReduction_tau]
  exact fun h => hx (IsFractionRing.injective O K (h.trans (map_zero _).symm))

/-- Clear the denominator in an arbitrary fraction by a power of a given
nonzero nonunit, and lift the numerator by a Teichmüller representative. -/
theorem fieldReduction_denominator (s : O) (h : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n)
    (z : K) : ∃ (n : ℕ) (a : A),
      fieldReduction O a = fieldReduction (p := p) O (ULift.up (τ s)) ^ n * z := by
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective O z
  have h₀ := nonZeroDivisors.ne_zero hy
  obtain ⟨n,b,hb⟩ := h y h₀
  have he : algebraMap O K y ≠ 0 := by
    exact fun h' => h₀ (IsFractionRing.injective O K (h'.trans (map_zero _).symm))
  refine ⟨n, ULift.up (τ (b*x)), ?_⟩
  rw [fieldReduction_tau, fieldReduction_tau, ← map_pow, hb, map_mul, map_mul,
    mul_comm (algebraMap O K y), mul_assoc, mul_div_cancel₀ _ he]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
