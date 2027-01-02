module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeMapInjective
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeFractions
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LocalizedDimension
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LangDescent

/-!
# Artin–Schreier surjectivity on the generic fibre

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A finite approximation in one degree suffices for surjectivity in that
degree. This will remove the image of the preceding connecting map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TauCeti

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [CharP O p] [PerfectRing O p]

local notation "W" => WittVector p O
local notation "A" => (ULift W : Type 1)
local notation "τ" => WittVector.teichmuller p

open scoped TensorProduct

variable [IsDomain O]
local notation "K" => FractionRing O
local notation "π" => fieldReduction (p := p) O
local notation "ι" => toGeneric (O := O) K

variable {Y : Type 1} [AddCommGroup Y] [Module (ULift.{1} (WittVector p O)) Y]


theorem prime_finite (s : O) (hs : s ≠ 0)
    (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n) (hy : ∀ y : Y, p • y = 0)
    (hf : finiteApproximation (ULift.up (τ s) : A) Y) :
    let _ := primeModule O Y hy
    FiniteDimensional K (K ⊗[O] Y) := by
  let _ := primeModule O Y hy
  exact finite_localized π (toGeneric (O := O) (Y := Y) K).toAddMonoidHom _ (fieldReduction_ne O s hs)
    (prime_smul O hy) (prime_clear O hy s hd) hf

/-- The additive operator on the generic fibre is surjective. -/
theorem prime_sub_surjective [IsAlgClosed (FractionRing O)] (s : O) (hs : s ≠ 0)
    (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n) (hy : ∀ y : Y, p • y = 0)
    (hf : finiteApproximation (ULift.up (τ s) : A) Y)
    (F : Y →+ Y) (hF : Function.Injective F)
    (h : ∀ (a : A) y, F (a • y) = wittPhi O a • F y) :
    let _ := primeModule O Y hy
    Function.Surjective (fun v : K ⊗[O] Y =>
      genericFrobenius K (primeFrobenius O Y hy F h) v - v) := by
  let _ := primeModule O Y hy
  have : FiniteDimensional K (K ⊗[O] Y) := prime_finite O s hs hd hy hf
  exact sub_surjective p _ (genericFrobenius_injective K s hs hd
    (primeFrobenius O Y hy F h) hF)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
