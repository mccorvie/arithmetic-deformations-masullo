module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeScalars
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeLocalization

/-!
# Clearing powers of lifted Teichmüller elements

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the first-coordinate action to apply honest localization to Witt modules
killed by p.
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


theorem prime_smul (hy : ∀ y : Y, p • y = 0) (a : A) (y : Y) :
    let _ := primeModule O Y hy
    ι (a • y) = π a • ι y := by
  let _ := primeModule O Y hy
  have h : reduction O a • y = a • y := reduction_smul O Y hy a y
  exact (congrArg ι h.symm).trans (toGeneric_smul K _ y)

theorem prime_clear (hy : ∀ y : Y, p • y = 0) (s : O)
    (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n) :
    let _ := primeModule O Y hy
    ∀ v : K ⊗[O] Y, ∃ (n : ℕ) (y : Y), ι y = π (ULift.up (τ s)) ^ n • v := by
  let _ := primeModule O Y hy
  intro _ v
  rw [fieldReduction_tau]
  exact toGeneric_clear K s hd v

theorem prime_torsion (hy : ∀ y : Y, p • y = 0) (s : O)
    (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n) :
    let _ := primeModule O Y hy
    ∀ y : Y, ι y = 0 → ∃ n : ℕ, (ULift.up (τ s) : A) ^ n • y = 0 := by
  let _ := primeModule O Y hy
  intro _ y h
  obtain ⟨n,hn⟩ := toGeneric_torsion K s hd y h
  refine ⟨n,?_⟩
  change (ULift.up (τ (s ^ n)) : A) • y = 0 at hn
  rw [map_pow] at hn
  exact hn

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
