module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeSurjectivity
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FixedComparison

/-!
# The length-one comparison from localized fixed points

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Feed the localized p-torsion module into the integral fixed-point criterion.
Teichmüller representatives transfer divisibility of powers from the tilt
to the Witt coefficient ring.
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

open CategoryTheory ModuleCat

variable [IsAlgClosed (FractionRing O)] {R : Type 1} [CommRing R]


theorem teich_dvd_pow (s x : O) (hx : ∃ k : ℕ, s ∣ x ^ k) :
    ∃ k : ℕ, (ULift.up (τ s) : A) ∣ (ULift.up (τ x) : A) ^ k := by
  obtain ⟨k,b,hb⟩ := hx
  refine ⟨k,ULift.up (τ b),?_⟩
  apply ULift.ext
  change (τ x) ^ k = τ s * τ b
  rw [← map_pow, hb, map_mul]

theorem prime_of_fixed {X : ModuleCat.{1} R} {Y : ModuleCat.{1} A} (f : R →+* A)
    (q : (extendScalars f).obj X ⟶ Y)
    (s : O) (hs : s ≠ 0)
    (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n) (hy : ∀ y : Y, p • y = 0)
    (hf : finiteApproximation (ULift.up (τ s) : A) Y)
    (F : Y →+ Y) (hF : Function.Injective F)
    (h : ∀ (a : A) y, F (a • y) = wittPhi O a • F y)
    (hfix : ∀ x, F (onConstants f q x) = onConstants f q x)
    (hin : let _ := primeModule O Y hy
           Function.Injective (fun x : X => ι (onConstants f q x)))
    (hlift : let _ := primeModule O Y hy
             ∀ v : K ⊗[O] Y, genericFrobenius K (primeFrobenius O Y hy F h) v = v →
               ∃ x, ι (onConstants f q x) = v)
    (x : O) (hx : ∃ k : ℕ, s ∣ x ^ k) : killsDefect (ULift.up (τ x) : A) q := by
  let _ := primeModule O Y hy
  let F₀ := primeFrobenius O Y hy F h
  exact almost_of_fixed f p q π (fieldReduction_kernel O) _
    (fieldReduction_ne O s hs) (fieldReduction_denominator O s hd)
    (toGeneric (O := O) (Y := Y) K).toAddMonoidHom (prime_smul O hy) (prime_clear O hy s hd)
    (prime_torsion O hy s hd) hf (wittPhi O) (wittPhi_bijective O).surjective
    F hF h hfix (genericFrobenius K F₀) (genericFrobenius_injective K s hs hd F₀ hF)
    (genericFrobenius_apply K F₀) hin hlift _ (wittPhi_tau O x) (teich_dvd_pow O s x hx)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
