module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PeriodParameter
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwistExact
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LocalKernel
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection

/-!
# Integral Artin–Schreier exactness over a site with local roots

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Detect the constants and compute the kernel after localization.
The equation defining the local surjectivity test remains integral.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AlmostCech
open Masullo.Complete.BettiLattices.FormalGluing
open AnalyticASRoot AnalyticCoker
open ConstantsArrow TauCeti TruncatedWittVector
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "F" => tiltedSheaf S Γ p.val
local notation "E" => ObjectProperty.FullSubcategory (objects S)
local notation "K" => (ULift (Ainf c) : Type 1)
local notation "B" => wittBase S Γ c b
local notation "s" => tiltParameter S Γ c b (primeFlat c)
local notation "t" => (ULift.up (WittVector.teichmuller p.val (primeFlat c)) : K)


theorem artin_exact (a : ∀ V, ZMod p.val →+* (F).obj.obj V)
    (f : ULift.{1} ℤ_[p.val] →+* K)
    (G : StageGeometry S Γ c b) (n : ℕ)
    (hg : ∀ (U : E) (y : (F).obj.obj (op U)), ∃ R ∈ ProEtaleSite S U,
      ∀ ⦃V : E⦄ (g : V ⟶ U), R g → ∃ x : (F).obj.obj (op V),
        x ^ p.val - (s).val (op V) ^ (n * (p.val-1)) * x = ((F).obj.map g.op).hom y) :
    (artinComplex S p.val F a B f t n).ShortExact := by
  have hs : ∀ V, (s).val V ∈ ((F).obj.obj V)⁰ :=
    tilted_regular S c Γ b G.regular (primeFlat c) (AnalyticSurjection.primeFlat_ne_zero c)
  have hq := rationalTilt_prime G
  refine twist_exact S p.val F a B f t n ?_ ?_ ?_
  · simp only [period_parameter]
    exact integral_detect (p := p.val) F s hq (rationalTilt_nontrivial G) n
  · simp only [period_parameter]
    exact hg
  · simp only [period_parameter]
    exact integral_kernel (p := p.val) F s hq (rationalTilt_idempotents G) hs n

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
