module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OneSections
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Parameter
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Idempotent

/-!
# The prescribed parameter in the length-one Witt coordinate

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compute the coefficient using the actual scalar homomorphism of
the Witt sheaf and the zeroth Teichmüller coordinate.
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


theorem period_parameter (V : (E)ᵒᵖ) :
    factorSection S p.val F B t V = (s).val V := by
  change oneEquiv p.val _ (WittVector.truncate 1 (((B).app V).hom t)) = _
  erw [oneEquiv_apply, WittVector.coeff_truncate]
  refine (wittBase_coeff S Γ c b V (WittVector.teichmuller p.val (primeFlat c)) 0).trans ?_
  rw [WittVector.teichmuller_coeff_zero]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
