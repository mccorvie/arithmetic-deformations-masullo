module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_SingletonTest
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Criterion

/-!
# The almost criterion for a single arrow modulo p

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. All tensor tests use the restriction ring homomorphism of the displayed covering arrow.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale TauCeti
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (T : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  {U : ObjectProperty.FullSubcategory (objects T)} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

local notation "F" => modPresheaf T Γ p.val
local notation "a" => residueScalars T Γ c b

attribute [local instance] memberAlgebra

theorem modExact_single [Subsingleton E.I₀] (i : E.I₀)
    (h : singleTests E (F) (a) i) (x : 𝒪[c.C]) (hx : ¬ IsUnit x) :
    ModExact T Γ c b E x := by
  let B := singletonAlgebra E (F) i
  obtain ⟨hl,hk,ht⟩ := h
  exact modExact_of_amitsur T Γ c b E B
    (fun t h => liftsAfter_singleton E (F) B (a) i t (hl t h))
    (fun t h => killsKernel_singleton E (F) B (a) i t (hk t h)) ht x hx

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
