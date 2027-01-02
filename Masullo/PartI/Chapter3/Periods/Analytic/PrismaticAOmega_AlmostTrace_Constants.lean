module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Lifts
public import TauCeti.RingTheory.Almost.ValuationRing
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# The almost ideal of the cyclotomic ground field

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Every nonunit in the field integers is a square of a nonunit, so the maximal ideal is idempotent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale TauCeti
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open TauCeti.Almost IsLocalRing

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

theorem flat_tensor {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V] :
    Module.Flat V (TensorProduct V (maximalIdeal V) (maximalIdeal V)) := inferInstance

/-- The almost setup with all the nonunits of the field integers. -/
@[expose] def integerSetup : BasicSetup 𝒪[c.C] where
  ideal := maximalIdeal 𝒪[c.C]
  isIdempotentElem := by
    apply le_antisymm Ideal.mul_le_left
    intro x hx
    obtain ⟨y,hy,rfl⟩ := integer_nonunit_factors c hx
    exact Ideal.mul_mem_mul hy hy
  flat_tilde := flat_tensor

theorem small_mem (x : 𝒪[c.C]) (hx : ¬ IsUnit x) : x ∈ (integerSetup c).ideal := hx

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
