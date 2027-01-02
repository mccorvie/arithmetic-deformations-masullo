module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteFormalSections
public import Masullo.PartI.Chapter3.Periods.Analytic.CoverTaylorQData

/-!
# The prime cone criterion from integral q-crystalline comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply the integral comparison before inverting μ. The argument only
uses its value at the chosen affine cover of the smooth proper scheme.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Base(N)) {X Y : Over Base(N)}



/-- Paper: Complete I.3.5.3.2, p. 103. For a smooth proper model the
integral comparison carries the algebraic finiteness theorem to AΩ.
This gives the prime cone estimate without primitive comparison. -/
theorem primitive_on_model_of_integral (s : Smooth g) (h : IsProper g)
    (e : (liftW d).obj (completedDW d (siteD g s)) ≅
      formalSections (cyclo d) (integralModel d g s h).atlas) :
    PrimitiveConeModP (cyclo d) (model d g s) := by
  exact primitive_of_integral_iso (cyclo d) (integralModel d g s h).atlas e
    (liftedDW_finite_pair d g s h)

/-- A coherent comparison on finite diagrams supplies the integral
comparison on every smooth proper model. -/
theorem primitive_on_model_of_coherent
    (a : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (s : Smooth g) (h : IsProper g) :
    PrimitiveConeModP (cyclo d) (model d g s) :=
  primitive_on_model_of_integral d g s h
    (properIntegralQOfCover d g a (coverTaylorQData (cyclo d)) s h)

end Masullo.Complete.BettiLattices.ProperBetaBMS57
