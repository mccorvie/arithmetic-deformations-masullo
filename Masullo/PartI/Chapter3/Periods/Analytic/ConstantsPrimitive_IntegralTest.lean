module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralBoundary
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FixedComparison

/-!
# The integral boundary test on the coefficient comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use a common family of scalar powers across all degrees. The target is
the cohomology before restricting scalars, so the comparison uses
the unit of extension and restriction of scalars.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat

variable {R A : Type 1} [CommRing R] [CommRing A]
    {X : ℤ → ModuleCat.{1} R} {Y : ℤ → ModuleCat.{1} A}


/-- Exactness and compatibility of the integral Artin–Schreier boundaries
with scalar transitions on the target. -/
@[expose] def integralTest (p : ℕ) (f : R →+* A)
    (q : ∀ i, (extendScalars f).obj (X i) ⟶ Y i)
    (T : ∀ i, Y i →+ Y i) (r : ℕ → A) : Prop :=
  integralBoundary (X := fun i => ↥(X i)) (Y := fun i => ↥(Y i))
    (fun i n x => r n • onConstants f (q i) x)
    (fun i n y => T i y - r (n * (p - 1)) • y)
    (fun _ m z => r (m * p) • z)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
