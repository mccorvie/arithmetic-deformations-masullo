module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryFinite
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PlainModel

/-!
# The primitive condition from ordinary finite cohomology

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The remaining tests use the actual map between the sheaves at
precisions one and two. There is no derived inverse limit or
derived reduction in these hypotheses.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory DerivedCategory
open TauCeti Primitive
attribute [local instance] HasDerivedCategory.standard

open CochainComplex ProEtale ConstantsArrow Analytification AnalyticSite AnalyticEtale InvertMu
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open DerivedCategory.Plus
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers enoughModuleTowers levelLex levelRex

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "R" => (ULift ℤ_[l.val] : Type 1)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "V" => PreTilt 𝒪[c.C] l.val
local notation "τ(" x ")" => (ULift.up (WittVector.teichmuller l.val (x : V)) : A)


/-- A sufficient form of the finite primitive comparison on one model.
Extend scalars on ordinary cohomology and test the kernel and cokernel
at the first two exponents. -/
@[expose] def PrimitiveOrdinary : Prop :=
  letI := finiteLimits (rigid_analytic D)
  ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ i : ℤ, ∀ x : V, ¬ IsUnit x →
    killsDefect τ(x) (ordinarySections S (liftedScalars c) (liftedScalars_flat c)
      (restrictedFinite S l.val F a (modelWittBase c D) (liftedScalars c) k) i)

/-- The tests on the two individual sheaf maps give the corresponding
tests on the constant towers. -/
theorem plain_of_ordinary (h : PrimitiveOrdinary c D) : PrimitivePlain c D := by
  let := finiteLimits (rigid_analytic D)
  intro k hk i x hx
  exact plainFinite_of_ordinary S l.val F a (modelWittBase c D) (liftedScalars c)
    (liftedScalars_flat c) i k τ(x) (h k hk i x hx)

/-- A finite almost comparison at these precisions implies the
characteristic-p cone condition on the original integral arrow. -/
theorem primitive_of_ordinary (h : PrimitiveOrdinary c D) : PrimitiveConeModP c D :=
  primitive_of_plain c D (plain_of_ordinary c D h)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
