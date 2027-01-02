module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteLimit
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Linear

/-!
# The two finite tests imply the primitive cone condition

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The tower inclusions and both reductions use the analytic tilt on
the actual site of the model.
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


/-- Paper: BMS Theorem 5.7, p. 47. A sufficient finite-coefficient
condition on the indicated models. It tests only the kernel
of the reduced first coefficient map and the cokernel of the reduced
second coefficient map. -/
@[expose] def PrimitiveFinite : Prop :=
  letI := finiteLimits (rigid_analytic D)
  ∀ i : ℤ, ∀ x : V, ¬ IsUnit x →
    finiteCriterion S l.val F a (modelWittBase c D) (liftedScalars c)
      (liftedScalars_flat c) i τ(x)

/-- Paper: Complete I.3.5.3.2, p. 103. The two finite tests imply the
characteristic-p annihilator for the cone of the actual integral map. -/
theorem primitive_of_finite (h : PrimitiveFinite c D) : PrimitiveConeModP c D := by
  let := finiteLimits (rigid_analytic D)
  have hF := TiltedCech.analyticTilted_perfect c (Specialization.scalars D) (rigid_analytic D)
  apply primitive_of_reduced_linear
  intro i x hx
  exact finiteCriterion_suffices S l.val F a (modelWittBase c D) (liftedScalars c)
    (liftedScalars_flat c) hF i τ(x) (h i x hx)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
