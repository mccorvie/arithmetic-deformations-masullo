module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralAOmega
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralEstimate
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ArtinOutright


/-!
# The power factorization through formal AΩ

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the identified derived limit of sections on the analytic site and
the actual projection to the formal model. No comparison isomorphism
after inverting the parameter is used to deduce an integral bound.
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

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)

local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "Z" => formalZariski p
local notation "H(" i ")" => DerivedCategory.homologyFunctor (ModuleCat A : Type 2) i

variable [AlgebraicGeometry.IsSeparated p]

/-- Finiteness of the formal AΩ cohomology groups and their p-torsion. -/
@[expose] def integralAOmegaFinite : Prop :=
  ∀ i, finitePair (l.val : A) (integralAOmegaGroup c D i)

/-- Paper: Complete I.3.5.3.2, p. 103. Finiteness for the actual
AΩ groups, including p-torsion, implies the prime cone criterion. -/
theorem primitive_of_integralAOmega (hf : integralAOmegaFinite c D) : PrimitiveConeModP c D :=
  primitive_of_bound c D
    (primeBound_of_integral c D (integralAOmegaGroup c D) (period_power_factor c D) hf)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
