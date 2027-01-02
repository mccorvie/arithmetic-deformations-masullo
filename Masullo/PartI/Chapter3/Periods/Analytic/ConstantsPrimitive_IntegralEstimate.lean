module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PeriodEstimate
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_CyclotomicBound
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Injectives
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittFirst

/-!
# Reduction of the finite approximation problem to integral cohomology

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the actual inverse limit of Witt sections. A factorization and a
pair of finiteness bounds in each degree suffice.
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

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "V" => PreTilt 𝒪[c.C] l.val
local notation "τ(" x ")" => (ULift.up (WittVector.teichmuller l.val (x : V)) : A)


local notation "H(" i ")" => DerivedCategory.homologyFunctor (ModuleCat A : Type 2) i
local notation "W" => periodTower S l.val F a (modelWittBase c D)
local notation "G" => (directImage S A ⋙ global S A)

/-- A degreewise power factorization through finite groups with finite
p-torsion supplies the full integral cohomology estimate in length one. -/
theorem primeBound_of_integral (B : ℤ → ModuleCat.{1} A)
    (h : ∀ i, powerFactor (periodMu c) ((H(i)).obj (wittLimit c D)) (B i))
    (hf : ∀ i, finitePair (l.val : A) (B i)) : PrimeBound c D := by
  let := finiteLimits (rigid_analytic D)
  have hF := TiltedCech.analyticTilted_perfect c (Specialization.scalars D) (rigid_analytic D)
  exact primeBound_of_cyclotomic c D
    (period_estimate S l.val F a (modelWittBase c D) hF (periodMu c) B h hf)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
