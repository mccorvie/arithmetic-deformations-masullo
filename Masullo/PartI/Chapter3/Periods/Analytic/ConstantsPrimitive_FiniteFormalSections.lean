module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteProperPeriods
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FormalEstimate

import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# The prime cone criterion using cohomology of formal sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Transport the two finiteness estimates along the named restriction of
scalars in the formal global sections construction.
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

open Masullo.Complete.BettiLattices

/-- Finiteness over the unlifted Witt ring is sufficient. -/
theorem integralAOmegaFinite_of_formalSections
    (hf : ∀ i, finitePair (l.val : Ainf c) (Hmod i (formalSections c D))) :
    integralAOmegaFinite c D := by
  intro i
  let e : Ainf c ≃+* A := ULift.ringEquiv.symm
  let U := ModuleCat.restrictScalars.{1} e.toRingHom
  let k := (U.mapDerivedCategoryHomologyIso i).app ((RΓ Z A).obj (AΩ_formal c D))
  exact finitePair_of_restrict e l.val (finitePair_iso l.val k (hf i))

/-- Transfer finite generation through any given integral comparison to
the actual formal AΩ complex and apply the prime cone criterion. -/
theorem primitive_of_integral_iso {K : DerivedCategory (ModuleCat.{1} (Ainf c))}
    (e : K ≅ formalSections c D)
    (hf : ∀ i, finitePair (l.val : Ainf c) (Hmod i K)) : PrimitiveConeModP c D :=
  primitive_of_integralAOmega c D (integralAOmegaFinite_of_formalSections c D
    (fun i => finitePair_iso l.val ((DerivedCategory.homologyFunctor _ i).mapIso e) (hf i)))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
