module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FiniteModel
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PlainFinite
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite

/-!
# Ordinary comparison on both finite towers

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The Teichmüller representatives of nonunits admit the factorization
needed to absorb the annihilator losses in both cone arguments.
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


/-- A condition on ordinary cohomology of the constantly extended
mod p and mod p² comparisons. -/
@[expose] def PrimitivePlain : Prop :=
  letI := finiteLimits (rigid_analytic D)
  ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ i : ℤ, ∀ x : V, ¬ IsUnit x →
    killsDefect τ(x) (plainFinite S l.val F a (modelWittBase c D) (liftedScalars c)
      (liftedScalars_flat c) i k)

/-- A comparison on ordinary cohomology suffices for both reduced tests. -/
theorem finite_of_plain (h : PrimitivePlain c D) : PrimitiveFinite c D := by
  let := finiteLimits (rigid_analytic D)
  let I : Set A := {r | ∃ x : V, ¬ IsUnit x ∧ τ(x) = r}
  have hI : ∀ r ∈ I, ∃ y ∈ I, ∃ z ∈ I, r = y * z := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y,z,rfl,hy,hz⟩ := tilted_nonunit_factors l.val x hx
    refine ⟨τ(y), ⟨y, hy, rfl⟩, τ(z), ⟨z, hz, rfl⟩, ?_⟩
    rw [map_mul]
    rfl
  intro i x hx
  refine finiteCriterion_of_plain S l.val F a (modelWittBase c D) (liftedScalars c)
    (liftedScalars_flat c) I hI ?_ i τ(x) ⟨x,hx,rfl⟩
  rintro k hk j _ ⟨y, hy, rfl⟩
  exact h k hk j y hy

/-- Ordinary cohomology at these precisions implies the original
primitive cone condition. -/
theorem primitive_of_plain (h : PrimitivePlain c D) : PrimitiveConeModP c D :=
  primitive_of_finite c D (finite_of_plain c D h)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
