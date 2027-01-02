module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySquare
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryModel
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite

/-!
# The integral primitive test from the prime coefficient map

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The two finite sequences and the factorization property of
Teichmüller representatives reduce the test to length one.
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


/-- A sufficient form of primitive comparison on one geometric model.
It tests the actual map from constant étale coefficients modulo p to
the analytic period sheaf of Witt length one. -/
@[expose] def PrimitivePrime : Prop :=
  letI := finiteLimits (rigid_analytic D)
  ∀ i : ℤ, ∀ x : V, ¬ IsUnit x →
    killsDefect τ(x) (ordinarySections S (liftedScalars c) (liftedScalars_flat c)
      (restrictedFinite S l.val F a (modelWittBase c D) (liftedScalars c) 1) i)

/-- On the actual analytic tilt, the comparison at length two follows
from length one. -/
theorem ordinary_iff_prime : PrimitiveOrdinary c D ↔ PrimitivePrime c D := by
  let := finiteLimits (rigid_analytic D)
  constructor
  · exact fun h => h 1 (Or.inl rfl)
  intro h k hk
  rcases hk with rfl | rfl
  · exact h
  let I : Set A := {r | ∃ x : V, ¬ IsUnit x ∧ τ(x) = r}
  have hI : ∀ r ∈ I, ∃ y ∈ I, ∃ z ∈ I, r = y * z := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y,z,rfl,hy,hz⟩ := tilted_nonunit_factors l.val x hx
    refine ⟨τ(y), ⟨y, hy, rfl⟩, τ(z), ⟨z, hz, rfl⟩, ?_⟩
    rw [map_mul]
    rfl
  have hF := TiltedCech.analyticTilted_perfect c (Specialization.scalars D) (rigid_analytic D)
  intro i x hx
  refine ordinary_square S l.val F a (modelWittBase c D) (liftedScalars c)
    (liftedScalars_flat c) hF I hI ?_ i τ(x) ⟨x,hx,rfl⟩
  rintro j _ ⟨y, hy, rfl⟩
  exact h j y hy

/-- Paper: Complete I.3.5.3.2, p. 103. The ordinary comparison in
prime coefficients implies the test on the cone of the integral arrow. -/
theorem primitive_of_prime (h : PrimitivePrime c D) : PrimitiveConeModP c D :=
  primitive_of_ordinary c D ((ordinary_iff_prime c D).mpr h)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
