module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Transpose
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Test

/-!
# The actual linear comparison before extension of scalars

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Reduce the integral Witt comparison to a kernel and cokernel test
on ordinary extension of scalars at characteristic p.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open TauCeti ModMuBypass
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard

open Masullo.ADIV.PrimeComparison.FiniteFixed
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

/-- Map of inverse limits obtained by taking derived sections of the finite
constant-to-Witt maps, before extension of scalars. -/
@[expose] def linearLimit :
    etaleLimit c D ⟶ (ModuleCat.restrictScalars.{1} (liftedScalars c)).mapDerivedCategory.obj
      (wittLimit c D) :=
  letI := finiteLimits (rigid_analytic D)
  ι.map ((RlimModules R).map
    (sectionsArrow S l.val F a (modelWittBase c D) (liftedScalars c) (liftedScalars_flat c)) ≫
      (restrictLimit (liftedScalars c) (liftedScalars_flat c)).hom.app _)

/-- Paper: BMS Theorem 5.7, p. 47. It is enough to prove the almost
comparison on the reduced cohomology groups after ordinary extension
of scalars along the map of lifted rings. -/
theorem primitive_of_reduced_linear
    (h : ∀ i : ℤ, ∀ x : V, ¬ IsUnit x →
      killsDefect τ(x)
        (((ModuleCat.extendRestrictScalarsAdj.{1,1,1} (liftedScalars c)).homEquiv _ _).symm
          (reducedLinearMap (liftedScalars c) l.val i (linearLimit c D)))) :
    PrimitiveConeModP c D := by
  apply primitive_of_reduced_limit
  intro i x hx
  exact killsDefect.reduced_transpose (liftedScalars c) (liftedScalars_flat c) l.val i
    (linearLimit c D) τ(x) (h i x hx)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
