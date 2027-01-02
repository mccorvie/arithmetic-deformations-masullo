module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Arrow
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite

/-!
# Cohomological test before identifying the target

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The input concerns the adjoint of the actual comparison of towers.
The target isomorphism and the two cones are handled by the proof.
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

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "V" => PreTilt 𝒪[c.C] l.val
local notation "redH(" i ")" => (derivedReduction l.val ⋙
  homologyFunctor (ModuleCat A : Type 2) i)
local notation "τ(" x ")" => (ULift.up (WittVector.teichmuller l.val (x : V)) : A)

/-- Paper: BMS Theorem 5.7, p. 47. An almost isomorphism on cohomology
of the reduction of the comparison of inverse limits suffices. -/
theorem primitive_of_reduced_limit
    (h : ∀ i : ℤ, ∀ x : V, ¬ IsUnit x →
      killsDefect τ(x) ((redH(i)).map (limitComparison c D))) :
    PrimitiveConeModP c D := by
  have ha (i : ℤ) (x : V) (hx : ¬ IsUnit x) :
      killsDefect τ(x) ((redH(i)).map (canonicalArrow c D)) := by
    refine (h i x hx).of_square (Iso.refl _) ((redH(i)).mapIso (targetIso c D)) ?_
    rw [canonicalArrow, Functor.map_comp, Functor.mapIso_hom, Iso.refl_hom, Category.id_comp]
  obtain ⟨Z,b,d,ht⟩ := distinguished_cocone_triangle (canonicalArrow c D)
  refine ⟨Z,b,d,ht,?_⟩
  intro i x hx m
  obtain ⟨y,z,rfl,hy,hz⟩ := tilted_nonunit_factors l.val x hx
  rw [map_mul]
  exact koszul_cone_smul_zero l.val _ ht i τ(y) τ(z) (ha i y hy) (ha (i+1) z hz) m

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
