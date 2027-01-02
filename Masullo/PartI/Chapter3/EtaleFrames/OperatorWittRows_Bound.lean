module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittRows_Paths

/-!
# No negative terms after décalage of continuous cochains

Paper: Complete I.3.5.3.1, pp. 102–103. In degree minus one the second entry in the pair could a priori be nonzero. Injectivity of the period scalar on the continuous cochains eliminates it.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Marked

attribute [local instance] good modelNonunit

open BEDecalage.Residue HomologicalComplex Masullo.ADI.Scholze BEPeriods
open DirectComparison DirectComparison.Refinement OperatorEmpty.Boundary
open Limits WithTerminal

local notation "W" => Ainf c
local notation "RW" => CommRingCat.of W
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "μ" => BEPeriods.parameter c
local notation "e" => ComplexShape.embeddingUpNat
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of W)
local notation "η₀" => etaComplex («R» := Ainf c) (BEPeriods.parameter c)
local notation "CC" X:max => continuousCochains c (EnlargedKummer.coeff c (Marked.frame X))
  (periodUnits c (Marked.frame X) (Marked.units X))

private theorem extend_regular {R : Type} [CommRing R] (r : R)
    (K : CochainComplex (ModuleCat.{0} R) ℕ)
    (h : ∀ n, IsSMulRegular (K.X n) r) (i : ℤ) :
    IsSMulRegular ((K.extend e).X i) r := by
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact ((K.extendXIso e hn).toLinearEquiv.isSMulRegular_congr r).mpr (h n)
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X e i (not_exists.mp hi))
  exact fun _ _ _ => Subsingleton.elim _ _

private theorem pairs_bound {R : Type} [CommRing R] (r : R)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (h : K.IsStrictlyGE 0)
    (hr : ∀ i, IsSMulRegular (K.X i) r) : (etaObj r K).IsStrictlyGE 0 := by
  refine (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi => ?_
  have : Subsingleton (K.X i) :=
    ModuleCat.isZero_iff_subsingleton.mp ((CochainComplex.isStrictlyGE_iff _ _).mp h i hi)
  refine ModuleCat.isZero_iff_subsingleton.mpr ?_
  change Subsingleton (etaTerm r K i)
  refine ⟨fun x y => Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_)⟩
  exact hr (i + 1) (x.property.1.symm.trans
    ((congrArg (K.d i (i + 1)).hom (Subsingleton.elim _ _)).trans y.property.1))

private theorem extend_bound {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{0} R) ℕ) : CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0 := by
  infer_instance

theorem edgePairs_bound (X : Marked c) : ((edgePairs c).obj X).IsStrictlyGE 0 :=
  pairs_bound (R := W) μ ((CC X).extend e) (extend_bound (R := W) (CC X))
    (extend_regular (R := W) μ (CC X) (fun n => (towerTerms_regular c
      (EnlargedKummer.coeff c X.frame) (periodUnits c X.frame X.units) n).2))

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
