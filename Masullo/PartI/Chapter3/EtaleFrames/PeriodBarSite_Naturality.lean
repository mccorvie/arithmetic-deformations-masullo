module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarSite_Formal

/-!
# Naturality on the small-envelope charts

Paper: Complete I.3.5.3.1, pp. 102–103. The geometric comparison is independent of the enlarged unit systems and of the small-envelope presentations.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Scholze Masullo.Foundations
open PrismaticSite PrismaticSite.AOmega PrismaticSite.EnlargedKummer
open IntegralQPeriod PeriodChart Masullo.Foundations.ChartSite
open TauCeti TauCeti.Perfectoid BEPeriods
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "Qb" => QBase.period c
local notation "W" => Ainf c
local notation "RW" => CommRingCat.of (Ainf c)
local notation "P" => framePolynomial (QBase.period c) F
local notation "N" => smallNerve (QBase.period c) E (framePolynomial (QBase.period c) F)
local notation "M" => levelModules N
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "PC" => @IntegralQPeriod.coefficients p _ c pp E (tests c F s)
local notation "PM" => levelModules (@IntegralQPeriod.coefficients p _ c pp E (tests c F s))
local notation "CC" => continuousCochains c b U
local notation "μ" => BEPeriods.parameter c

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

open Masullo.Foundations.ChartSite.NormalizedLimit

local notation "W₀" => WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] (p : ℕ))
local notation "μ₀" => (WittVector.teichmuller (p : ℕ) (Cyclo.ε c) - 1)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "cmp" => IntegralQPeriod.comparison c F s

open Masullo.ADI.Scholze
local notation "e" => ComplexShape.embeddingUpNat
local notation "Xₙ" => HomologicalComplex.extend (NormalizedLimit.normComplex M) e
local notation "Yₙ" => HomologicalComplex.extend (CC) e

open DerivedCategory GlobalComparison
attribute [local instance] HasDerivedCategory.standard
local notation "η" => largeModuleLEta W₀ μ₀

open InvertMu DirectComparison
local notation "D" => smoothModel c E

open PullbackClosure FormalLeg.PushComposition

variable [Nontrivial ((qTarget (.period c)).obj E)]

theorem formalRoof_natural {E' : smoothZ.FullSubcategory}
    [Nontrivial ((qTarget (.period c)).obj E')] (f : E ⟶ E')
    (G : VerySmallFrame E'.obj) (t : Set.Ici (G.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]
    [d' : SmallEnvelopes (.period c) E' (framePolynomial (.period c) G)] :
    (qSections Qb).map f ≫ formalRoof c G t =
      formalRoof c F s ≫ formalSections_pullback c (smoothModel c E') (smoothModel c E)
        (smoothModelMap c f) (smoothModelMap_over c f) := by
  rw [formalRoof_chartMap, formalRoof_chartMap]
  exact IntegralLift.chartMap_natural c f F G

theorem formalRoof_independent (G : VerySmallFrame E.obj)
    (t : Set.Ici (G.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]
    [d' : SmallEnvelopes (.period c) E (framePolynomial (.period c) G)] :
    formalRoof c F s = formalRoof c G t := by
  rw [formalRoof_chartMap, formalRoof_chartMap]
  exact IntegralLift.chartMap_independent c F G

end Masullo.Complete.EInfinity.BEDecalage.Residue
