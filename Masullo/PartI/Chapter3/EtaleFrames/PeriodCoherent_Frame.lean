module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Edge
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Natural

/-!
# A coherent algebra edge on the period chart

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the construction to the actual integral span at the chosen frame.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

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

open BEDecalage.Residue Masullo.ADII.Higher

local notation "Rel" => RelativeAlgebra.functor (Ainf c)

open Masullo.ADI.Scholze DerivedCategory
attribute [local instance] HasDerivedCategory.standard
local notation "pt" => FintypeCat.of (Fin 1)
open SSet SSet.HomotopyCategory
open OperatorSingleton

/-- The small-envelope realization as a commutative derived algebra. -/
@[expose] def envelopeVertex :=
  AlgebraRoof.vertex (R := RW) ((Rel).obj (N))

/-- The positive divided Witt realization as a commutative derived algebra. -/
@[expose] def dividedVertex :=
  AlgebraRoof.vertex (codomain c F s)

/-- The algebra edge represented by the integral span on a frame. -/
def periodEdge : Edge (envelopeVertex c F) (dividedVertex c F s) :=
  AlgebraRoof.edge (toEnvelope c F s) (toDivided c F s)
    (toEnvelope_quasiIso c F s pt ⟨0⟩)

theorem periodEdge_class :
    homMk (periodEdge c F s) =
      AlgebraRoof.span (toEnvelope c F s) (toDivided c F s)
        (toEnvelope_quasiIso c F s pt ⟨0⟩) :=
  AlgebraRoof.edge_class _ _ _

theorem periodEdge_iff :
    (periodEdge c F s).IsEquivalence ↔ QuasiIso (powerLift c F s).map :=
  (AlgebraRoof.edge_equiv (toEnvelope c F s) (toDivided c F s)
    (toEnvelope_quasiIso c F s pt ⟨0⟩)).trans (toDivided_iff c F s)

end Masullo.Complete.EInfinity.Levels
