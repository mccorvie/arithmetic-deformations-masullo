module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Universal
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Frame

/-!
# The component at the Kummer test

Paper: Complete I.3.5.3.1, pp. 102–103. Insert the actual power evaluation into the universal diagram and identify its component with the period edge.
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

open AlgebraRoof.Family

/-- The actual small-envelope to Witt evaluation, in the category of allowed inputs. -/
@[expose] def periodInput : (allowed (R := RW) μ).FullSubcategory :=
  ⟨Arrow.mk (evaluation c F s), power_ready c F s, power_positive c F s,
    toEnvelope_quasiIso c F s pt ⟨0⟩⟩

/-- The comparison on the frame is the component of the coherent transformation. -/
theorem period_as_component :
    let a := periodInput c F s
    homMk ((AlgebraRoof.Family.all (R := RW) μ).map
      (evalAt (K := nerve (allowed (R := RW) μ).FullSubcategory)
        (nerveEquiv.symm a) (TotalLoc.derivedAlgebras RW).obj)) =
    eqToHom (at_point (sources (R := RW) μ) a) ≫ homMk (periodEdge c F s) ≫
      eqToHom (at_point (AlgebraRoof.Family.divided (R := RW) (B := AlgebraRoof.Family.targets (R := RW) μ)
        μ (AlgebraRoof.Family.ready (R := RW) μ)) a).symm := by
  dsimp only
  erw [periodEdge_class]
  exact all_at (R := RW) μ (periodInput c F s)

end Masullo.Complete.EInfinity.Levels
