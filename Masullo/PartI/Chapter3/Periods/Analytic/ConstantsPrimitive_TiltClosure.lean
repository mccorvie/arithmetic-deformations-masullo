module

public import Masullo.ForMathlib.RingTheory.Valuation.ApproximateRoots
public import TauCeti.RingTheory.AdicCompletion.Perfection
public import TauCeti.RingTheory.Perfectoid.PreTilt.ApproximateRoot
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection

/-!
# Algebraic closedness of the fraction field of the integral tilt

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Obtain integral approximate roots by tilting. Completeness and
divisibility in the valuation ring then give an exact root, even when
the polynomial is inseparable.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat TauCeti
open Masullo.Complete.BettiLattices.FormalGluing
open AnalyticASRoot
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

local notation "p" => l.val
local notation "O" => PreTilt 𝒪[c.C] l.val
local notation "s" => primeFlat c


/-- Algebraic closedness in the coefficient field at the generic point.
Here the untilt of the chosen pseudo-uniformizer is the rational prime. -/
theorem prime_fraction_closed : IsAlgClosed (FractionRing O) := by
  have : TauCeti.IsAbsolutelyIntegrallyClosed 𝒪[c.C] :=
    .of_isIntegrallyClosed_of_isAlgClosed c.C
  have : IsAdicComplete (Ideal.span {(primeFlat c).untilt}) 𝒪[c.C] := by
    rw [untilt_primeFlat]
    infer_instance
  have : IsAdicComplete (Ideal.span {s}) O :=
    PreTilt.isAdicComplete_span_singleton (by rw [untilt_primeFlat])
  have : TauCeti.IsAbsolutelyIntegrallyClosed O := by
    constructor
    intro Q hQ hdeg
    refine Masullo.ForMathlib.ValuationRing.exists_root_of_approximate s
      (AnalyticSurjection.primeFlat_ne_zero c) hQ fun n => ?_
    obtain ⟨x,hx⟩ := PreTilt.exists_pow_dvd_untilt_eval hQ hdeg n
    refine ⟨x,PreTilt.untilt_dvd_untilt_iff.mp ?_⟩
    rw [map_pow, untilt_primeFlat]
    exact hx
  exact TauCeti.IsAbsolutelyIntegrallyClosed.isAlgClosed (A := O) (FractionRing O)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
