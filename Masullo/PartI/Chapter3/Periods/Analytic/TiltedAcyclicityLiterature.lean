module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityAdmissible
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeComparison

/-!
# Tilted acyclicity on admissibly affinoid perfectoid objects

The historical identifier uses the preliminary numbering of the lemma.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open TauCeti

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: BMS Lemma 5.6, p. 47. The canonical evaluation on admissible
perfectoid objects with the nonunit hypothesis is bijective, and the full
tilted maximal ideal annihilates higher cohomology on all admissible objects.
This follows from the Čech calculation for the geometric base map. -/
public theorem bms_5_5_tilted_acyclicity
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Masullo.Foundations.PrismaticSite.Analytification.ground c.C).space) :
    AdmissibleTiltedAcyclicity c hX u :=
  bms_5_6_tilted_acyclicity c hX u

end Masullo.Foundations.PrismaticSite.AOmega
