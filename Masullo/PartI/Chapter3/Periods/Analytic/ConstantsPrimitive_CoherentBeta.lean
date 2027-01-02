module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ProperFiniteEstimate
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Beta
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalCoverPullbackCompatibility
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_DirectProof

/-!
# Proper period comparison using the coherent q-diagram

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The same integral comparison supplies both the localized q-crystalline
leg and the finiteness input for primitive comparison. On the étale
side only the complex-fibre comparison in prime coefficients remains.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedProperBeta

open CategoryTheory Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open AOmega.IntegralQPeriod (Marked)
open ProperBetaBMS57 IntegralEtale AnalyticSite
open EtaleComparison (Embeddings padicSpec)
open ProperBeta (algToAnEtale)
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Base(N)) {X Y : Over Base(N)}



/-- Paper: Complete I.3.5.3.2, p. 103. Localized q-crystalline comparison
through the specified Taylor and coherent finite-cover maps. -/
@[expose] def coherentLocalized (q : CoherentPrismaticAOmegaComparisonData (cyclo d)) :
    LocalizedQ d :=
  localizedQOfCover d q (coverTaylorQData (cyclo d))
    (formalCoverPullbackCompatibility (cyclo d)) (properPullbackCompatibility_direct d)

/-- Paper: Complete I.3.5.3.2, p. 103. The BMS Theorem 5.7 conclusion
for the actual integral model of the arithmetic scheme. -/
theorem witt_of_coherent (art : EtaleComparison.PrimePowerArtin.OnFibres p)
    (q : CoherentPrismaticAOmegaComparisonData (cyclo d)) (s : Smooth g) (h : IsProper g) :
    WittAnnihilation (cyclo d) (model d g s) :=
  wittAnnihilation_on_model_of_prime d g s h
    (genericCover_iso d g s h (Marked.coverCriterion (cyclo d))) art
    (primitive_on_model_of_coherent d g q s h)

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The comparison family on
smooth proper schemes with the two geometric inputs. -/
@[expose] def comparisonOfCoherent (art : EtaleComparison.PrimePowerArtin.OnFibres p)
    (q : CoherentPrismaticAOmegaComparisonData (cyclo d)) : ProperBeta.Comparison d :=
  comparisonOfPrime d (Marked.coverCriterion (cyclo d)) art (coherentLocalized d q)
    fun {_} b s h => primitive_on_model_of_coherent d b q s h

end Masullo.Complete.BettiLattices.FormalGluing.OrderedProperBeta
