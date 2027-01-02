module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_CoherentBeta

/-!
# The proper Betti map in integral degrees

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Here the same integral q-comparison is used for the two legs.
The map uses the specified embeddings and is compatible with pullback
for every morphism between smooth proper objects.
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


local notation "T" => Localization.Away d.μ
local notation "L" => LaurentSeries (Localization.Away (N : ℤ))
local instance coherentOrderedPadic : Algebra ℤ_[p.val] T := (ProperBeta.padicScalars d).toAlgebra
local instance coherentOrderedLaurent : Algebra L T := d.toTp.toAlgebra

/-- Paper: Complete I.3.5.3.2, p. 103. The defining equation in
localized formal cohomology, with both maps specified. -/
theorem comparisonOfCoherent_apply (art : EtaleComparison.PrimePowerArtin.OnFibres p)
    (q : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (s : Smooth g) (h : IsProper g) (n : ℕ) (x : T ⊗[L] QY g s n) :
    etaleToFormal d g s h (Marked.coverCriterion (cyclo d))
      (EtaleComparison.PrimePowerArtin.ofPrime p art)
      (witt_of_coherent d g art q s h) n ((comparisonOfCoherent d art q).beta g s h n x) =
      qToFormal d g s (coherentLocalized d q) h n x :=
  comparisonOfPrime_apply d g (Marked.coverCriterion (cyclo d)) art (coherentLocalized d q)
    (fun {_} b t hb => primitive_on_model_of_coherent d b q t hb) s h n x

/-- Paper: Complete I.3.5.3.2, p. 103. Betti comparison for the
fixed embeddings, including the vanishing negative degrees. -/
@[expose] def betaOfCoherent (art : EtaleComparison.PrimePowerArtin.OnFibres p)
    (q : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (e : Embeddings p) (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (T ⊗[L] QY g s i) ≃ₗ[T] (T ⊗[L] VY g i) :=
  ProperBetaMaster.beta d g (comparisonOfCoherent d art q) e
    (EtaleComparison.PrimePowerArtin.ofPrime p art) s h i

/-- Paper: Complete I.3.5.3.2, p. 104, (I.3.5.3.6). Pullback
compatibility for the same family. -/
theorem betaOfCoherent_natural (art : EtaleComparison.PrimePowerArtin.OnFibres p)
    (q : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (e : Embeddings p) (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (i : ℤ) (f : X ⟶ Y) :
    (betaOfCoherent d X.hom art q e u hX i).toLinearMap ∘ₗ
        (fQStar u v i f).baseChange T =
      (fBStar i f).baseChange T ∘ₗ (betaOfCoherent d Y.hom art q e v hY i).toLinearMap :=
  ProperBetaMaster.beta_natural d (comparisonOfCoherent d art q) e
    (EtaleComparison.PrimePowerArtin.ofPrime p art) u v hX hY i f

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Periods at this prime. -/
theorem crystalline_etale_periods_of_coherent (art : EtaleComparison.PrimePowerArtin.OnFibres p)
    (q : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (s : Smooth g) (h : IsProper g) (n : ℕ) :
    HasEtalePeriods g n (QY g s n) p d.hpN :=
  ProperBeta.crystalline_etale_periods d (comparisonOfCoherent d art q) g s h n

end Masullo.Complete.BettiLattices.FormalGluing.OrderedProperBeta
