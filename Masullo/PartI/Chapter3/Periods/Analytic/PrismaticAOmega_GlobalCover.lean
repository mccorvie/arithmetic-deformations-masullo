module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Affine
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_DirectProof

/-!
# The coherent q-crystalline comparison and its proper specialization

Paper: Complete I.3.5.3.1–3, pp. 102–105, and BS Theorem 17.2, pp. 117–120.
The finite-cover map is constructed on the derived diagram. It is natural
for refinements and compatible model morphisms. The calculation at the
spectrum cover identifies its affine specialization with the integral
map of every frame. The proper application uses the same choice of
witness as the objectwise comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory DirectComparison IntegralQPeriod InvertMu
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- Paper: BS Theorem 17.2, pp. 117–120. The map of coherent diagrams
with its prescribed normalization on every enlarged affine frame. -/
@[expose] def mapData : CoherentMapData c where
  map := diagramMap c
  vertex := diagramMap_vertex c
  natural := diagramMap_natural c
  localized_eq := by
    intro E F s h
    have := WholeFrame.modelNontrivial c F s
    erw [Spectrum.chart_eq c F]
    exact IntegralLift.chartMap_normalized c F F s

/-- The coherent isomorphism retains the constructed map on every cover. -/
@[expose] def coherent : CoherentPrismaticAOmegaComparisonData c where
  iso := isoOfMap c (mapData c).map (mapData c).vertex
  natural := (mapData c).natural
  localized_eq := (mapData c).localized_eq

/-- Paper: BS Theorem 17.2, pp. 117–120. The affine isomorphism is
extracted from the same coherent isomorphism using the one-chart cover. -/
@[expose] def comparisonData : CombinedPrismaticAOmegaComparisonData c where
  coherent := coherent c
  affine :=
    { iso := affineIsoOfCoherent c (coherent c).iso
      natural := affineIsoOfCoherent_natural (limitNormalized c) (coherent c)
      localized_eq := (coherent c).localized_eq }
  agree _ := rfl

/-- Paper: BS Theorem 17.2, pp. 117–120. The combined q-crystalline and
formal AΩ comparison for every cyclotomic base. -/
theorem combined : CombinedPrismaticAOmegaComparison c :=
  ⟨comparisonData c⟩

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory AlgebraicGeometry
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open scoped NormedField Valued
attribute [local instance 2000] NormedField.toValued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The localized
crystalline comparison on proper smooth models, with its pullback law. -/
@[expose] def localizedQGlobalCover {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime]
    (d : PeriodData N p) : LocalizedQ d :=
  localizedQOfCover d (GlobalCover.combined (cyclo d)).some.coherent
    (coverTaylorQData (cyclo d)) (formalCoverPullbackCompatibility (cyclo d))
    (properPullbackCompatibility_direct d)

section

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "Base" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))
local notation "T" => Localization.Away (PeriodData.μ d)

/-- Computing the comparison on a proper model gives the objectwise
Taylor isomorphism with the coherent witness selected by the combined theorem. -/
theorem localizedQGlobalCover_compare {Z : Scheme.{0}} (g : Z ⟶ Base) (s : Smooth g)
    (h : IsProper g) (n : ℕ) :
    (localizedQGlobalCover d).compare g s h n =
      (ULift.moduleEquiv (R := T) (M := localizedQH d g s n)).symm ≪≫ₗ
        (properLocalizedIsoOfIso d g (GlobalCover.combined (cyclo d)).some.coherent
          (coverTaylorQObjectwiseIso (cyclo d)) s h n).toLinearEquiv :=
  localizedQOfCover_compare d g _ _ (formalCoverPullbackCompatibility (cyclo d))
    (properPullbackCompatibility_direct d) s h n

end

end Masullo.Complete.BettiLattices.ProperBetaBMS57
