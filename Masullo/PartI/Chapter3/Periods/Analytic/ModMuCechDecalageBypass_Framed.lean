module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Ready
import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Criterion

/-!
# Pointwise criterion on the canonical fixed-frame map
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open Masullo.ADIV.PrimeComparison.FiniteFixed
open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open DerivedCategory HomologicalComplex ComplexShape Masullo.ADI.Scholze
open ModMuBypass TauCeti TauCeti.AdicSpace KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 2000] frameSheafify frameGrothendieck

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

local notation "q" => (p : ℕ)
local notation "D" => smoothModel c E
local notation "R" => LargeRing (Ainf c)
local notation "V" => continuousCochains c (coeff c F) (frameUnits c F)

local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "M" => analyticPeriodModule c (affineGenericScalars c E) hn
local notation "Z" => frameCechToSections c E F R M
local notation "α" => fun n => largeUp (Ainf c)
  (fractionalCharacter c n - (1 : WittVector q (PreTilt 𝒪[Cyclo.C c] q)))


local notation "J" => ProEtale.analyticTopology (affineGeneric c E) hn

/-- The character recurrence in the coefficient universe of the period sheaf. -/
theorem large_fraction_rec (n : ℕ) :
    ∃ b, (α) n = ((q : R) + b * (α) (n+1)) * (α) (n+1) := by
  obtain ⟨b,hb⟩ := fraction_rec c n
  refine ⟨largeUp (Ainf c) b, ?_⟩
  let f : WittVector q (PreTilt 𝒪[Cyclo.C c] q) →+* R := largeUp (Ainf c)
  simpa only [map_mul, map_add, map_natCast] using! congrArg f hb

/-- Paper: Complete I.3.5.3.1, p. 102. The first leg on the specified
frame reduces to derived Witt evaluation, tilted acyclicity and rigid transport. -/
theorem canonicalFrameToProEtale_of_evaluation
    (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E))
    (hr : IsIso ((derivedReduction q).map (rigidPeriodTransport c E)))
    (ht : ∀ n : ℕ, AlmostAt q α J M (op (frameFibrePowers c F n).Z)) :
    IsIso (frameToProEtale c E F (canonicalFixedFrameCechArrow c E F)) := by
  rw [canonicalFixedFrameCechArrow_eq]
  exact frameToProEtale_of_cech c E F (preservesConstants c E F) ha hr
    (frameCechToSections_almost q α c E F (large_fraction_rec c) M ht)

/-- The two legs together when specialization is an isomorphism. -/
theorem canonicalFixedFrameToFormal_of_evaluation
    (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E))
    (hr : IsIso ((derivedReduction q).map (rigidPeriodTransport c E)))
    (ht : ∀ n : ℕ, AlmostAt q α J M (op (frameFibrePowers c F n).Z))
    (hs : IsIso (proEtaleToFormalSections c D)) :
    IsIso (canonicalFixedFrameToFormal c E F) := by
  rw [canonicalFixedFrameToFormal_eq]
  exact (isIso_comp_right_iff (frameToProEtale c E F (canonicalFixedFrameCechArrow c E F))
    (proEtaleToFormalSections c D)).mpr
    (canonicalFrameToProEtale_of_evaluation c E F ha hr ht)
