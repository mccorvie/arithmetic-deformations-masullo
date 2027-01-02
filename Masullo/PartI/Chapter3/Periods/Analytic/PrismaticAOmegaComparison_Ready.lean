module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Affine
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Coordinates

/-!
# Unconditional scalar normalization and the BS Theorem 17.2 interface

Paper: Complete Theorem I.3.5.3.1, p. 102; BS Theorem 17.2 (`PrismaticAOmegaComp`), p. 117.
Discharges `FixedCech.PreservesConstants` and `PeriodCech.Normalization` unconditionally
from the canonical `Specialization.groundScalars` coordinate formulas, instantiates the
unconditional fixed-frame and enlarged Čech arrows, and states the normalized BS Theorem 17.2
comparison interface (`PrismaticAOmegaComparisonData` / `PrismaticAOmegaComparison`).
No literature theorem is asserted in this module.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open TauCeti.Perfectoid
open PullbackClosure IntegralQPeriod InvertMu Masullo.Foundations.ChartSite.NormalizedLimit

attribute [local instance] HasDerivedCategory.standard
section

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "Γ" => analyticPlus X
local notation "b" => EnlargedKummer.coeff c F
local notation "O" => 𝒪[Cyclo.C c]
local notation "β" => integralBase S Γ c (analyticScalars c (affineGenericScalars c E) hn)
local notation "geom" => geometricScalars c (TiltedCech.affineGenericBase c E)
local instance normalizedLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

section Enlarged

variable (s : Set.Ici (F.completedUnits (.period c)))
local notation "U" => periodUnits c F s
local notation "Z" => periodFibrePowers c F s 0
local notation "V" => PowerPresentation.W Z
local notation "H" => (Fin 0 → gamma (p : ℕ) s.val.card O)

private theorem periodIntegralZero : PeriodCech.IntegralScalars c F s := by
  have hc : affineGenericScalars c E = geom := affineGenericScalars_coordinate c E
  have hl := sectionLeg_def («S» := S) («Y» := (Z).Z) V Γ 0
  have hcoord : geometricScalars c (FixedCech.affineGenericBase c E) = geom :=
    (affineGenericScalars_eq c E).symm.trans hc
  apply PeriodCech.integralScalars_of_coordinates c F s hcoord
  intro y g
  unfold stageRestriction
  erw [← hl]
  exact periodNerveIntegral_base c F s y g

end Enlarged

section Fixed

local notation "U" => frameUnits c F
local notation "Z" => frameFibrePowers c F 0
local notation "V" => PowerPresentation.W Z
local notation "H" => (Fin 0 → gamma (p : ℕ) (VerySmallFrame.d F) O)

open FixedCech
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
private theorem fixedIntegralZero : FixedCech.ScalarEquations c E F := by
  have hc : affineGenericScalars c E = geom := affineGenericScalars_coordinate c E
  have hl := sectionLeg_def («S» := S) («Y» := (Z).Z) V Γ 0
  have hcoord : geometricScalars c (FixedCech.affineGenericBase c E) = geom :=
    (affineGenericScalars_eq c E).symm.trans hc
  refine ⟨frameNerveWitt_apply c E F 0, frameEvaluation_eq c E F 0, FixedCech.integral_of_coordinates c F hcoord ?_⟩
  intro y g
  unfold stageRestriction
  erw [← hl]
  exact FixedCech.frameNerveIntegral_base c E F y g

end Fixed

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

/-- The scalar identity on all fixed-frame fibre powers. -/
theorem FixedCech.preservesConstants (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))] :
    FixedCech.PreservesConstants c E F :=
  FixedCech.preservesConstants_of_integral c E F (fixedIntegralZero c F)

section
variable (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- The canonical comparison before décalage. -/
def canonicalFixedFrameCechArrow :
    frameCochains c E F ⟶ formalProEtaleSections c (smoothModel c E) :=
  FixedCech.fixedFrameCechArrowOfConstants c E F (FixedCech.preservesConstants c E F)

/-- The canonical comparison after décalage. -/
def canonicalFixedFrameToFormal :
    frameDecalage c E F ⟶ formalSections c (smoothModel c E) :=
  FixedCech.fixedFrameToFormalOfConstants c E F (FixedCech.preservesConstants c E F)

/-- The canonical comparison uses the proved preservation of constants. -/
theorem canonicalFixedFrameCechArrow_eq : canonicalFixedFrameCechArrow c E F =
    FixedCech.fixedFrameCechArrowOfConstants c E F (FixedCech.preservesConstants c E F) := by
  unfold canonicalFixedFrameCechArrow
  rfl

/-- Factor the canonical comparison into its two named legs. -/
theorem canonicalFixedFrameToFormal_eq : canonicalFixedFrameToFormal c E F =
    frameToProEtale c E F (canonicalFixedFrameCechArrow c E F) ≫
      proEtaleToFormalSections c (smoothModel c E) :=
  FixedCech.fixedFrameToFormalOfConstants_eq c E F _

end

theorem periodNormalization : PeriodCech.Normalization c :=
  fun {_} F s _ => periodIntegralZero c F s

/-- The enlarged Čech comparison. -/
def periodCechToModel {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    (liftComplex (Ainf c)).obj (continuousCochains c (coeff c F) (periodUnits c F s)) ⟶
      formalProEtaleSections c (smoothModel c E) :=
  periodCechToModelOfIntegral c (periodNormalization c) F s

/-- Paper: BS Theorem 17.2, p. 117. The affine isomorphism, its naturality,
and its comparison with direct restriction after inverting μ. -/
structure PrismaticAOmegaComparisonData where
  iso : ∀ E : smoothZ.FullSubcategory, (qSections (.period c)).obj E ≅
    formalSections c (smoothModel c E)
  natural : ∀ {E B : smoothZ.FullSubcategory} (u : E ⟶ B),
    (qSections (.period c)).map u ≫ (iso B).hom =
      (iso E).hom ≫ formalSections_pullback c (smoothModel c B) (smoothModel c E)
        (smoothModelMap c u) (smoothModelMap_over c u)
  localized_eq : ∀ {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))],
    (invertMu (periodMu c)).map (iso E).hom ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu (periodMu c)).map (directContinuous c F s ≫ periodCechToModel c F s)

/-- Paper: BS Theorem 17.2, p. 117. Existence of the comparison data. -/
@[expose] def PrismaticAOmegaComparison : Prop := Nonempty (PrismaticAOmegaComparisonData c)

/-- Reuse the affine and degree-zero consequences. -/
def PrismaticAOmegaComparisonData.toIntegral (a : PrismaticAOmegaComparisonData c) :
    PrismaticAOmegaComparisonDataOfIntegral c (periodNormalization c) :=
  ⟨a.iso, a.natural, a.localized_eq⟩

/-- Defining formula for `periodCechToModel`. -/
theorem periodCechToModel_eq {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    periodCechToModel c F s =
      periodCechToModelOfIntegral c (periodNormalization c) F s := by
  rfl

end Masullo.Foundations.PrismaticSite.AOmega
