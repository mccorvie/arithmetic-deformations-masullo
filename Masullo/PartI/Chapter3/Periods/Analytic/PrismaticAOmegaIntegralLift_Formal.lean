module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Identification
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameNormalization

/-!
# Integral evaluation on an enlarged frame

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. Apply the existing pro-étale
Čech and formal sections arrows after the integral lift. The normalization is the one for the
comparison on the actual period nerve.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open CategoryTheory.Limits Masullo.ADI.Scholze IntegralQPeriod
open PeriodChart Masullo.Foundations.ChartSite
variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Qb" => QBase.period c
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt B q)
local notation "P" => framePolynomial (QBase.period c) F
local notation "ι" => towerScalars c b U

open scoped Simplicial
open NormalizedLimit
variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
local notation "V" n:max => (d.env ⦋n⦌)
local notation "M" => levelModules (smallNerve Qb E P)
local notation "CC" => continuousCochains c b U
local notation "H" k:max => (Fin k → G)

attribute [local instance] HasDerivedCategory.standard

open InvertMu GlobalComparison DirectComparison
local notation "loc" => invertMu (periodMu c)
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

local notation "D" => smoothModel c E

/-- An integral arrow from q-crystalline cohomology to formal AΩ sections,
using the chosen family of units. -/
@[expose] def toFormal :
    (qSections Qb).obj E ⟶ formalSections c D :=
  toContinuousEta c F s ≫ (η).map (periodCechToModel c F s) ≫
    proEtaleToFormalSections c D

theorem normalized :
    (loc).map (toFormal c F s) ≫ (formalToProEtaleLocalized c E).hom =
      (loc).map (directContinuous c F s ≫ periodCechToModel c F s) := by
  have h : (loc).map (proEtaleToFormalSections c D) ≫
      (formalToProEtaleLocalized c E).hom =
      (removeEta (periodMu c)).hom.app (formalProEtaleSections c D) := by
    rw [← legTwoDefect_fac, FormalLeg.legTwoDefect_eq_one, Category.comp_id]
  have he := (removeEta (periodMu c)).hom.naturality (periodCechToModel c F s)
  unfold toFormal
  erw [(loc).map_comp, (loc).map_comp _ (proEtaleToFormalSections c D),
    Category.assoc, Category.assoc, h, he, ← Category.assoc, remove_continuous,
    (loc).map_comp _ (periodCechToModel c F s)]
  rfl

theorem agrees_after_localization
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))] :
    (loc).map (toFormal c F s) = (loc).map (FrameMap.map c F) := by
  apply (cancel_mono (formalToProEtaleLocalized c E).hom).mp
  exact (normalized c F s).trans (FrameMap.normalized c F s).symm

theorem toFormal_isIso (h : QuasiIso (kummer c F s))
    (hc : IsIso ((η).map (periodCechToModel c F s)))
    (hf : IsIso (proEtaleToFormalSections c D)) :
    IsIso (toFormal c F s) :=
  IsIso.comp_isIso' (toContinuousEta_isIso c F s h) (IsIso.comp_isIso' hc hf)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
