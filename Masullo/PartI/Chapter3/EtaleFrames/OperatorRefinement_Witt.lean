module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Ready

/-!
# Reduction to ordinary Witt Čech complexes

Paper: Complete I.3.5.3.1, pp. 102–103. Remove the cochain presentation at every finite enlargement, using the actual integral comparison of the period tower.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PeriodCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison FixedCech
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance 2000] frameSheafify frameGrothendieck

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U

local instance markedWittExtensionLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k

local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

attribute [local instance] periodNerve_nonunit

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "W" => WittVector q (PreTilt B q)

local instance weakWittExtension : TopologicalSpace W := weakTopology c b U
local instance ringWittExtension : IsTopologicalRing W := topologicalWitt c b U


open DerivedCategory HomologicalComplex ComplexShape Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

private theorem removeIso {C T : Type*} [Category* C] [Category* T]
    (Φ : C ⥤ T) {A B₁ B₂ B₃ : C} (i : A ≅ B₁) (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃) (hf : IsIso f) :
    IsIso (Φ.map (i.hom ≫ f ≫ g)) ↔ IsIso (Φ.map g) := by
  rw [Functor.map_comp, isIso_comp_left_iff, Functor.map_comp, isIso_comp_left_iff]

theorem enlargement_iff_constants (ha : AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E))
    (h : PreservesConstants c F s) :
    IsIso ((η).map (periodCechToModelOfConstants c F s h)) ↔
      IsIso ((η).map (wittCechToModel c F s)) := by
  have hi := enlarged_iso c F s ha h
  have he : IsIso (extendMap (toWittCech c F s h) embeddingUpNat) :=
    @Functor.map_isIso _ _ _ _ _ _ (embeddingUpNat.extendFunctor _) _ hi
  let Ψ := ModuleCat.restrictScalars.{1} (largeUp (Ainf c))
  let Φ := Q ⋙ Ψ.mapDerivedCategory
  rw [periodCechToModelOfConstants_eq]
  exact removeIso η (liftCochains (Ainf c) (continuousCochains c b U))
    (Φ.map (extendMap (toWittCech c F s h) embeddingUpNat))
    (wittCechToModel c F s) (@Functor.map_isIso _ _ _ _ _ _ Φ _ he)

/-- The enlarged Čech comparison can be tested on Witt vectors. -/
theorem enlargement_iff (ha : AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E)) :
    IsIso ((η).map (periodCechToModel c F s)) ↔
      IsIso ((η).map (wittCechToModel c F s)) := by
  rw [periodCechToModel_eq, periodCechToModelOfIntegral_eq, enlargement_iff_constants c F s ha]


end Masullo.Foundations.PrismaticSite.AOmega.PeriodCech
