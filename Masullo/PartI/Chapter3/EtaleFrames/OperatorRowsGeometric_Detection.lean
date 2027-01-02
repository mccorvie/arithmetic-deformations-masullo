module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Augmentation
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Reflection
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalNaturality_Arrow
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulDetected_Marked
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Closed

/-!
# Both arrows after décalage over the lifted coefficient ring

Paper: Complete I.3.5.3.1, pp. 102–103. The cover criterion on one marked chart suffices for the augmented Witt nerve and the comparison to the formal sections. Separate the two maps on their actual objects.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "Qb" => QBase.period c


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Marked

attribute [local instance] good modelNonunit

open BEDecalage.Residue HomologicalComplex Masullo.ADI.Scholze BEPeriods
open DirectComparison DirectComparison.Refinement OperatorEmpty.Boundary
open Limits WithTerminal

local notation "W" => Ainf c
local notation "RW" => CommRingCat.of W
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "μ" => BEPeriods.parameter c
local notation "e" => ComplexShape.embeddingUpNat
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of W)
local notation "η₀" => etaComplex («R» := Ainf c) (BEPeriods.parameter c)
local notation "CC" X:max => continuousCochains c (EnlargedKummer.coeff c (Marked.frame X))
  (periodUnits c (Marked.frame X) (Marked.units X))

open GlobalComparison DerivedCategory
local notation "L" => (ModuleCat (LargeRing (Ainf c)) : Type 2)
local notation "Lg" => largeMod (Ainf c)
local notation "LR" => Functor.mapHomologicalComplex (Lg) (ComplexShape.up ℕ)
local notation "CW" X:max => PeriodCech.wittCech c (Marked.frame X) (Marked.units X)

open FixedCech ConstantsArrow ConstantsAssembly DirectComparison.BasePowers
open Analytification AnalyticEtale
open BEDecalage PullbackClosure NormalizedLimit
attribute [local instance] analyticPowerLimits analyticPowerPreserves fibreTarget
attribute [local instance 2000] frameSheafify frameGrothendieck
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "Lower" => (ModuleCat.restrictScalars (largeUp W) : L ⥤ N)
local notation "Rbig" => (ULift (Ainf c) : Type 1)
local notation "Jbig" X:max => ProEtale.analyticTopology (affineGeneric c (Marked.base X))
  (affineGeneric_isLocallyNoetherianAnalytic c (Marked.base X))
local notation "modBig" X:max => analyticPeriodModule c
  (affineGenericScalars c (Marked.base X)) (affineGeneric_isLocallyNoetherianAnalytic c (Marked.base X))
local notation "proTop" X:max => ProEtale.analyticTopology
  (ModelCover.rigid (smoothModel c (Marked.base X))) (rigid_analytic (smoothModel c (Marked.base X)))
local notation "D" F:max => CategoryTheory.Functor.mapDerivedCategory F

open FormalLeg.PushComposition ProperPullback PullbackFinal InvertMu
open AlgebraicGeometry (Scheme Spec)
open Masullo.Complete.BettiLattices
attribute [local instance 10000] directSheafify
local notation "ShiftEta" => moduleLEta (periodMu c)
local notation "ηL" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))
local notation "Dlow" => CategoryTheory.Functor.mapDerivedCategory (Lower)

/-- The last formal open, used for the comparison on sections. -/
def formalTop {Y : Scheme.{0}} {r : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (_ : ModelCover r) :
    @IsTerminal (FormalOpens (formalSpace r)) _ ⟨⊤⟩ :=
  IsTerminal.ofUniqueHom (fun U => homOfLE (show U.down ≤ ⊤ from le_top))
    (fun _ _ => Subsingleton.elim _ _)

/-- The second arrow, in the section model using sheaf décalage. -/
@[expose] def geometricFormal (X : Marked c) :
    (ShiftEta).obj (proSections c X) ⟶ ProperPullback.etaSections c (smoothModel c X.base) :=
  liftedComparison c (smoothModel c X.base) (formalTop c (smoothModel c X.base))

theorem geometricAugment_iso (X : Marked c) (h : CoverCriterion c X) :
    IsIso ((ShiftEta).map (geometricAugment c X)) := by
  have := PointwiseEta.reflectsLower W
  apply PointwiseEta.left (Dlow) (ShiftEta) (ηL)
    (largeModuleLEtaIso W (periodMu c)) (geometricAugment c X)
  erw [lower_geometricAugment c X]
  exact witt_of_covers c X h

theorem geometricFormal_iso (X : Marked c) (h : CoverCriterion c X) :
    IsIso (geometricFormal c X) := by
  have := PointwiseEta.reflectsLower W
  let Z := smoothModel c X.base
  exact PointwiseEta.right (Dlow) (geometricFormal c X)
    (proEtaleToFormalSections c Z) ((Dlow).mapIso (etaPresentation c Z))
    ((Functor.isoWhiskerRight (scalarCancellation W) ((ShiftEta) ⋙ Dlow)).app (proSections c X))
    (comparison_presented c Z (formalTop c Z))
    (FormalLeg.legTwo_isIso_of_mayerVietoris c X.base (formalCriterion_of_cover c X h))

theorem geometricRow_iso (X : Marked c) (h : CoverCriterion c X) :
    IsIso ((ShiftEta).map (geometricAugment c X) ≫ geometricFormal c X) := by
  have := geometricAugment_iso c X h
  have := geometricFormal_iso c X h
  exact IsIso.comp_isIso

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
