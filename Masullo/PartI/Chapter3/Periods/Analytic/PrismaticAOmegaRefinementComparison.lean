module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementReduction
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementEvaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementCech

/-!
# The fixed-frame Čech arrow via the enlarged tower

Paper: Complete I.3.5.3.1, p. 102. The two maps to derived global sections
agree on the nose in the derived category, before décalage.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued Simplicial
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "q" => p.val
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γ" => analyticPlus X
local notation "S" => ProEtale.analyticData X hn
local notation "φ" => EnlargedKummer.reindex c b U V _ (periodUnits_frame c F s)

local instance limitsComparisonRefinement : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

open AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow ConstantsAssembly FixedCech
open Masullo.Foundations.ChartSite.NormalizedLimit
open DerivedCategory HomologicalComplex ComplexShape

attribute [local instance 2000] frameSheafify frameGrothendieck

local notation "R" => (ULift (Ainf c) : Type 1)
local notation "a" => affineGenericScalars c E
local notation "M" => analyticPeriodModule c a hn
local notation "L" => largeMod (Ainf c)
local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k
local notation "I" => integralPresheaf S Γ


local notation "J" => ProEtale.analyticTopology X hn
local notation "u" => onNerves c F s
local notation "r" k:max => onPowers (restrictTower c F s) (Z k) (Z' k)
local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)
local notation "t" => NatTrans.app (refineCech J R u) M

theorem after_refine :
    Q.map (extendMap t embeddingUpNat) ≫ PeriodCech.cechToSections c F s R M =
      frameCechToSections c E F R M := by
  rw [PeriodCech.cechToSections_eq_fixed, frameCechToSections_eq]
  apply refineCech_derived

theorem refine_evaluation (k : ℕ) (x : (continuousCochains c b U).X k) :
    ((t).f k).hom (frameEvaluation c E F k x) =
      cochainEvaluation c F s k (((frameInflate c F s).f k).hom x) := by
  rw [refineCech_f]
  exact (evaluation_reindex c F s k x).symm

theorem via_refinement (hf : PreservesConstants c E F) (hs : PeriodCech.PreservesConstants c F s) :
    ((L).mapHomologicalComplex (.up ℕ)).map (frameInflate c F s) ≫
        PeriodCech.toWittCech c F s hs = toFrameWittCech c E F hf ≫ t := by
  refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext ?_)
  rintro ⟨x⟩
  change ((PeriodCech.toWittCech c F s hs).f k).hom
      (ULift.up (((frameInflate c F s).f k).hom x)) =
    ((t).f k).hom (((toFrameWittCech c E F hf).f k).hom (ULift.up x))
  erw [PeriodCech.toWittCech_apply, toFrameWittCech_apply]
  exact (refine_evaluation c F s k x).symm

/-- Paper: Complete I.3.5.3.1, p. 102. Inflation followed by comparison on the period
tower is the canonical fixed-frame Čech arrow to the same formal model. -/
theorem refinement :
    (liftComplex (Ainf c)).map (frameInflate c F s) ≫ periodCechToModel c F s =
      canonicalFixedFrameCechArrow c E F :=
  via_witt c F s t (via_refinement c F s) (after_refine c F s)


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
