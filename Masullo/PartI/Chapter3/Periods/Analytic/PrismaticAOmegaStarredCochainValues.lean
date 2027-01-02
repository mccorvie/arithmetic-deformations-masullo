module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredZigzag

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredTaylorValues

/-!
# Evaluation of the normalized map

Paper: Complete, I.3.5.3.1, p. 102. In every degree, the map from
regular period blocks has the expected values on the original Taylor
coefficients, by the identification of the two evaluations.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open FixedCech IntegralQPeriod IntegralSource Selection
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "Gₛ" => gamma q (VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)) 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Y" k:max => GlobalComparison.frameFibrePowers c F k
attribute [local instance] labelledLimits
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "π" => fromSmall c F
local notation "pr" => project c (Fin.castAdd (Finset.card F.units) :
  Fin (VerySmallFrame.d F) → Fin (VerySmallFrame.d F + Finset.card F.units))
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "YV" k:max => WittVector q (PreTilt (N k) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)
local notation "sc₁" k:max => RingHom.comp (FrameNerve.model c F k)
  (algebraMap (QBase.V (QBase.period c)) Model)

open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Scholze.ToricNerve
open Masullo.ADII.Scholze.PeriodEnvelope
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
open scoped TensorProduct Simplicial
attribute [local instance] blockValuationNonunit blockValuationComplete periodEnvelopes
variable (D : Stabilized F) {n : ℕ}
local notation "rF" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "φ" => JacksonLog.fibre E
local notation "P₀" => present c D.q E φ
local notation "iso₀" => periodBlockNerveIso c D.q E φ
local notation "Dₙ" => Functor.obj (cech D.q) (SimplexCategory.mk n)
local notation "W₀" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "W" => WittVector q (PreTilt T q)
local notation "Aₙ" => periodObj p c.C c.ε c.roots Dₙ
local notation "S₀" => Polynomial ℤ

open Masullo.ADII.Affine
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "U₀" => presentation F
local notation "Mₙ" => ToricPresentation.blocks U₀ n
local notation "Pt" => Frame.point c F

open Masullo.ADII.Hab.TaylorNatural ToricPresentation
attribute [local instance] wNerve rNerve labelledBase
local notation "CC" => continuousCochains c b V
local notation "PCT" => Functor.obj (periodCochains p c.C c.ε c.roots) (cech D.q)
local notation "hI" => Ideal.span (Set.singleton h)
local notation "NT" => normalize (finiteCech D.T)

theorem blockMap_val (x : (PCT).X n) (g : Hₛ n) :
    (show C(Hₛ n, W) from ((blockMap c F D).f n).hom x) g =
      sample c F D g x.val := by
  let v : YV n := ((comparison c F D).app ⦋n⦌).hom (((iso₀).hom.app ⦋n⦌).hom x.val)
  refine (congrArg (fun a : C(Hₛ n, W) => a g) (complex_value c F n v)).trans ?_
  exact (point_witt c b V v g).trans (sample_apply c F D g x.val).symm

theorem normalizedInclusion_val (x : normalizedCoeff (U₀).cech n) :
    (D.normalizedInclusion.f n
      (AdicCompletion.of hI ((normalizedCochains (U₀).cech).X n) x)).val =
      (D.inclusion.app ⦋n⦌).hom x.val := by
  let e := (exists_finiteIdentification U₀).exists.choose
  let y := AdicCompletion.of hI ((normalizedCochains (U₀).cech).X n) x
  exact (normalizeMap_apply_val D.inclusion n (e.hom.f n y)).trans
    (congrArg (D.inclusion.app ⦋n⦌) ((exists_finiteIdentification U₀).exists.choose_spec n x))

theorem evaluation_val (x : normalizedCoeff (U₀).cech n) (g : Hₛ n) :
    sample c F D g (BlockEvaluation.specialize c Dₙ (D.normalizedInclusion.f n
      (AdicCompletion.of hI ((normalizedCochains (U₀).cech).X n) x)).val) =
      (show C(Hₛ n, W) from ((Pt).ordinary.f n) x) g := by
  refine (congrArg ((sample c F D g).comp (BlockEvaluation.specialize c Dₙ))
    (normalizedInclusion_val F D x)).trans ?_
  exact (RingHom.congr_fun (sampleTaylor_eq c F D g) x.val).trans
    ((Pt).ordinary_apply n x g).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
