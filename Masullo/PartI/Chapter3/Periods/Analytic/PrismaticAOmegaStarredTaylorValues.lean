module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredBlockValues

/-!
# Agreement of the Taylor and Jackson points

Paper: Complete, I.3.5.3.1, p. 102. After stabilization, restriction to
an arbitrary tuple of edges on the larger tower evaluates the original
completed Taylor coefficients at the prescribed translates.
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

/-- The completed scalars of the Taylor coefficients are the polynomial constants. -/
private theorem coefficient_algebraMap {e : ℕ} {R : Type} [CommRing R] [Algebra S₀ R]
    (V₀ : ToricPresentation e R) (a : S₀) :
    algebraMap Sh (Affine.coefficient V₀) (algebraMap S₀ Sh a) = V₀.polynomial (MvPolynomial.C a) := by
  change (OrderRing.localD _ _).completedBaseMap (AdicCompletion.of _ S₀ a) = _
  exact congrArg (OrderRing.localD _ _).HSystem.of
    ((AdicCompletion.mapₐ_of _ _ a).trans
      ((toCompletion (V₀.Bf V₀.J)).commutes (algebraMap S₀ _ a)))


theorem sample_C (g : Hₛ n) (s : S₀) :
    sample c F D g (periodPolynomial c Dₙ (MvPolynomial.C s)) =
      wittScalar c (towerBase c b V) s := by
  let f : S₀ →+* W := (sample c F D g).comp ((periodPolynomial c Dₙ).comp MvPolynomial.C)
  have e : f = wittScalar c (towerBase c b V) :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) (sample_parameter c F D g)
  exact RingHom.congr_fun e s

/-- The point obtained first by inclusion and then evaluation in the period envelope. -/
@[expose] def sampleTaylor (g : Hₛ n) : (Mₙ).coeff →+* W :=
  (sample c F D g).comp ((BlockEvaluation.specialize c Dₙ).comp
    (D.inclusion.app ⦋n⦌).hom.toRingHom)

theorem sampleTaylor_C (g : Hₛ n) (s : S₀) :
    sampleTaylor c F D g ((Mₙ).polynomial (MvPolynomial.C s)) =
      wittScalar c (towerBase c b V) s := by
  have e : (D.inclusion.app ⦋n⦌).hom ((Mₙ).polynomial (MvPolynomial.C s)) =
      (Chart.pres Dₙ).polynomial (MvPolynomial.C s) := by
    rw [← coefficient_algebraMap, ← coefficient_algebraMap]
    exact (D.inclusion.app ⦋n⦌).hom.commutes (algebraMap S₀ Sh s)
  exact (congrArg ((sample c F D g).comp (BlockEvaluation.specialize c Dₙ)) e).trans
    ((congrArg (sample c F D g)
      (BlockEvaluation.specialize_polynomial c Dₙ (MvPolynomial.C s))).trans (sample_C c F D g s))

theorem sampleTaylor_X (g : Hₛ n) (i : Fin (n+1)) (j : Fin (rF)) :
    sampleTaylor c F D g ((Mₙ).polynomial (MvPolynomial.X (finProdFinEquiv (i,j)))) =
      AOmega.wittAction c b V (Fin.partialProd g i) (towerTeich c b V j) := by
  have e := Affine.substitution_X U₀ D.T _ (Fin.castAdd D.e) D.special n i j
  refine (congrArg ((sample c F D g).comp (BlockEvaluation.specialize c Dₙ)) e).trans ?_
  refine (congrArg (sample c F D g) (BlockEvaluation.specialize_polynomial c Dₙ
    (MvPolynomial.X (finProdFinEquiv (i, Fin.castAdd D.e j))))).trans ?_
  rw [sample_X, D.value_left c]

theorem sampleTaylor_eq (g : Hₛ n) :
    sampleTaylor c F D g = (Pt).coordinates.val n (Fin.partialProd g) :=
  ((Pt).coordinates.unique (Fin.partialProd g) (sampleTaylor c F D g)
    (sampleTaylor_C c F D g) (sampleTaylor_X c F D g)).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
