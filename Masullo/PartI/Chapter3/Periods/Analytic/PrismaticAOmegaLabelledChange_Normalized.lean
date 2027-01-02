module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLabelledChange_Division
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Pairs

/-!
# The completed source and the marked slots

Paper: Complete I.3.5.3.1, pp. 102–103. The map from Taylor sections through the frame presentation is the restriction through the stabilized period blocks. The chain level square passes through the derived functor.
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

private theorem map_three {C U : Type*} [Category* C] [Category* U] (T : C ⥤ U)
    {X Y Z W : C} {x : X ⟶ Y} {y : Y ⟶ Z} {z : Z ⟶ W} {w : X ⟶ W}
    (h : x ≫ y ≫ z = w) :
    T.map x ≫ T.map y ≫ T.map z = T.map w := by
  rw [← T.map_comp, ← T.map_comp, h]

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => coeff c F
local notation "V" => units c F
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "Gₛ" => gamma q (VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)) 𝒪[Cyclo.C c]
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid
local notation "YV" k:max => WittVector q (PreTilt (N k) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)

open scoped TensorProduct Simplicial
local notation "nL" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "W₀" => WittVector q (PreTilt O q)
local notation "W" => WittVector q (PreTilt T q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
attribute [local instance] wNerve rNerve

open GlobalComparison
variable (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
local notation "Z" => periodUnits c F s
local notation "G₃" => gamma q s.val.card O
local notation "K₃" => kummerRepresentation c b Z
local notation "W₃" => WittVector q (PreTilt (Completed c b Z) q)
local notation "τ" => project c (location c F s)
local notation "pr" => project c (Fin.castAdd (Finset.card F.units) :
  Fin (VerySmallFrame.d F) → Fin (VerySmallFrame.d F + Finset.card F.units))

variable {k : ℕ}

open Masullo.Foundations.ChartSite
variable (D : Stabilized F)
local notation "φ" => JacksonLog.fibre E
local notation "P" => framePolynomial Qb F
local notation "R" => present c D.q E φ
variable [d₀ : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Scholze.ToricNerve
open Masullo.ADI.Scholze Hab.PeriodNormalization Hab.TaylorBaseChange
attribute [local instance] blockValuationNonunit blockValuationComplete periodEnvelopes

open AlgebraicTopology NormalizedLimit Masullo.ADI.Scholze
attribute [local instance] labelledBase periodNerve_nonunit scalarTopology scalarDiscrete
  IntegralQPeriod.weakEvaluation IntegralQPeriod.ringEvaluation
local notation "M₀" => levelModules (smallNerve Qb E (framePolynomial Qb F))
local notation "M₁" => levelModules (smallNerve Qb E (present c D.q E (JacksonLog.fibre E)))
local notation "entry" => nerveModulesMap (IntegralLift.Positions.algebras (positions c F D))
local notation "e" => ComplexShape.embeddingUpNat
local notation "nmap" => HomologicalComplex.extendMap (normMap (entry)) e
local notation "cmap" => HomologicalComplex.extendMap (toEnlargement c F s) e

local notation "iso₀" => periodBlockNerveIso c D.q E φ
local notation "emb" => normMap (nerveModulesMap (Iso.hom (iso₀)))
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat W₀)
local notation "CE" => HomologicalComplex.extendMap (toEnlargement c F s) ComplexShape.embeddingUpNat

open IntegralLift DerivedCategory
local notation "SM" => smallNerve Qb E (present c D.q E (JacksonLog.fibre E))
local notation "a" => IntegralLift.Positions.algebras (positions c F D)
local notation "η" => largeModuleLEta W₀ μ
local notation "Lat" => liftComplex W₀
local notation "CC" => continuousCochains c b V
local notation "CC₃" => continuousCochains c b Z

theorem taylor_normalized :
    (taylorQ c).hom.app E ≫ toNormalized c F ≫ liftNormalizedMap (a) =
      (labelledComparison c D.q E φ).hom ≫ liftNormalizedMap (iso₀).hom := by
  have h : (taylorQ c).hom.app E ≫ smallRes Qb E R =
      (labelledComparison c D.q E φ).hom ≫
        liftNormalizedMap (iso₀).hom ≫ (normalizationLimit SM).hom :=
    (taylorQ_restrict_period c D.basis).trans
      (congrArg ((labelledComparison c D.q E φ).hom ≫ ·) (periodLabelledN_hom c D.q E φ))
  unfold toNormalized
  erw [Category.assoc, (positions c F D).normalized, ← Category.assoc, h,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

theorem marked_derived :
    liftNormalizedMap (a) ≫ (Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory).map (dividedOrdinary c F D) ≫ (Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory).map ((etaComplex μ).map (CE)) =
      (Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory).map (kummer c F s) :=
  map_three (Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory)
    (dividedOrdinary_toEnlargement c F s D)

theorem blocks_derived :
    liftNormalizedMap (iso₀).hom ≫ (Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory).map (dividedOrdinary c F D) = (Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory).map (dividedBlocks c F D) :=
  ((Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory).map_comp ((Ext).map (emb)) (dividedOrdinary c F D)).symm.trans
    (congrArg (Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory).map (dividedBlocks_eq c F D).symm)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
