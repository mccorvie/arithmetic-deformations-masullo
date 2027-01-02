module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLabelledChange_Normalized

/-!
# Integral change of presentation in the large universe

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the actual arrow to décalage of continuous cochains, for every finite enlargement of the completed units. No cancellation after inverting the parameter is used.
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

private theorem after_change {C : Type*} [Category* C]
    {T A B N Y X Z L M : C} {f : T ⟶ A} {u : A ⟶ B} {v : B ⟶ N}
    {g : T ⟶ Y} {w : Y ⟶ N} {h : N ⟶ X} {d : X ⟶ Z}
    {k : B ⟶ Z} {b₀ : Y ⟶ X} {r : X ⟶ L} {r' : Z ⟶ M} {z : L ⟶ M}
    (a₀ : f ≫ u ≫ v = g ≫ w) (a₁ : v ≫ h ≫ d = k)
    (a₂ : w ≫ h = b₀) (a₃ : d ≫ r' = r ≫ z) :
    f ≫ u ≫ k ≫ r' = (g ≫ b₀ ≫ r) ≫ z := by
  rw [← a₁, Category.assoc, Category.assoc, a₃, ← Category.assoc u v,
    ← Category.assoc f, a₀, Category.assoc, ← Category.assoc w, a₂,
    Category.assoc, Category.assoc]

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

/-- The comparison with the décalage of the labelled complex. -/
@[expose] def labelledEta :=
  (labelledComparison c D.q E φ).hom ≫ (Q ⋙ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory).map (dividedBlocks c F D) ≫
    (raisePair μ ((CC).extend e)).hom

theorem marked_continuous :
    (taylorQ c).hom.app E ≫ toContinuousEta c F s =
      labelledEta c F D ≫ (η).map ((Lat).map (toEnlargement c F s)) :=
  after_change (taylor_normalized c F D) (marked_derived c F s D)
    (blocks_derived c F D) (raisePair_natural μ (CE))

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
