module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLabelledChange_Generators
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedEdges_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Normalized

/-!
# The marked square on normalized cochains

Paper: Complete I.3.5.3.1, pp. 102–103. Compute both cochain maps on an arbitrary tuple, retaining the undivided maps for use with integral décalage.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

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
  [d₁ : SmallEnvelopes (.period c) E (present c D.q E (JacksonLog.fibre E))]

open AlgebraicTopology NormalizedLimit Masullo.ADI.Scholze
attribute [local instance] labelledBase periodNerve_nonunit scalarTopology scalarDiscrete
  IntegralQPeriod.weakEvaluation IntegralQPeriod.ringEvaluation
local notation "M₀" => levelModules (smallNerve Qb E (framePolynomial Qb F))
local notation "M₁" => levelModules (smallNerve Qb E (present c D.q E (JacksonLog.fibre E)))
local notation "entry" => nerveModulesMap (IntegralLift.Positions.algebras (positions c F D))
local notation "e" => ComplexShape.embeddingUpNat
local notation "nmap" => HomologicalComplex.extendMap (normMap (entry)) e
local notation "cmap" => HomologicalComplex.extendMap (toEnlargement c F s) e

theorem value_toEdge (m : SimplexCategory)
    (x : (d₀.env m).test.obj.U.right.obj.carrier) (g : Fin m.len → G₃) :
    largerWitt c F s (EtaleKummerTower.periodMap q (Starred.point c b V (τ ∘ g))
        ((evaluate c F D (d₁.env m)).hom.map.right.hom.toRingHom
          (((positions c F D).tests.app m).hom.map.right.hom.toRingHom x))) =
      continuousEvaluation c F s (d₀.env m) x g := by
  refine (toEdge_apply c F s g _).symm.trans ?_
  refine Eq.trans ?_ (continuousEvaluation_apply c F s (d₀.env m) x g).symm
  rw [← evaluation_toEdge c F s D m g]
  let f := (positions c F D).tests.app m
  let r := evaluate c F D (d₁.env m)
  let t := toEdge c F s g
  symm
  exact (Prism.Hom.comp_apply (r ≫ t).hom.map.right.hom f.hom.map.right.hom x).trans
    (Prism.Hom.comp_apply t.hom.map.right.hom r.hom.map.right.hom _)

theorem ordinary_toEnlargement :
    normMap (entry) ≫ ordinary c F D ≫ toEnlargement c F s =
      inclusion (M₀) ≫ evaluationComplex c F s := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun g => ?_)
  let y : (normComplex (M₁)).X n := ((normMap (entry)).f n).hom x
  refine (toEnlargement_apply c F s n (((ordinary c F D).f n).hom y) g).trans ?_
  refine (congrArg (largerWitt c F s) (ordinary_point c F D n y (τ ∘ g))).trans ?_
  let a : (M₀).obj ⦋n⦌ := ((inclusion (M₀)).f n).hom x
  change _ = (show C(Fin n → G₃, (K₃).V) from ((evaluationComplex c F s).f n).hom a) g
  erw [QInterval.evaluation_apply c F s n a]
  exact value_toEdge c F s D ⦋n⦌ a g

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
