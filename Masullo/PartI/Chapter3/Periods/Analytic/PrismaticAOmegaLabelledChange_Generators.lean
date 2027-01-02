module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLabelledChange_Edges
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodEvaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementTensor

/-!
# Restricting the labelled evaluation to the frame polynomial

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the composite on each marked generator and use the universal property of the small envelope.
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

theorem generator_toEdge (i : Fin (k+1)) (j : Fin F.units.card) (g : Fin k → G₃) :
    (toEdge c F s g).hom.map.right.hom.toRingHom
        (generator c F D i ((positions c F D).slot j)) =
      AOmega.wittAction c b Z (Fin.partialProd g i)
        (normalizedTeich c b Z (integralSlot Qb F s j)) := by
  refine (toEdge_apply c F s g _).trans ?_
  refine (congrArg (largerWitt c F s)
    (generator_point c F D i ((positions c F D).slot j) (τ ∘ g))).trans ?_
  rw [← Refinement.partial_project c (location c F s) g i,
    largerWitt_action c F s, value_slot c F s D j]

theorem evaluation_toEdge (m : SimplexCategory) (g : Fin m.len → G₃) :
    (positions c F D).tests.app m ≫ evaluate c F D (d₁.env m) ≫ toEdge c F s g =
      smallWitt c F s (d₀.env m) (Fin.partialProd g) := by
  apply muZero_unique
  intro i j
  let f := (positions c F D).tests.app m
  let r := evaluate c F D (d₁.env m)
  let t := toEdge c F s g
  refine (Prism.Hom.comp_apply (r ≫ t).hom.map.right.hom f.hom.map.right.hom _).trans ?_
  refine (congrArg (r ≫ t).hom.map.right.hom.toRingHom
    ((positions c F D).tests_apply m i j)).trans ?_
  refine (Prism.Hom.comp_apply t.hom.map.right.hom r.hom.map.right.hom _).trans ?_
  refine (congrArg t.hom.map.right.hom.toRingHom
    (evaluate_X c F D (d₁.env m) i ((positions c F D).slot j))).trans ?_
  exact generator_toEdge c F s D i j g

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
