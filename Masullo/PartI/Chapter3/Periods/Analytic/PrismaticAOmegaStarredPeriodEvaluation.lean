module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodLifts
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.PeriodEnvelopeLocal

/-!
# Evaluating the small period nerve on the labelled tests

Paper: Complete, I.3.5.3.1, p. 102. Compare geometric restriction with
the map given by the chosen lifts of the regular presentation.
-/

public section
noncomputable section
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

open Masullo.Foundations.ChartSite
open scoped TensorProduct Simplicial
variable (D : Stabilized F)
local notation "φ" => JacksonLog.fibre E
local notation "P₀" => present c D.q E φ
local notation "P₁" => coefficients (FrameNerve.diagram c F)
local notation "P₂V" => coefficients (diagram c F)

/-- The map from the geometric frame to the labelled tests on functions. -/
@[expose] def frameChange : P₁ ⟶ P₂V :=
  Functor.whiskerRight (fromFrame c F)
    (Functor.Elements.π ((qPoints Qb).obj (op E)) ⋙ QTest.forget Qb ⋙ underAlgebras (Qb).P)

theorem restrict_change_frame :
    restrict (FrameNerve.diagram c F) ≫ nerveTotalMap (frameChange c F) =
      restrict (diagram c F) :=
  restrict_change (fromFrame c F)

variable {m : SimplexCategory}

/-- Extend the given choice of lifts by the pointed universal property. -/
@[expose] def evaluate (env₀ : SmallEnvelope Qb E P₀ m) : env₀.test ⟶ point c F m.len :=
  muZero env₀ (lifts c F D m)

theorem evaluate_X (env₀ : SmallEnvelope Qb E P₀ m) (i j) :
    (evaluate c F D env₀).hom.map.right.hom.toRingHom (env₀.lift.x i j) = generator c F D i j :=
  muZero_apply env₀ (lifts c F D m) i j

variable [d : SmallEnvelopes (.period c) E (present c D.q E (JacksonLog.fibre E))]

/-- All maps on the specified generators are natural. -/
@[expose] def evaluation : SmallEnvelopes.tests Qb E P₀ ⟶ diagram c F where
  app m := evaluate c F D (d.env m)
  naturality {m n} f := by
    let y := lifts c F D n
    let z : QLifts Qb E P₀ m (point c F n.len) :=
      ⟨fun i => y.x (f.toOrderHom i), fun i => y.delta (f.toOrderHom i),
        fun i => y.reduce (f.toOrderHom i)⟩
    let u := arrow c F f.toOrderHom
    let w := evaluate c F D (d.env m)
    let r := evaluate c F D (d.env n)
    let v := SmallEnvelopes.operator Qb E P₀ f
    refine ((d.env m).universal _ z).unique ?_ ?_
    · intro i j
      exact (Prism.Hom.comp_apply r.hom.map.right.hom v.hom.map.right.hom _).trans
        ((congrArg r.hom.map.right.hom.toRingHom
          (SmallEnvelopes.operator_apply Qb E P₀ f i j)).trans
            (evaluate_X c F D (d.env n) (f.toOrderHom i) j))
    · intro i j
      exact (Prism.Hom.comp_apply u.hom.map.right.hom w.hom.map.right.hom _).trans
        ((congrArg u.hom.map.right.hom.toRingHom (evaluate_X c F D (d.env m) i j)).trans
          (generator_operator c F D f.toOrderHom i j))

/-- Evaluation on the cosimplicial algebras. -/
@[expose] def comparison : smallNerve Qb E P₀ ⟶ P₂V :=
  Functor.whiskerRight (evaluation c F D)
    (Functor.Elements.π ((qPoints Qb).obj (op E)) ⋙ QTest.forget Qb ⋙ underAlgebras (Qb).P)

theorem restrict_square :
    smallRes Qb E P₀ ≫ nerveTotalMap (comparison c F D) =
      restrict (FrameNerve.diagram c F) ≫ nerveTotalMap (frameChange c F) := by
  rw [restrict_change_frame, ← restrict_small]
  exact restrict_change (evaluation c F D)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
