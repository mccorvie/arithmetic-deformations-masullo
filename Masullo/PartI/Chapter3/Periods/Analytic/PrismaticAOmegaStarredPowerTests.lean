module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPowerCompletion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Tests

/-!
# The labelled Kummer tower as a diagram of pointed Witt tests

Paper: Complete, I.3.5.3.1, p. 102. The diagram receives the
geometric coordinate nerve via the given inclusion of coordinates.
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

/-- The pointed test of the labelled power. -/
@[expose] def point (k : ℕ) : Tests :=
  wittPoint c (sc k) (reg_nerve c b V k) (model c F k) (fun _ => rfl)

variable {k l m : ℕ}

/-- Pullback between the pointed tests of the labelled tower. -/
def arrow (σ : Fin (k+1) → Fin (l+1)) : point c F k ⟶ point c F l :=
  wittPointMap c (sc k) (reg_nerve c b V k) (model c F k)
    (sc l) (reg_nerve c b V l) (model c F l)
    (fun _ => rfl) (fun _ => rfl) (operator c b V σ) (operator_model c F σ)

theorem arrow_apply (σ : Fin (k+1) → Fin (l+1)) (x : YV k) :
    (arrow c F σ).hom.map.right.hom.toRingHom x = EtaleKummerTower.periodMap q (operator c b V σ) x :=
  wittPointMap_apply c (sc k) (reg_nerve c b V k) (model c F k)
    (sc l) (reg_nerve c b V l) (model c F l)
    (fun _ => rfl) (fun _ => rfl) (operator c b V σ) (operator_model c F σ) x

private theorem test_ext {r : Nat.Primes} [Fact r.val.Prime] {A : QBase r}
    {R : smoothZ.FullSubcategory} {W₁ W₂ : ((qPoints A).obj (op R)).Elements}
    {f g : W₁ ⟶ W₂} (h : ∀ x, f.hom.map.right.hom.toRingHom x =
      g.hom.map.right.hom.toRingHom x) : f = g := by
  apply Functor.Elements.hom_ext
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (RingHom.ext h)

theorem arrow_id (k : ℕ) : arrow c F (k := k) (l := k) id = 𝟙 _ := by
  apply test_ext
  intro x
  refine (arrow_apply c F (k := k) (l := k) id x).trans ?_
  have e : operator c b V (k := k) id = RingHom.id _ := RingHom.ext (operator_id c b V)
  rw [e, periodMap_id]
  exact (Prism.Hom.id_apply _ _).symm

theorem arrow_comp (σ : Fin (k+1) → Fin (l+1)) (τ : Fin (l+1) → Fin (m+1)) :
    arrow c F σ ≫ arrow c F τ = arrow c F (τ ∘ σ) := by
  apply test_ext
  intro x
  refine (Prism.Hom.comp_apply (arrow c F τ).hom.map.right.hom
    (arrow c F σ).hom.map.right.hom x).trans ?_
  refine (congrArg (arrow c F τ).hom.map.right.hom.toRingHom
    (arrow_apply c F σ x)).trans ((arrow_apply c F τ _).trans ?_)
  refine Eq.trans ?_ (arrow_apply c F (τ ∘ σ) x).symm
  exact period_comp (r := q) _ _ _ (RingHom.ext (operator_comp c b V σ τ)) x


/-- The cosimplicial diagram on the labelled Kummer tower. -/
@[expose] def diagram : SimplexCategory ⥤ Tests where
  obj n := point c F n.len
  map f := arrow c F f.toOrderHom
  map_id n := arrow_id c F n.len
  map_comp f g := (arrow_comp c F f.toOrderHom g.toOrderHom).symm

/-- Reindexing of towers lifts to the pointed Witt tests. -/
def move (k : ℕ) : FrameNerve.point c F k ⟶ point c F k :=
  wittPointMap c (sc₁ k) (framePower_regular c E F k) (FrameNerve.model c F k)
    (sc k) (reg_nerve c b V k) (model c F k)
    (fun _ => rfl) (fun _ => rfl) (pull c F k) (fun _ => rfl)

theorem move_apply (k : ℕ) (x : Tₖ k) :
    (move c F k).hom.map.right.hom.toRingHom x = EtaleKummerTower.periodMap q (pull c F k) x :=
  wittPointMap_apply c (sc₁ k) (framePower_regular c E F k) (FrameNerve.model c F k)
    (sc k) (reg_nerve c b V k) (model c F k)
    (fun _ => rfl) (fun _ => rfl) (pull c F k) (fun _ => rfl) x

theorem move_natural (σ : Fin (k+1) → Fin (l+1)) :
    FrameNerve.arrow c F σ ≫ move c F l = move c F k ≫ arrow c F σ := by
  apply test_ext
  intro x
  refine (Prism.Hom.comp_apply (move c F l).hom.map.right.hom
    (FrameNerve.arrow c F σ).hom.map.right.hom x).trans ?_
  refine (congrArg (move c F l).hom.map.right.hom.toRingHom
    (FrameNerve.arrow_apply c F σ x)).trans ((move_apply c F l _).trans ?_)
  refine Eq.trans ?_ (Prism.Hom.comp_apply (arrow c F σ).hom.map.right.hom
    (move c F k).hom.map.right.hom x).symm
  refine Eq.trans ?_ ((congrArg (arrow c F σ).hom.map.right.hom.toRingHom
    (move_apply c F k x)).trans (arrow_apply c F σ _)).symm
  refine (period_comp (r := q) _ _ _ (pull_natural c F σ) x).trans ?_
  exact (period_comp (r := q) _ _ _ rfl x).symm

/-- The natural transformation on all simplices. -/
@[expose] def fromFrame : FrameNerve.diagram c F ⟶ diagram c F where
  app i := move c F i.len
  naturality _ _ f := move_natural c F f.toOrderHom

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
