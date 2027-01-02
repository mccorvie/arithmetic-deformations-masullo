module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Points
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementFunctions
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredSelection
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementTensor

/-!
# Change of the integral geometric powers

Paper: Complete I.3.5.3.1–2, pp. 102–104. The integral sections are computed
in locally constant coordinates on edge tuples. This uses neither a small
envelope nor a choice of lifts of the original frame polynomial.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "C₀" => Stage(q, c, VerySmallFrame.d H, VerySmallFrame.torus H, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "b''" => EnlargedKummer.coeff c H
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t
local notation "W" => periodUnits c H v


local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "Mod₀" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E)
local notation "Mod₁" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E')
local notation "Cₛ" => Completed c b U
local notation "Cₜ" => Completed c b' V
local notation "Wₛ" => WittVector q (PreTilt Cₛ q)
local notation "Wₜ" => WittVector q (PreTilt Cₜ q)
local notation "Gₛ" => gamma q (Finset.card (Subtype.val s)) O
local notation "Gₜ" => gamma q (Finset.card (Subtype.val t)) O
local notation "P₀" => framePolynomial Qb F
local notation "Dₛ" => normalizedPoint c F s
local notation "Dₜ" => normalizedPoint c G t
local notation "vₜ" => RingHom.comp (modelToTower c G t)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]


open DirectComparison.Refinement DirectComparison.Starred.Selection

local notation "Xₛ" => affineGeneric c E
local notation "Xₜ" => affineGeneric c E'
local notation "Sₛ" => analyticData Xₛ (affineGeneric_isLocallyNoetherianAnalytic c E)
local notation "Sₜ" => analyticData Xₜ (affineGeneric_isLocallyNoetherianAnalytic c E')
local notation "Iₛ" => integralPresheaf Sₛ (analyticPlus Xₛ)
local notation "Iₜ" => integralPresheaf Sₜ (analyticPlus Xₜ)
local notation "Zₛ" k:max => periodFibrePowers c F s k
local notation "Zₜ" k:max => periodFibrePowers c G t k
local instance fibreSource : HasFiniteLimits (AnalyticEtale Xₛ) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)
local instance fibreTarget : HasFiniteLimits (AnalyticEtale Xₜ) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E')
local notation "Lₛ" k:max => Functor.obj Iₛ (op (PowerPresentation.Z (Zₛ k)))
local notation "Lₜ" k:max => Functor.obj Iₜ (op (PowerPresentation.Z (Zₜ k)))
local notation "Bₛ" k:max => Functor.obj (completedColimit Sₛ (analyticPlus Xₛ) q)
  (op (PowerPresentation.Z (Zₛ k)))
local notation "Bₜ" k:max => Functor.obj (completedColimit Sₜ (analyticPlus Xₜ) q)
  (op (PowerPresentation.Z (Zₜ k)))


/-- The change of integral coefficients and edge labels. -/
def changeFunctions (h : Carries c f F G s t) (k : ℕ) :
    LocallyConstant (Fin k → Gₛ) ↥(plus c b U) →+*
      LocallyConstant (Fin k → Gₜ) ↥(plus c b' V) where
  toFun x := ⟨fun y => (chartChange c f F G s t h).onPlus (x ((project c (chartChange c f F G s t h).index) ∘ y)),
    (x.isLocallyConstant.comp_continuous (project_edges c (chartChange c f F G s t h).index k)).comp (chartChange c f F G s t h).onPlus⟩
  map_one' := LocallyConstant.ext fun _ => map_one (chartChange c f F G s t h).onPlus
  map_mul' x z := LocallyConstant.ext fun y =>
    map_mul (chartChange c f F G s t h).onPlus (x ((project c (chartChange c f F G s t h).index) ∘ y)) (z ((project c (chartChange c f F G s t h).index) ∘ y))
  map_zero' := LocallyConstant.ext fun _ => map_zero (chartChange c f F G s t h).onPlus
  map_add' x z := LocallyConstant.ext fun y =>
    map_add (chartChange c f F G s t h).onPlus (x ((project c (chartChange c f F G s t h).index) ∘ y)) (z ((project c (chartChange c f F G s t h).index) ∘ y))

/-- Transport to the actual integral presheaf on the geometric powers. -/
def changeIntegral (h : Carries c f F G s t) (k : ℕ) :
    (Lₛ k : CommRingCat) →+* (Lₜ k : CommRingCat) :=
  (periodNerveIntegral c G t k).symm.toRingHom.comp
    ((changeFunctions c f F G s t h k).comp (periodNerveIntegral c F s k).toRingHom)

theorem changeIntegral_apply (h : Carries c f F G s t) (k : ℕ) (x : (Iₛ).obj (op (Zₛ k).Z)) (y : Fin k → Gₜ) :
    periodNerveIntegral c G t k (changeIntegral c f F G s t h k x) y =
      (chartChange c f F G s t h).onPlus (periodNerveIntegral c F s k x ((project c (chartChange c f F G s t h).index) ∘ y)) := by
  exact congrArg (fun u => u y)
    ((periodNerveIntegral c G t k).apply_symm_apply
      (changeFunctions c f F G s t h k (periodNerveIntegral c F s k x)))

variable {k l : ℕ}

theorem changeIntegral_vertex (h : Carries c f F G s t) (i : Fin (k+1)) (x : plus c b U) :
    changeIntegral c f F G s t h k (integralVertex c F s i x) =
      integralVertex c G t i ((chartChange c f F G s t h).onPlus x) := by
  apply (periodNerveIntegral c G t k).injective
  apply LocallyConstant.ext
  intro y
  rw [changeIntegral_apply, integralVertex_apply, integralVertex_apply,
    (chartChange c f F G s t h).plus_action, partial_project]

theorem changeIntegral_select (h : Carries c f F G s t) (σ : Fin (k+1) → Fin (l+1)) :
    (changeIntegral c f F G s t h l).comp (((Iₛ).map ((Zₛ k).select (Zₛ l) σ).op).hom) =
      (((Iₜ).map ((Zₜ k).select (Zₜ l) σ).op).hom).comp (changeIntegral c f F G s t h k) := by
  apply RingHom.ext
  intro x
  apply (periodNerveIntegral c G t l).injective
  apply LocallyConstant.ext
  intro y
  have hy (i : Fin (k+1)) :
      Fin.partialProd ((project c (chartChange c f F G s t h).index) ∘ y) (σ i) =
        (project c (chartChange c f F G s t h).index) (start σ y) * Fin.partialProd ((project c (chartChange c f F G s t h).index) ∘ edges σ y) i := by
    rw [← partial_project, ← partial_project, ← map_mul, ← vertices σ y]
  rw [RingHom.comp_apply, RingHom.comp_apply, changeIntegral_apply]
  refine (congrArg (chartChange c f F G s t h).onPlus
    (periodNerveIntegral_select c F s σ x ((project c (chartChange c f F G s t h).index) ∘ edges σ y) ((project c (chartChange c f F G s t h).index) ∘ y) ((project c (chartChange c f F G s t h).index) (start σ y)) hy)).trans ?_
  refine Eq.trans ?_ (periodNerveIntegral_select c G t σ (changeIntegral c f F G s t h k x)
    (edges σ y) y (start σ y) (vertices σ y)).symm
  rw [changeIntegral_apply, (chartChange c f F G s t h).plus_action]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
