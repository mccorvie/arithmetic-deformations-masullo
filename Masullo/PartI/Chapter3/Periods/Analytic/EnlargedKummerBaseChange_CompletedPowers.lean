module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Evaluation

/-!
# The pullback of completed geometric powers

Paper: Complete I.3.5.3.1–2, pp. 102–104. The change of powers respects
the reduction of the smooth ring and the point evaluations.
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
attribute [local instance] fibreSource fibreTarget
local notation "Lₛ" k:max => Functor.obj Iₛ (op (PowerPresentation.Z (Zₛ k)))
local notation "Lₜ" k:max => Functor.obj Iₜ (op (PowerPresentation.Z (Zₜ k)))
local notation "Bₛ" k:max => Functor.obj (completedColimit Sₛ (analyticPlus Xₛ) q)
  (op (PowerPresentation.Z (Zₛ k)))
local notation "Bₜ" k:max => Functor.obj (completedColimit Sₜ (analyticPlus Xₜ) q)
  (op (PowerPresentation.Z (Zₜ k)))


attribute [local instance] periodNerve_nonunit nerve_nonunit periodNerveCompleted_perfectoid
local notation "Tₛ" k:max => WittVector q (PreTilt (Bₛ k : CommRingCat) q)
local notation "Tₜ" k:max => WittVector q (PreTilt (Bₜ k : CommRingCat) q)
local notation "μₛ" k:max => RingHom.comp (toPower c F s k) (algebraMap (QBase.V Qb) Mod₀)
local notation "μₜ" k:max => RingHom.comp (toPower c G t k) (algebraMap (QBase.V Qb) Mod₁)
local notation "xₜ" k:max => RingHom.comp (toPower c G t k)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))


/-- Pullback on the completed integral presheaves. -/
@[expose] def changeCompleted (h : Carries c f F G s t) (k : ℕ) :
    (Bₛ k : CommRingCat) →+* (Bₜ k : CommRingCat) :=
  ((completeRing q).map (CommRingCat.ofHom (changeIntegral c f F G s t h k))).hom

theorem changeCompleted_of (h : Carries c f F G s t) (k : ℕ) (x : (Lₛ k : CommRingCat)) :
    changeCompleted c f F G s t h k (algebraMap (Lₛ k : CommRingCat) PComp(q, (Lₛ k : CommRingCat)) x) =
      algebraMap (Lₜ k : CommRingCat) PComp(q, (Lₜ k : CommRingCat)) (changeIntegral c f F G s t h k x) :=
  KummerTorus.extend_of q (changeIntegral c f F G s t h k).toIntAlgHom x

variable {k : ℕ}

theorem changeCompleted_vertex (h : Carries c f F G s t) (i : Fin (k+1)) :
    (changeCompleted c f F G s t h k).comp (vertex c F s i) =
      (vertex c G t i).comp (chartChange c f F G s t h).completed := by
  apply finish_ext c b U
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, vertex_finish, changeCompleted_of,
    Change.completed_finish, vertex_finish, changeIntegral_vertex]

theorem changeCompleted_edge (h : Carries c f F G s t) (y : Fin k → Gₜ) :
    (edge c G t y).comp (changeCompleted c f F G s t h k) =
      (chartChange c f F G s t h).completed.comp (edge c F s ((project c (chartChange c f F G s t h).index) ∘ y)) := by
  apply completion_ext q (A := ↑(Lₛ k : CommRingCat))
  intro x
  refine Eq.trans ?_ (congrArg (chartChange c f F G s t h).completed
    (edge_of c F s ((project c (chartChange c f F G s t h).index) ∘ y) x)).symm
  erw [RingHom.comp_apply, changeCompleted_of, edge_of, changeIntegral_apply,
    Change.completed_finish]

theorem changeCompleted_model (h : Carries c f F G s t) (k : ℕ) (z : Mod₀) :
    changeCompleted c f F G s t h k (toPower c F s k z) = (xₜ k) z := by
  rw [← vertex_model c F s (k := k) 0, ← RingHom.comp_apply, changeCompleted_vertex,
    RingHom.comp_apply, change_model, vertex_model]
  rfl

theorem changePower_scalar (k : ℕ) (x : O) :
    (xₜ k) (algebraMap (Qb).V Mod₀ x) = (μₜ k) x :=
  congrArg (toPower c G t k) (((R).map f).hom.commutes x)

/-- Change of base on the actual pointed Witt powers. -/
def changePower (h : Carries c f F G s t) (k : ℕ) : powerTest c F s k ⟶ (pull).obj (powerTest c G t k) :=
  wittPointMap c (μₛ k) (power_regular c F s k) (toPower c F s k)
    (μₜ k) (power_regular c G t k) (xₜ k)
    (fun _ => rfl) (changePower_scalar c f G t k) (changeCompleted c f F G s t h k) (changeCompleted_model c f F G s t h k)

theorem changePower_apply (h : Carries c f F G s t) (k : ℕ) (x : Tₛ k) :
    (changePower c f F G s t h k).hom.map.right.hom.toRingHom x =
      EtaleKummerTower.periodMap q (changeCompleted c f F G s t h k) x :=
  wittPointMap_apply c (μₛ k) (power_regular c F s k) (toPower c F s k)
    (μₜ k) (power_regular c G t k) (xₜ k)
    (fun _ => rfl) (changePower_scalar c f G t k) (changeCompleted c f F G s t h k) (changeCompleted_model c f F G s t h k) x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
