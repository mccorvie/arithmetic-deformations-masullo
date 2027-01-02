module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_TestChange
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Morphisms

/-!
# The actual labels under a morphism of Kummer charts

Paper: Complete I.3.5.3.1, pp. 102–103. A slot at the source and its image place the same coordinate on the target. Evaluation on the completed fibre powers commutes with this change.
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


open Masullo.ADII.Scholze

local notation "j₀" => integralSlot (QBase.period c) F s
local notation "X₀" => normalizedTeich c b U
local notation "X₁" => normalizedTeich c b' V

theorem imageSlot_index (h : Carries c f F G s t)
    (a : HasImages c f F G t) (j : Fin F.units.card) :
    imageSlot c f F G t a j = (chartChange c f F G s t h).index ((j₀) j) := by
  apply t.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  exact (imageSlot_val c f F G t a j).trans
    ((congrArg ((R).map f).hom (integralSlot_val Qb F s j).symm).trans
      (chartChange_index c f F G s t h ((j₀) j)))

theorem change_vertex_teich (h : Carries c f F G s t)
    {k : ℕ} (i : Fin (k+1)) (j : Fin s.val.card) :
    (changePower c f F G s t h k).hom.map.right.hom.toRingHom
        (periodMap q (vertex c F s i) ((X₀) j)) =
      periodMap q (vertex c G t i) ((X₁) ((chartChange c f F G s t h).index j)) := by
  refine (changePower_apply c f F G s t h k _).trans ?_
  refine (period_comp (r := q) _ _ _ (changeCompleted_vertex c f F G s t h i) ((X₀) j)).trans ?_
  refine Eq.trans (period_comp (r := q) (chartChange c f F G s t h).completed
    (vertex c G t i) _ rfl ((X₀) j)).symm ?_
  exact congrArg (periodMap q (vertex c G t i)) (change_teich c f F G s t h j)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
