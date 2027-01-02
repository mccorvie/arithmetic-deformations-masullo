module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Points
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementTensor

/-!
# Agreement at the pointed q-PD envelope of every simplex

Paper: Complete I.3.5.3.1–2, pp. 102–104. Both evaluations are
determined by the images of the original Laurent coordinates, and
the comparison uses precisely the image slots of the target frame.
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

attribute [local instance] periodNerve_nonunit
variable {m : SimplexCategory}

/-- The lifted coordinates on the target test, indexed in the source. -/
@[expose] def pullAt (h : Carries c f F G s t) (g : Fin (m.len+1) → Gₜ) :
    QLifts Qb E P₀ m ((pull).obj Dₜ) where
  x i j := (laurentLifts c G t (m := m) g).x i ((imageSlot c f F G t (Carries.hasImages c f F G s t h)) j)
  delta i j := (laurentLifts c G t (m := m) g).delta i ((imageSlot c f F G t (Carries.hasImages c f F G s t h)) j)
  reduce i j := ((laurentLifts c G t (m := m) g).reduce i ((imageSlot c f F G t (Carries.hasImages c f F G s t h)) j)).trans
    (congrArg (qPointHom Qb («R» := E') («E» := (Dₜ).obj) (Dₜ).val)
      (imageSlot_val c f F G t (Carries.hasImages c f F G s t h) j))

theorem smallWitt_change (h : Carries c f F G s t) (D : SmallEnvelope Qb E P₀ m) (g : Fin (m.len+1) → Gₜ) :
    smallWitt c F s D ((project c (chartChange c f F G s t h).index) ∘ g) ≫ changePoint c f F G s t h =
      muZero D (pullAt c f F G s t h g) := by
  apply muZero_natural
  intro i j
  refine (changePoint_apply c f F G s t h _).trans ?_
  refine (Change.witt_action (chartChange c f F G s t h) (g i) (normalizedTeich c b U (integralSlot Qb F s j))).trans ?_
  exact congrArg (wittAction c b' V (g i))
    ((change_teich c f F G s t h (integralSlot Qb F s j)).trans
      (congrArg (normalizedTeich c b' V) (chartChange_frame c f F G s t h j)))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
