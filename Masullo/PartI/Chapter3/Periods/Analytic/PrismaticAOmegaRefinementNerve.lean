module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementStages
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Augmentation

/-!
# Refinement of the Čech nerve of a very small frame

Paper: Complete I.3.5.3.1, p. 102. Reindexing the roots gives an actual map on the
pro-étale powers, realized by the corresponding finite model maps.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued Simplicial
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => p.val
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γ" => analyticFunctions (affineGeneric c E)
local notation "S" => ProEtale.analyticData X hn
local notation "φ" => EnlargedKummer.reindex c b U V _ (periodUnits_frame c F s)

local instance finiteAnalyticLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn


theorem atK_frame (n : ℕ) :
    ((φ).atK n).comp (frameMap c F n) = ProEtale.periodMap c F s n := by
  apply generic_ext q
  intro x
  apply ProEtale.intoK_injective c b V n
  erw [RingHom.comp_apply, ← (φ).generic_intoK, frameMap_model, TowerMap.generic_base,
    periodMap_model]

theorem tower_square {m n : ℕ} (h : m ≤ n) :
    (periodModel c F s m).arrow (periodModel c F s n) (transitionK c b V m n h)
        (periodMap_transition c F s h) ≫
      (frameModel c F m).arrow (periodModel c F s m) ((φ).atK m) (atK_frame c F s m) =
    (frameModel c F n).arrow (periodModel c F s n) ((φ).atK n) (atK_frame c F s n) ≫
      (frameModel c F m).arrow (frameModel c F n) (transitionK c b U m n h)
        (frameMap_transition c F h) := by
  let t := ((φ).atK n).comp (transitionK c b U m n h)
  have ht : t.comp (frameMap c F m) = ProEtale.periodMap c F s n := by
    dsimp only [t]
    rw [RingHom.comp_assoc, frameMap_transition, atK_frame]
  refine (realize_comp _ _ _ _ _ t _ _ ht ?_).symm.trans (realize_comp _ _ _ _ _ t _ _ ht rfl)
  exact RingHom.ext ((φ).atK_transition h)

/-- The morphism to the original tower of finite analytic charts. -/
@[expose] def restrictTower : periodTower c F s ⟶ frameTower c F where
  app i := (frameModel c F i.unop).arrow (periodModel c F s i.unop)
    ((φ).atK i.unop) (atK_frame c F s i.unop)
  naturality _ _ g := tower_square c F s (leOfHom g.unop)

local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k

theorem restrictTower_leg (k n : ℕ) (a : Fin (k+1)) :
    (restrictStages (restrictTower c F s) (Z k) (Z' k)).app (op n) ≫ ((Z k).leg a).app (op n) =
      ((Z' k).leg a).app (op n) ≫
        (frameModel c F n).arrow (periodModel c F s n) ((φ).atK n) (atK_frame c F s n) := by
  have h := restrictStages_leg (restrictTower c F s) (Z k) (Z' k) (op n) a
  exact h

/-- The refinement of the cosimplicial diagrams of tests. -/
@[expose] def onNerves : (frameNerve c F).rightOp ⟶ TiltedCech.periodDiagram c F s where
  app i := (onPowers (restrictTower c F s) (Z i.len) (Z' i.len)).op
  naturality i j g := by
    apply Quiver.Hom.unop_inj
    exact (onPowers_select (restrictTower c F s) (Z i.len) (Z' i.len) (Z j.len)
      (Z' j.len) g.toOrderHom).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
