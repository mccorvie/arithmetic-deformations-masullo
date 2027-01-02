module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_TestChange
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Cochains

/-!
# Evaluating the change of frame on alternating cochains

Paper: Complete I.3.5.3.1–2, pp. 102–104. The degreewise statements
come from equality of morphisms of pointed tests. They include the
actual cochain map used by the construction.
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


open AlgebraicTopology NormalizedLimit
open scoped Simplicial
attribute [local instance] periodNerve_nonunit scalarTopology scalarDiscrete

local notation "W₀" => WittVector q (PreTilt O q)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "PC" => coefficients (tests c F s)
local notation "PC'" => coefficients (tests c G t)


private theorem edge_square (h : Carries c f F G s t) (n : ℕ) (x : (levelModules PC).obj ⦋n⦌)
    (y : Fin n → Gₜ) :
    (chartChange c f F G s t h).witt ((edgeMap c F s ((project c (chartChange c f F G s t h).index) ∘ y)).hom.map.right.hom.toRingHom x) =
      (edgeMap c G t y).hom.map.right.hom.toRingHom
        ((changePower c f F G s t h n).hom.map.right.hom.toRingHom x) := by
  erw [edgeMap_apply, edgeMap_apply, changePower_apply, Change.witt]
  exact (period_comp (r := q) _ _ _ (changeCompleted_edge c f F G s t h y).symm x).trans
    (period_comp (r := q) _ _ _ rfl x).symm

theorem cochain_square (h : Carries c f F G s t) :
    powerComplex c F s ≫ (chartCochains c f F G s t h) =
      (Alt).map (nerveModulesMap (nerveChange c f F G s t h)) ≫ powerComplex c G t := by
  rw [chartCochains_eq]
  ext k : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun g => ?_)
  let a : (levelModules PC).obj ⦋k⦌ := x
  let z : (levelModules PC').obj ⦋k⦌ := (((nerveChange c f F G s t h)).app ⦋k⦌).hom x
  refine (Change.cochains_apply (chartChange c f F G s t h) k (((powerComplex c F s).f k).hom a) g).trans ?_
  change ((chartChange c f F G s t h)).witt ((show C(Fin k → Gₛ, (kummerRepresentation c b U).V) from
      ((powerComplex c F s).f k).hom a) ((project c (chartChange c f F G s t h).index) ∘ g)) =
    (show C(Fin k → Gₜ, (kummerRepresentation c b' V).V) from
      ((powerComplex c G t).f k).hom z) g
  erw [powerComplex_f, powerComplex_f, powerLinear_apply, powerLinear_apply,
    edgeValues_apply, edgeValues_apply]
  exact edge_square c f F G s t h k x g


end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
